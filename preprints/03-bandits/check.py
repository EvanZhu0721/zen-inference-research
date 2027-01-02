"""Tests of the path formula. Flow builder adapted from ../grid/grid_check.py."""
from scipy.optimize import minimize_scalar, minimize
from scipy.special import ndtr
from math import sqrt
import warnings
import cvxpy as cp
import numpy as np
from scipy.sparse import coo_matrix


class Tree:
    def __init__(self, d):
        self.d = d
        self.n = 2**(d+1)-1
        self.level = np.array([k.bit_length()-1 for k in range(1, self.n+1)])
        self.layers = [np.flatnonzero(self.level == d-i) for i in range(d+1)]
        self.P = np.array([.25+sum(.5*(-.25)**j for j in range(k)) for k in self.level])
        self.v = self.P*(1-self.P)
        X = frozenset(range(self.n))
        queries = []
        for y in range(1, self.n):
            queries.append(frozenset(x for x in X if self.level[x] >= self.level[y] and
                                     (x+1) >> int(self.level[x]-self.level[y]) == y+1))
        ids = {}
        flow, answer, cost = [], [], []
        actions = []

        def visit(state):
            if state in ids:
                return ids[state]
            i = ids[state] = len(ids)
            for label in (0, 1):
                j = len(actions)
                actions.append(label)
                flow.append((i, j, 1))
                if label:
                    answer.extend((x, j, 1) for x in state)
            for q in queries:
                a, b = state & q, state - q
                if not a or not b:
                    continue
                ia, ib = visit(a), visit(b)
                j = len(actions)
                actions.append(None)
                flow.extend([(i, j, 1), (ia, j, -1), (ib, j, -1)])
                cost.extend((x, j, 1) for x in state)
            return i

        visit(X)

        def mat(entries, n):
            i, j, val = zip(*entries)
            return coo_matrix((val, (i, j)), shape=(n, len(actions))).tocsr()

        self.flow = mat(flow, len(ids))
        self.ans = mat(answer, self.n)
        self.cost = mat(cost, self.n)
        self.root = np.zeros(len(ids))
        self.root[0] = 1


def finite_tree(T, b, k, h):
    # No layer constraints, symmetry, or limiting coefficient in this program.
    t = Tree(2)
    a = 1/b
    beta = 1/(1+a+a*a)
    z = cp.Variable(t.flow.shape[1], nonneg=True)
    lower = cp.Variable()
    mult = cp.Parameter(nonneg=True)
    r = cp.multiply(T**a/np.sqrt(t.v), t.ans@z-t.P)
    weights = np.asarray(k)[2-t.level]
    costs = np.asarray(h)[2-t.level]
    terms = cp.multiply(weights*T**(1-beta), 1-t.cost@z)
    loss = cp.multiply(costs, cp.power(cp.abs(r), b))
    prob = cp.Problem(cp.Maximize(lower), [t.flow@z == t.root, lower <= terms-mult*loss])

    def evaluate(tau):
        mult.value = tau
        result = prob.solve(solver="CLARABEL", warm_start=False,
                            tol_gap_abs=2e-9, tol_gap_rel=2e-9, tol_feas=2e-9)
        if prob.status != cp.OPTIMAL:
            warnings.warn(prob.status)
        return tau + result

    grid = np.geomspace(.005, 4, 15)
    j = np.argmin([evaluate(x) for x in grid])
    assert 0 < j < len(grid)-1
    return minimize_scalar(evaluate, bounds=(grid[j-1], grid[j+1]),
                           method="bounded", options={"xatol": 1e-5}).fun


def predicted(b):
    a = 1/b
    p = 1/(1-a)
    weights = np.array([a*a, a, 1])/(1+a+a*a)
    c = [1/16, sqrt(15)/4, sqrt(3)/2]
    z = weights**(1/p)*(1-weights[0])**a
    z[0] = weights[0]
    return np.prod((c/z)**weights)


def gaussian(T, middle):
    # Optimize the exact continuous-time risk over endpoint log coordinates.
    x = np.linspace(-np.log(T), 0., 1501)
    gap = np.exp(x)
    def risk(y):
        t1, t2 = np.exp(y)
        if not 1 <= t1 <= t2 <= T:
            return 1e8
        def loss(d):
            return d*(t1/2 + middle*(t2-t1)*ndtr(-sqrt(t1)*d)
                      + (T-t2)*ndtr(-sqrt(t2)*d))
        r = loss(gap)
        peaks = np.flatnonzero((r[1:-1]>r[:-2]) & (r[1:-1]>=r[2:])) + 1
        return max([r[0], r[-1]]+[-minimize_scalar(
            lambda v: -loss(np.exp(v)), bounds=(x[i-1], x[i+1]),
            method="bounded").fun for i in peaks])/T**(4/7)
    return min(minimize(risk, np.log(T)*np.array(pair), method='Nelder-Mead',
                        options={'maxiter': 600, 'xatol': 1e-9, 'fatol': 1e-10}).fun
               for pair in ((.33, .66), (.65, .94), (.48, .78)))


if __name__ == '__main__':
    unit = [1, 1, 1]
    for b in (2, 3):
        print("loss power", b, "limit", predicted(b),
              "middle factor", 2**(b/(b*b+b+1)), flush=True)
        for n in (4, 6, 8):
            T = 10.**n
            base = finite_tree(T, b, unit, unit)
            row = [base, finite_tree(T, b, [1, 2, 1], unit)/base]
            if b == 3:
                row += [finite_tree(T, b, [2, .5, 3], [1, 9, 1])/base,
                        finite_tree(T, b, unit, [1, 1, 9])/base]
            print("T", T, np.round(row, 7), flush=True)
    print("cubic joint limit", (27/4)**(1/13))
    for n in (7, 14, 28, 56):
        T = 10.**n
        base = gaussian(T, 1)
        print("Gaussian", n, base, gaussian(T, 2)/base)
