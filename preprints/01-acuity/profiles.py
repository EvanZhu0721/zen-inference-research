"""Finite checks. KKT inequalities are rational. The dynamic program is numerical."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import sqrt
import numpy as np


def trees():
    """All binary-output maps and depth vectors under the two singleton tests."""
    ans = {((y, y, y), (0, 0, 0)) for y in range(2)}
    for i in (1, 2):
        for out in product((0, 1), repeat=3):
            depths = [2, 2, 2]
            depths[i] = 1
            ans.add((out, tuple(depths)))
            if out[0] == out[3-i]:
                ans.add((out, (1, 1, 1)))
    return sorted(ans)


def weighted_chi2(r, h, tt):
    """Certify the inner program for a fixed symmetric prior."""
    p = (1-r, r/2, r/2)
    P = (Q(1, 4), Q(3, 4), Q(3, 4))
    var = Q(3, 16)
    slope = 2-r/2
    loss = max(Q(0), Q(1, 2)-(1-h)/slope)
    A = (P[0]+r*loss, P[1]-(1-r)*loss, P[2]-(1-r)*loss)
    delta = A[1]-A[0]
    weights = {
        ((0, 0, 0), (0, 0, 0)): 1-A[1],
        ((1, 1, 1), (0, 0, 0)): A[0],
        ((0, 1, 1), (2, 1, 2)): delta/2,
        ((0, 1, 1), (2, 2, 1)): delta/2,
    }
    assert min(weights.values()) >= 0 and sum(weights.values()) == 1
    assert set(weights) <= set(tt)
    for i in range(3):
        assert sum(w*y[i] for (y, _), w in weights.items()) == A[i]
    cost = sum(w*sum(p[i]*d[i] for i in range(3)) for (_, d), w in weights.items())
    multiplier = 2*r*(1-r)*loss/(slope*var)
    assert cost <= 1-h and multiplier*(cost-1+h) == 0
    for y, d in tt:
        derivative = sum(p[i]*(2*(A[i]-P[i])*(y[i]-A[i])/var
                               + multiplier*(d[i]-cost)) for i in range(3))
        assert derivative >= 0
    objective = sum(p[i]*(A[i]-P[i])**2/var for i in range(3))
    assert objective == r*(1-r)*loss**2/var
    return objective


def three():
    tt = trees()
    samples = 0
    K = Q(64, 81)
    for b in (4, 7, 10, 14, 18):
        h = Q(1, 2**b)
        for r in [Q(i, 20) for i in range(21)] + [i*h/10 for i in range(41)]:
            assert weighted_chi2(r, h, tt) <= K*h**3
            samples += 1
        # r=4h/3 is the asymptotic maximizer. For all r, the factor
        # (1-r)/(1-r/4)^2 <= 1 gives the analytic upper bound in the paper.
        low = weighted_chi2(4*h/3, h, tt)/h**3
        assert low == K*(1-4*h/3)/(1-h/3)**2
        print(f"h=2^-{b:2d}  J(h)/h^3 in [{float(low):.10f}, {float(K):.10f}] (rounded)")
    print(f"{len(tt)} distinct map/depth pairs, {samples+5} rational KKT checks")


def five():
    """Test all orders and the correction of each pair probability."""
    orders = list(permutations(range(5)))
    prior = [Q(x, 15) for x in [5, 4, 3, 2, 1]]
    bonus = Q(1, 10)
    weights = [(1-bonus)/len(orders) for _ in orders]
    weights[0] += bonus
    average_cost = 0
    for order in orders:
        d = [min(order.index(x)+1, 3) for x in range(5)]
        assert Q(sum(d), 5) == Q(12, 5)
        assert sum((z-Q(12, 5))**2 for z in d)/5 == Q(16, 25)
    for x in range(5):
        forced = {y: sum(w for w, o in zip(weights, orders) if {x, y} == set(o[-2:]))
                  for y in range(5) if x != y}
        matched = sum(w for w, o in zip(weights, orders) if x in o[:3])
        corr = {y: (Q(1, 4)-v)/matched for y, v in forced.items()}
        assert min(corr.values()) > 0 and sum(corr.values()) == 1
        assert all(forced[y]+matched*corr[y] == Q(1, 4) for y in corr)
        average_cost += prior[x]*sum(w*min(o.index(x)+1, 3)
                                     for w, o in zip(weights, orders))
    assert average_cost < Q(12, 5)
    print(f"pair task: {len(orders)} orders, variance=16/25, tilted cost={average_cost}")


def seven():
    # Maximize probability of completion. The recursion does not guess
    # unfinished answers. The paper proves equivalence only in the limit.
    limit = sqrt(34)/(sqrt(34)+sqrt(20))
    prob = np.ones(1)
    for m in range(1, 3585):
        # Values indexed by k-m, excess over minimum possible total depth.
        v = np.pad(prob, 2, constant_values=(0, 1))
        one, two, three = v[2:], v[1:-1], v[:-2]
        prob = np.maximum(2*one+2*two+3*three, one+4*two+2*three)/7
        if m in (7, 56, 448, 3584):
            s = prob[15*m//7-m]
            print(f"m={m:4d}  completion={s:.9f}  limit={limit:.9f}")
    assert abs(s-limit) < 0.006


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    three()
    five()
    seven()
