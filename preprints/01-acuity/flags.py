"""Exact finite certificates for binary trees of heights 1-3 and a two-sign slip.

Run with uv run --offline --no-project --with scipy==1.15.3 python flags.py
All Bernoulli rows have full support, so outside S either output is allowed.
Every row retains its cost constraint. SciPy only proposes a rational witness.
The assertions check feasibility and primal-dual equality using Fraction.
"""
from fractions import Fraction as F

from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def candidates(X, queries):
    """All reachable sets, with every query that splits each set."""
    splits = {}

    def visit(C):
        if C in splits:
            return
        splits[C] = [(C & q, C - q) for q in queries if C & q and C - q]
        for A, B in splits[C]:
            visit(A)
            visit(B)

    visit(X)
    return splits


def witness(n, nonnegative, equalities, inequalities):
    """Maximize the last coordinate. A strictly positive value suffices."""
    def matrix(rows):
        i, j, a = zip(*[(i, j, v) for i, (terms, _) in enumerate(rows) for j, v in terms])
        mat = coo_matrix((a, (i, j)), shape=(len(rows), n), dtype=float)
        return mat.tocsr(), [float(rhs) for _, rhs in rows]

    sol = linprog([0]*(n-1) + [-1], *matrix(inequalities), *matrix(equalities),
                  bounds=[(0, None)]*nonnegative + [(None, None)]*(n-nonnegative),
                  method="highs-ds")
    if not sol.success:
        raise ValueError(sol.message)
    u = [F(float(x)).limit_denominator(10**6) for x in sol.x]

    def lhs(terms):
        return sum(a*u[j] for j, a in terms)

    assert u[-1] > 0 and all(x >= 0 for x in u[:nonnegative])
    assert all(lhs(terms) == b for terms, b in equalities)
    assert all(lhs(terms) <= b for terms, b in inequalities)
    return u


def certificate(P, splits, S, tight):
    """Certify the proposed set of rows tight in every optimum.

    A feasible flow costs <= G on all rows, strictly less off 'tight'.
    A prior positive on 'tight' certifies the reverse bound in expectation.
    Therefore every optimal flow must cost G on each row of 'tight'.
    """
    X = frozenset(P)
    assert all(0 < p < 1 for p in P.values())
    flow = {C: [] for C in splits}
    cost = {x: [] for x in X}
    prob = {x: [] for x in X}
    i = 0
    for C, children in splits.items():
        flow[C].extend([(i, 1), (i+1, 1)])  # stop with 0 or 1
        for x in C:
            prob[x].append((i+1, 1))
        i += 2
        for A, B in children:
            flow[C].append((i, 1))
            flow[A].append((i, -1))
            flow[B].append((i, -1))
            for x in C:
                cost[x].append((i, 1))
            i += 1

    # pi is the prior. lam prices the exact output constraints on S.
    pi = {x: j for j, x in enumerate(sorted(tight), i)}
    lam = {x: j for j, x in enumerate(sorted(S), i+len(pi))}
    V = {C: j for j, C in enumerate(splits, i+len(pi)+len(lam))}
    G = i + len(pi) + len(lam) + len(V)
    delta = G + 1
    eq = [(flow[C], int(C == X)) for C in splits]
    eq.extend((prob[x], P[x]) for x in S)
    le = [(cost[x]+[(G, -1)]+([] if x in tight else [(delta, 1)]), 0) for x in X]

    # V[C] bounds the minimum prior-weighted cost minus the priced output.
    eq.append(([(j, 1) for j in pi.values()], 1))
    le.extend(([(delta, 1), (j, -1)], 0) for j in pi.values())
    for C, children in splits.items():
        le.append(([(V[C], 1)], 0))
        le.append(([(V[C], 1)]+[(lam[x], 1) for x in C & S], 0))
        mass = [(pi[x], -1) for x in C & tight]
        for A, B in children:
            le.append(([(V[C], 1), (V[A], -1), (V[B], -1)]+mass, 0))
    eq.append(([(V[X], 1), (G, -1)]+[(j, P[x]) for x, j in lam.items()], 0))

    u = witness(delta+1, i+len(pi), eq, le)
    costs = {x: sum(u[j] for j, _ in cost[x]) for x in X}
    assert max(costs.values()) == u[G]
    assert {x for x in X if costs[x] == u[G]} == tight
    return u[G], costs


def tree(L):
    # Heap labels. Membership in subtree j means j is an ancestor or x itself.
    X = frozenset(range(1, 2**(L+1)))
    depth = {x: x.bit_length()-1 for x in X}
    P = {x: F(1, 4) + sum(F((-1)**r, 2*4**r) for r in range(depth[x])) for x in X}
    queries = [{x for x in X if depth[x] >= depth[j] and x >> (depth[x]-depth[j]) == j}
               for j in sorted(X - {1})]
    splits = candidates(X, queries)
    print(f"L={L} rows={len(X)} sets={len(splits)} splits={sum(map(len, splits.values()))}")
    S = X
    for k in range(L, 0, -1):
        tight = {x for x in X if depth[x] < k}
        G, costs = certificate(P, splits, S, tight)
        assert G == 1
        slack = min(G-costs[x] for x in X-tight)
        print(f"  |S|={len(S)} G={G} forced={len(tight)} witness_min_slack={slack}")
        S = tight
    assert S == {1} and certificate(P, splits, S, X)[0] == 0
    print("  |S|=1 G=0 terminal")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for exact checks.")
    for height in (1, 2, 3):
        tree(height)
    signs = frozenset({0, 1})
    slip = {0: F(1, 3), 1: F(2, 3)}
    assert certificate(slip, candidates(signs, [{1}]), signs, signs)[0] == F(1, 3)
    print("slip |S|=2 G=1/3 forced=2 stationary")
