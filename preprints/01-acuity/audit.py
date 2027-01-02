"""Exact finite checks for Theorems 1-3. Run with assertions enabled."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
import z3 as z


def tree_pairs(queries, outputs):
    """Enumerate all distinct deterministic (output map, depth vector) pairs."""
    @cache
    def visit(rows):
        pairs = {((y,) * len(rows), (0,) * len(rows)) for y in range(outputs)}
        for q in queries:
            cells = [tuple(x for x in rows if q[x] == u) for u in sorted({q[x] for x in rows})]
            if len(cells) == 1:
                continue
            for sub in product(*(visit(cell) for cell in cells)):
                table = {x: (y, d + 1) for cell, (labels, depths) in zip(cells, sub)
                         for x, y, d in zip(cell, labels, depths)}
                pairs.add(tuple(zip(*(table[x] for x in rows))))
        return sorted(pairs)
    return visit(tuple(range(len(queries[0]))))


def Q(x):
    return z.RealVal(str(x))


def val(model, variable):
    return model.eval(variable, model_completion=True).as_fraction()


def check_dual(trees, queries, row, prior=None):
    """Seek an exact sampler and an equal-value lower certificate simultaneously."""
    X = range(len(row))
    w = [z.Real(f'w{i}') for i in range(len(trees))]
    p = [z.Real(f'p{x}') for x in X]
    r = [[z.Real(f'r{x}_{y}') for y in range(2)] for x in X]
    t = z.Real('t')
    s = z.SolverFor('QF_LRA')
    s.add(sum(p) == 1, sum(w) == 1, *[u >= 0 for u in p + w])
    cost = []
    for x in X:
        s.add(sum(u for u, (a, _) in zip(w, trees) if a[x]) == Q(row[x]))
        cost.append(sum(u * d[x] for u, (_, d) in zip(w, trees)))
    if prior is None:
        s.add(*[c <= t for c in cost])
    else:
        s.add(*[p[x] == Q(prior[x]) for x in X])
        s.add(sum(Q(prior[x]) * cost[x] for x in X) == t)
    for a, d in trees:
        s.add(sum(r[x][a[x]] - p[x] * d[x] for x in X) <= 0)
    s.add(t == sum(r[x][0] * Q(1-row[x]) + r[x][1] * Q(row[x]) for x in X))
    assert s.check() == z.sat
    m = s.model()
    if prior is not None:
        g = [[val(m, y) / prior[x] for y in r[x]] for x in X]
        plans = {tuple(g[x][a[x]] - d[x] for x in X) for a, d in trees}
        def V(mass):
            return max(sum(b * v for b, v in zip(mass, plan)) for plan in plans)
        def gain(col):
            part = tuple(a * b for a, b in zip(prior, col))
            return V(part) + V(tuple(a - b for a, b in zip(prior, part))) - V(prior)
        assert V(prior) == 0 and gain(row) == val(m, t)
        for q in queries:
            for reply in set(q):
                assert gain([int(y == reply) for y in q]) <= 1
    return val(m, t), tuple(val(m, a) for a in p)


def exact_sampling():
    tests = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    grid = [F(i, 3) for i in range(4)]
    count = 0
    for family in (tests[:2], tests, ((0, 1, 2),)):
        trees = tree_pairs(family, 2)
        for row in product(grid, repeat=3):
            worst, p = check_dual(trees, family, row)
            if len(family) == 1:
                assert worst == max(row) - min(row)
            if family == tests[:2] and row == (0, 0, 1):
                assert (worst, p) == (2, (0, 0, 1))
            for prior in ((F(1, 3),)*3, (F(1, 7), F(2, 7), F(4, 7))):
                assert check_dual(trees, family, row, prior)[0] <= worst
            count += 1
    print(f'T1: {count} minimax certificates and {2*count} fixed-prior certificates')


def partitions(n):
    for q in product(range(n), repeat=n):
        if all(q[i] <= max(q[:i], default=-1)+1 for i in range(n)) and len(set(q)) > 1:
            yield q


def check_families(n):
    """Exhaust the structural cases in Theorem 2, without searching over functions H."""
    X = tuple(range(n))
    cases = [0, 0, 0]
    tests = list(partitions(n))
    for size in range(1, 4):
        for fam in combinations(tests, size):
            if len(set(zip(*fam))) < n:
                continue
            @cache
            def depth(rows):
                if len(rows) <= 1:
                    return 0
                return len(rows) + min(
                    sum(depth(tuple(x for x in rows if q[x] == y)) for y in {q[x] for x in rows})
                    for q in fam if len({q[x] for x in rows}) > 1)
            reaches = [min(r for r in range(1, size+1) for tests_r in combinations(fam, r)
                           if all(any(q[x] != q[j] for q in tests_r) for j in X if j != x))
                       for x in X]
            if any(len(set(q)) == n for q in fam):
                assert depth(X) == n
                cases[0] += 1
            elif max(reaches) > 1:
                i = reaches.index(max(reaches))
                trees = tree_pairs(fam, 2)
                assert min(d[i] for a, d in trees if a == tuple(int(j == i) for j in X)) == reaches[i]
                cases[1] += 1
            else:
                assert depth(X) >= n + 2
                for x in X:
                    probs = [F(0)]*n
                    for j in X:
                        q = next(q for q in fam if sum(u == q[j] for u in q) == 1)
                        choices = [y for y in X if y != j] if q[x] == q[j] else [j]
                        for y in choices:
                            probs[y] += F(1, n*len(choices))
                    assert probs == [F(0) if x == y else F(1, n-1) for y in X]
                cases[2] += 1
    print(f'T2: n={n}, injective / hard singleton / all easy but no injection = {cases}')


def tv_optimum(P, maps):
    """Exact primal and dual for a lottery over finite channels, worst row TV."""
    n, b = len(P), len(P[0])
    s = z.SolverFor('QF_LRA')
    w = [z.Real(f'w{i}') for i in range(len(maps))]
    p = [z.Real(f'p{x}') for x in range(n)]
    g = [[z.Real(f'g{x}_{y}') for y in range(b)] for x in range(n)]
    t, u = z.Reals('t u')
    s.add(sum(w) == 1, sum(p) == 1, *[a >= 0 for a in w+p])
    for x in range(n):
        exc = [z.Real(f'e{x}_{y}') for y in range(b)]
        for y in range(b):
            mix = sum(wi * Q(M[x][y]) for wi, M in zip(w, maps) if M[x][y])
            s.add(exc[y] >= 0, exc[y] >= Q(P[x][y])-mix, g[x][y] >= 0, g[x][y] <= p[x])
        s.add(sum(exc) <= t)
    def score(M):
        return sum(g[x][y] * Q(M[x][y]) for x in range(n) for y in range(b) if M[x][y])
    s.add(*[score(M) <= u for M in maps], score(P) - u == t)
    assert s.check() == z.sat
    witness = s.model()
    return val(witness, t), [val(witness, a) for a in g[0]]


def slips(m, k):
    def binom(n, p, j):
        return comb(n, j) * p**j * (1-p)**(n-j) if 0 <= j <= n else 0
    target = [[binom(m, F(2, 3), i) for i in range(m+1)]]
    candidates = [[[binom(m-k, F(1, 2), i-j) for i in range(m+1)]] for j in range(k+1)]
    epsilon, test = tv_optimum(target, candidates)
    if k == 1 and m <= 3:
        # No symmetry restriction. Enumerate each possible first query and pair of replies.
        n = 2**m
        P = [[F(2**(m-(x ^ y).bit_count()), 3**m) for y in range(n)] for x in range(n)]
        maps = [[[int(y == labels[(x >> bit) & 1]) for y in range(n)] for x in range(n)]
                for bit in range(m) for labels in product(range(n), repeat=2)]
        assert epsilon == tv_optimum(P, maps)[0]
        if m == 2:
            assert epsilon == F(1, 18)
        print(f'T3: m={m}, cap=1, {len(maps)} trees and the convolution LP agree at {epsilon}')
    if k == 1 and m == 4:
        # Verify the lower bound on all policies with the count LP's dual test.
        # This check avoids a second, much larger nonsymmetric LP.
        n = 2**m
        ideal = sum(a*b for a, b in zip(test, target[0]))
        values = []
        for bit in range(m):
            for labels in product(range(n), repeat=2):
                values.append(sum(test[m-(x ^ labels[(x >> bit) & 1]).bit_count()]
                                  for x in range(n)) / n)
        assert ideal - max(values) == epsilon
        print(f'T3: m=4, cap=1, dual test against {len(values)} trees gives {epsilon}')
    return epsilon


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use Python without -O to run the certificate checks.")
    exact_sampling()
    check_families(3)
    check_families(4)
    for m in range(1, 5):
        errors = [slips(m, k) for k in range(m+1)]
        assert all(a >= b for a, b in zip(errors, errors[1:])) and errors[-1] == 0
