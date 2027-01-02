"""Exact independent checks for private signals followed by a paid reveal."""

from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random


def dot(xs, ys):
    return sum(x * y for x, y in zip(xs, ys, strict=True))


def maximize(rows, obj):
    # Standard primal simplex. All inequalities have nonnegative right sides.
    n, m = len(obj), len(rows)
    basis = list(range(n, n + m))
    tab = [[Q(z) for z in a] + [Q(i == j) for j in range(m)] + [Q(b)]
           for i, (a, b) in enumerate(rows)]
    tab.append([-Q(z) for z in obj] + [Q(0)] * (m + 1))
    while True:
        k = next((k for k, z in enumerate(tab[-1][:-1]) if z < 0), None)
        if k is None:
            break
        _, _, i = min((row[-1] / row[k], basis[i], i)
                      for i, row in enumerate(tab[:-1]) if row[k] > 0)
        basis[i] = k
        pivot = tab[i] = [x / tab[i][k] for x in tab[i]]
        nonzero = [(j, y) for j, y in enumerate(pivot) if y]
        for r, row in enumerate(tab):
            if r != i and row[k]:
                scale = row[k]
                for j, y in nonzero:
                    row[j] -= scale * y
    sol = [Q(0)] * (n + m)
    for i, j in enumerate(basis):
        sol[j] = tab[i][-1]
    x, dual = sol[:n], tab[-1][n:-1]
    assert min(sol) >= 0 and min(dual) >= 0
    assert all(dot(a, x) <= b for a, b in rows)
    assert all(dot(dual, [a[j] for a, _ in rows]) >= obj[j] for j in range(n))
    assert dot(obj, x) == dot(dual, [b for _, b in rows])
    return x


def paid(e, f, prior=None):
    n, u, v = len(e), len(e[0]), len(f[0])
    prior = prior or [Q(1, n)] * n
    assert all(sum(row) == 1 and min(row) >= 0 for row in e + f)
    indices = list(product(range(u), range(v)))
    rows = [([int(i == z) for i, _ in indices], 1) for z in range(u)]
    for x in range(n):
        for y in range(v):
            rows.append(([e[x][i] if j == y else 0 for i, j in indices], f[x][y]))
    obj = [dot(prior, [e[x][i] for x in range(n)]) for i, _ in indices]
    b = maximize(rows, obj)
    deficits = [1 - sum(e[x][i] * b[k] for k, (i, _) in enumerate(indices))
                for x in range(n)]
    for x, d in enumerate(deficits):
        residual = [f[x][y] - sum(e[x][i] * b[i * v + y] for i in range(u))
                    for y in range(v)]
        assert min(residual) >= 0 and sum(residual) == d
    return deficits


def directed(e, f, x):
    def pairs(a):
        return zip(a[x], a[1 - x], strict=True)

    def risk(a, t):
        return sum(min(u, t * v) for u, v in pairs(a))

    ts = {Q(0)} | {Q(u, v) for a in (e, f) for u, v in pairs(a) if v}
    return max(risk(e, t) - risk(f, t) for t in ts)


def coin(m, a, raw=False):
    def law(p):
        if raw:
            return [p ** sum(z) * (1 - p) ** (m - sum(z))
                    for z in product((0, 1), repeat=m)]
        return [comb(m, k) * p**k * (1 - p)**(m - k) for k in range(m + 1)]
    return [law(a), law(1 - a)]


def predicted(m, r, a):
    visits = {}
    for t in range(m, m + r):
        for k, mass in enumerate(coin(t, a)[0]):
            pos = 2 * k - t
            visits[pos] = visits.get(pos, 0) + mass
    return (2 * a - 1) * max(visits.values())


def counts(p, m):
    if not p[1:]:
        yield (m,), p[0] ** m
        return
    for k in range(m + 1):
        factor = comb(m, k) * p[0] ** k
        for rest, mass in counts(p[1:], m - k):
            yield (k,) + rest, factor * mass


def shifted(p, m, r, rules):
    # Check the common free kernel before filling the residual on paid runs.
    rows = range(len(p))
    e = [dict(counts(row, m)) for row in p]
    f = [dict(counts(row, m + r)) for row in p]
    assert all(sum(row.values()) == 1 for row in e + f)
    source = {u: Q(0) for u in e[0]}
    used = [{v: Q(0) for v in f[0]} for x in rows]

    def owner(v):
        def distance(x):
            return sum(abs(k - sum(v) * z) for k, z in zip(v, p[x], strict=True))
        return min(rows, key=distance)

    domain = {u: owner(u) for u in source}
    for x, rule in enumerate(rules):
        for y in rows:
            total = 0
            for h, weight in rule.items():
                ratio = weight
                for px, py, k in zip(p[x], p[y], h, strict=True):
                    ratio *= (py / px) ** k
                total += ratio
            assert total <= 1
    for v in f[0]:
        x = owner(v)
        for h, weight in rules[x].items():
            assert sum(h) == -r
            u = tuple(i + j for i, j in zip(v, h, strict=True))
            if domain.get(u) == x:
                b = weight * min(1, f[x][v] / e[x][u])
                source[u] += b
                for y in rows:
                    used[y][v] += e[y][u] * b
    assert all(0 <= z <= 1 for z in source.values())
    free = []
    for x in rows:
        available = sum(e[x][u] * b for u, b in source.items())
        residual = [f[x][v] - used[x][v] for v in f[x]]
        assert min(residual) >= 0 and sum(residual) == 1 - available
        free.append(available)
    return free


def many_rows():
    cases = 0
    for a, m, r in product((Q(3, 5), Q(3, 4), Q(9, 10)),
                           (1, 4, 12, 64, 128), (1, 2, 3, 6)):
        p = [[a, 1 - a], [Q(1, 2)] * 2, [1 - a, a]]
        cap = (4 * a * (1 - a)) ** ((r + 1) // 2)
        shifts = {r // 2, (r + 1) // 2}
        mid = {(-k, k - r): cap / len(shifts) for k in shifts}
        free = shifted(p, m, r, [{(0, -r): 1}, mid, {(-r, 0): 1}])
        assert free[1] <= cap
        if a == Q(3, 4) and m == 128 and r in (1, 2):
            print(f"m={m} r={r} middle free {float(free[1]):.6f} <= {cap}")
        cases += 1
    p = [[Q(3 if i == x else 1, 5) for i in range(3)] for x in range(3)]
    for m, r in product((3, 6, 12, 24), (1, 2, 3, 6)):
        rules = []
        for x in range(3):
            h = [-r // 3] * 3
            h[x] = -(r // 3)
            h[(x + 1) % 3] += -r - sum(h)
            rules.append({tuple(h): 1})
        shifted(p, m, r, rules)
        cases += 1
    print(f"{cases} simultaneous three-row shift kernels passed")


def run():
    rng = Random(20270102)

    def matrix():
        w = rng.randrange(1, 6)
        result = []
        for _ in range(2):
            row = [rng.randrange(5) for _ in range(w)]
            if not sum(row):
                row[0] = 1
            result.append([Q(x, sum(row)) for x in row])
        return result

    for _ in range(260):
        e, f = matrix(), matrix()
        assert paid(e, f) == [directed(e, f, x) for x in range(2)]
    print("260 binary pairs including zeros passed")
    cases = raw_cases = 0
    for a, m, r in product((Q(3, 5), Q(3, 4), Q(9, 10)), range(8), range(1, 5)):
        d = predicted(m, r, a)
        if r == 1:
            assert d == (2 * a - 1) * max(coin(m, a)[0])
        assert paid(coin(m, a), coin(m + r, a)) == [d, d]
        cases += 1
        if m + r <= 4 and m <= 2:
            assert paid(coin(m, a, True), coin(m + r, a, True)) == [d, d]
            raw_cases += 1
    print(f"{cases} count LPs and {raw_cases} full-word LPs passed")
    print("m=1 r=1 a=3/4", str(predicted(1, 1, Q(3, 4))))
    for a in (Q(0), Q(1, 10), Q(1, 4), Q(49, 100)):
        e = [[1 - a, a], [a, 1 - a], [Q(1, 2)] * 2]
        f = [e[0], e[0], e[2]]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            assert paid([e[i], e[j]], [f[i], f[j]]) == [0, 0]
        d = paid(e, f, [Q(1, 2), Q(1, 2), Q(0)])
        assert (d[0] + d[1]) / 2 == Q(1, 2) - a
        assert paid(e, f, [1, 0, 0])[0] < Q(1, 2) - a
        assert paid(e, f, [0, 1, 0])[1] < Q(1, 2) - a
    print("4 three-state conflicts and all pairwise restrictions passed")
    many_rows()


if __name__ == "__main__":
    run()

if __name__ == "__main__":
    a = Q(2, 3)
    assert paid(coin(1, a), coin(2, a)) == [Q(2, 9)] * 2
    print("Table 1, replaceable bit: 2/9 in each state")
