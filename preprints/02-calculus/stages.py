"""Exact checks for binary stages and processing. Run python -B stages.py without -O."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path


previous = Path(__file__).with_name("private.py")
paid = run_path(str(previous))["paid"]


def price(s, p, prior):
    return sum(w * d for w, d in zip(prior, paid(s, p, prior), strict=True))


def post(s, k):
    return [[sum(u * v for u, v in zip(row, col, strict=True))
             for col in zip(*k, strict=True)] for row in s]


def append_signal(s, k):
    return [[u * v for u, v in product(a, b)] for a, b in zip(s, k, strict=True)]


def point(n, i):
    return [F(i == j) for j in range(n)]


def mean(law, f):
    return sum(w * f(x) for x, w in law.items())


def kernel(law):
    p = mean(law, lambda x: x)
    return [[w * x / p for x, w in law.items()],
            [w * (1 - x) / (1 - p) for x, w in law.items()]]


def gini(law):
    return mean(law, lambda x: mean(law, lambda y: abs(x - y)))


def check_step(a, b, primal=False):
    p = mean(a, lambda x: x)
    assert sum(a.values()) == sum(b.values()) == 1
    assert min(a.values()) >= 0 and min(b.values()) >= 0
    assert p == mean(b, lambda x: x)
    t = sorted({F(0), F(1)} | a.keys() | b.keys())
    gap = {z: mean(b, lambda x: max(x - z, 0)) - mean(a, lambda x: max(x - z, 0))
           for z in t}
    assert min(gap.values()) == 0 and gap[0] == gap[1] == 0
    area2 = sum((gap[v] + gap[u]) * (v - u) for u, v in zip(t, t[1:]))
    energy = sum((gap[v] - gap[u]) ** 2 / (v - u) for u, v in zip(t, t[1:]))
    assert area2 == mean(b, lambda x: x * x) - mean(a, lambda x: x * x)
    assert energy == mean(a, gap.get) - mean(b, gap.get)
    assert gini(b) - gini(a) == 2 * (mean(a, gap.get) + mean(b, gap.get))
    assert 8 * max(gap.values()) ** 3 <= area2 * (gini(b) - gini(a))
    cost = (max(gap[z] / z for z in t if z > 0)
            + max(gap[z] / (1 - z) for z in t if z < 1))
    if primal:
        assert price(kernel(a), kernel(b), [p, 1 - p]) == cost
    return cost


def check_chains():
    half = F(1, 2)
    def h(x):
        return 2 * min(x, 1 - x)

    def b(x):
        return min(2 * x, 2 * (1 - x) / 3)

    e = {F(1, 4): half, F(3, 4): half}
    t = {F(0): F(1, 4), half: F(1, 4), F(3, 4): half}
    assert mean(e, h) == mean(t, h) and mean(e, b) - mean(t, b) == F(1, 6)
    for m in (2, 3, 4, 6):
        step = F(1, 4 * m)
        nodes = [half + i * step for i in range(-m, m + 1)]
        law = {half: F(1)}
        cost = F(0)
        count = 0
        for _ in range(m * m // 2):
            active = [(x, law.get(x, F(0))) for x in nodes[1:-1]]
            assert sum(w for _, w in active) >= half
            for x, w in active:
                if not w:
                    continue
                new = law.copy()
                new[x] -= w
                for y in (x - step, x + step):
                    new[y] = new.get(y, F(0)) + w / 2
                new = {y: v for y, v in new.items() if v}
                increment = check_step(law, new, primal=m <= 3)
                assert increment == w * step / (2 * x * (1 - x))
                cost += increment
                count += 1
                law = new
        cost += check_step(law, {nodes[0]: half, nodes[-1]: half}, primal=m <= 3)
        assert count + 1 <= m**3 and cost >= step * (m * m // 2)
        print(f"interior m={m}, steps={count+1}, sum={float(cost):.6f}")
    for p in (F(1, 7), half, F(3, 4)):
        law = {p: F(1)}
        for i in range(1, 8):
            s = F(1, 10**i) if i < 7 else F(0)
            new = {s * p: 1 - p, 1 - s * (1 - p): p}
            assert check_step(law, new, primal=True) == (F(9, 10) if i < 7 else 1)
            law = new
    print("two-stage counterexample and boundary chains passed")


def check_processors():
    rows = [[F(a, 2), F(b, 2), 1 - F(a + b, 2)]
            for a, b in product(range(3), repeat=2) if a + b <= 2]
    good = bad = 0
    for n in (2, 3):
        for k in product(rows, repeat=n):
            pure = [all(v == c[0] for v in c) or sum(v > 0 for v in c) <= 1
                    for c in zip(*k, strict=True)]
            if all(pure):
                s = [point(n, 0), point(n, 0), point(n, 1)]
                p = [point(n, 0), point(n, 1), point(n, n - 1)]
                prior = [F(1, 8), F(1, 8), F(3, 4)]
                kept = 1 - sum(min(c) for c in zip(*k, strict=True))
                assert price(post(s, k), post(p, k), prior) == kept / 4
                good += 1
                continue
            col = pure.index(False)
            i = max(range(n), key=lambda z: k[z][col])
            j = min(range(n), key=lambda z: k[z][col])
            other = [F(z != i, n - 1) for z in range(n)]
            q = post([other], k)[0]
            pairs = list(zip(k[i], q, strict=True))
            delta = sum(max(a - b, 0) for a, b in zip(k[i], k[j], strict=True))
            e = sum(a for a, b in pairs if not b)
            bound = (delta - e) / max(a / b for a, b in pairs if b)
            u = bound / 4
            assert u > 0
            s = [point(n, i), point(n, i), other]
            p = [point(n, i), point(n, j), point(n, 3 - i - j if n == 3 else i)]
            prior = [u / 2, u / 2, 1 - u]
            assert price(s, p, prior) == u
            assert price(post(s, k), post(p, k), prior) >= (1 - u) * bound > u
            bad += 1
    print(f"common processors: {good} erasures, {bad} amplifiers")


def check_side_information():
    prior = [F(1, 5), F(3, 10), F(1, 2)]
    k = [[F(1, 4), F(3, 4), F(0)],
         [F(0), F(1, 2), F(1, 2)],
         [F(0), F(1), F(0)]]
    p = [point(3, i) for i in range(3)]
    for eps in (F(1), F(1, 4), F(1, 100)):
        s = [[eps, 1 - eps, F(0)], [eps, F(0), 1 - eps], point(3, 0)]
        assert price(s, p, prior) == (1 + eps) / 2
        after = price(append_signal(s, k), append_signal(p, k), prior)
        assert after == F(1, 2) + eps * F(3, 10)
    print("side information: sharpness sequence passed")


if __name__ == "__main__":
    check_chains()
    check_processors()
    check_side_information()
