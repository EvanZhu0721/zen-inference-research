"""Finite checks for the three-coin construction in the appendix."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, log


def binomial(n, a):
    return [comb(n, i) * a**i * (1 - a)**(n - i) for i in range(n + 1)]


def verify(a, m, r):
    n = m + r
    k = (r + 1) // 2
    s = (4 * a * (1 - a))**k
    fair = Q(1, 2)
    target = binomial(n, fair)
    source = binomial(m, fair)
    shifts = sorted({-k, -(r // 2)})
    demand = defaultdict(Q)
    for v, mass in enumerate(target):
        for h in shifts:
            demand[v + h] += s * mass / len(shifts)
    assert dict(demand) == {i - k: s * b for i, b in enumerate(binomial(m + 2*k, fair))}
    excess = sum(max(0, d - (source[u] if 0 <= u <= m else 0)) for u, d in demand.items())
    assert excess > 0
    kernel = defaultdict(list)
    for v, mass in enumerate(target):
        for h in shifts:
            u = v + h
            if 0 <= u <= m:
                kernel[u].append((v, s * mass / len(shifts) / max(source[u], demand[u])))
    assert all(sum(b for _, b in col) <= 1 for col in kernel.values())
    paid = []
    for p in (a, fair, 1 - a):
        old, new = binomial(m, p), binomial(n, p)
        residual = list(new)
        for u, row in kernel.items():
            for v, b in row:
                residual[v] -= old[u] * b
        assert min(residual) >= 0
        price = sum(residual)
        paid.append(price)
        if price:
            fill = [z / price for z in residual]
            assert sum(fill) == 1
            assert all(b - d + price * f == b for b, d, f in zip(new, residual, fill))
    assert paid[0] == paid[2] and paid[1] == 1 - s + excess
    return excess, max(paid) == paid[1]


if __name__ == "__main__":
    total = 0
    for a in (Q(3, 5), Q(2, 3), Q(3, 4), Q(9, 10)):
        for m in (1, 2, 4, 7, 15, 32, 63, 96):
            for r in range(1, 9):
                verify(a, m, r)
                total += 1
    print(total, "exact checks of demand, clipping, column budgets and residual payments")
    a = Q(3, 4)
    rate = float(a)*log(2*float(a)) + float(1-a)*log(2*float(1-a))
    for m in (16, 32, 64, 128, 256, 512):
        e1, ok1 = verify(a, m, 1)
        e2, ok2 = verify(a, m, 2)
        assert e1 == e2
        if m >= 128:
            assert ok1 and ok2
        scaled = (log(e1.numerator) - log(e1.denominator)) + 1.5*log(m) + m*rate
        print(f"m={m} log(E m^1.5 exp(mD))={scaled:.6f}, middle worst for both={ok1 and ok2}")
