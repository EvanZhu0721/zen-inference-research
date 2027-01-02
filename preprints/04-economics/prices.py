"""Exact finite checks for Proposition 1. Use Python 3.10+ with assertions enabled."""
from fractions import Fraction as Q
from itertools import product

def gain(f, law):
    assert sum(w for w, x in law) == 1
    p = sum(w*x for w, x in law)
    return sum(w*f(x) for w, x in law) - f(p)

def square(x):
    return x*x

def check(a, b):
    p = Q(1, 2)
    q = p+a
    def hinge(x):
        return 4*a*max(0, x-p-a)
    def high(law):
        return max(gain(square, law), gain(hinge, law))
    half = Q(1, 2)
    prior_split = [(half, p-a), (half, q)]
    target = [(half, q-b), (half, q+b)]
    final = [(half, p-a), (half/2, q-b), (half/2, q+b)]
    lo, hi = gain(square, target), high(target)
    assert lo == b*b and hi == 2*a*b
    assert high(final) == gain(square, final) == high(prior_split) + lo/2
    # Test both supporting costs at the observed prior, including asymmetric laws.
    for t, s in product((a, b, 2*a, q-p+b), repeat=2):
        law = [(s/(s+t), p+t), (t/(s+t), p-s)]
        assert high(law) == gain(square, law) == s*t
    for i in range(11):
        w = Q(i, 10)
        assert lo <= (1-w)*lo+w*hi <= hi
    return lo, hi

if __name__ == "__main__":
    lo, hi = check(Q(1, 16), Q(1, 32))
    assert (lo, hi) == (Q(1, 1024), Q(1, 256))
    print(f"Opening example: [{lo}, {hi}], ratio {hi/lo}")
    for i in range(1, 16):
        for j in range(1, i+1):
            check(Q(i, 64), Q(j, 64))
    print("120 rational parameter pairs passed.")
