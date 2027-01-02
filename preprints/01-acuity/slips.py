"""Rational bounds on inf TV(N(0,2/9), ∫ N(t,1/6) dμ(t)), μ supported on t ≤ 0.

Run with Python 3, standard library only. Multiply observations and shifts by
√6, so that P=N(0,4/3), Q_s=N(s,1). A coarse binned LP suggested two atoms.
To locate the witnesses, solve q=p at a,b,c and G(-d)=G(0), G'(-d)=0,
where q is the mixture density and G(s)=Q_s((a,b) ∪ (c,∞)). Only the
explicit rational witnesses below enter the proof. No optimality of the
two-atom family or accuracy of the search is assumed.
"""

from fractions import Fraction as R

if not __debug__:
    raise SystemExit("Run without -O to enable the certificate checks.")

e = R("-10.431275111454757582114341321")
a = R("-2.102156926994181057933124643")
b = R("-1.408370965080958699648381226")
c = R("0.786917715005797177436292971")
d = R("1.682515793694341443354419766")
w = R("0.068716891452695621554914882")
DELTA = R("1e-24")
EPS = R("1e-55")
MARGIN = R("1e-50")

# Each pair is (inverse variance, density at zero rounded down).
UNIT = R(1), R("0.398942280401432677939946059934381868475858631164934657665925")
TARGET = R(3, 4), R("0.345494149471335479265244646031889683139377370326243313486707")


def check_constants():
    # Machin's identity and the alternating series remainder.
    def atan(x):
        return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(50))

    pi = 16*atan(R(1, 5)) - 4*atan(R(1, 239))
    radius = 20 * R(1, 5)**101
    for k, m in (UNIT, TARGET):
        assert 0 < m < m + EPS < R(1, 2)
        assert 2*(pi+radius)*m**2 < k < 2*(pi-radius)*(m+EPS)**2


def normal(x, law=UNIT, *, cdf=False):
    """Density or CDF with absolute error ≤ 22 EPS, all arithmetic exact."""
    k, m = law
    assert abs(x) <= 11
    z = -k*x*x/2
    term, total, n = R(1), R(0), 0
    # For z ≤ 0, Taylor's remainder for exp(z) is at most |z|^n/n!.
    # For ∫₀¹ exp(z u²) du each term acquires the divisor 2n+1, and
    # the same remainder bound holds uniformly before integration.
    while abs(term) > EPS:
        total += term/(2*n+1) if cdf else term
        n += 1
        term *= z/n
    # Exact series value lies in [0,1]. Allow EPS for m, EPS for series.
    return R(1, 2) + m*x*total if cdf else m*total


def mass(s, law=UNIT, *, left_tail=False):
    def F(x):
        return normal(x-s, law, cdf=True)

    return F(b) - F(a) + 1 - F(c) + (F(e) if left_tail else 0)


def derivative(s):
    return normal(s-a) - normal(s-b) + normal(s-c)


def gap(x):
    return (1-w)*normal(x) + w*normal(x+d) - normal(x, TARGET)


def certify():
    check_constants()
    assert d > DELTA and 0 < w < 1
    # MARGIN covers all numerical errors in any sign or mass comparison
    # below: at most 12 normal values with coefficients of magnitude ≤ 1.
    assert 12*22*EPS < MARGIN

    # G'(s)/φ(s-b) is a sum of two exponentials of affine functions
    # minus one. Strict convexity and the three signs give exactly two
    # roots. The maximum on (-∞,0] is at the first root or at zero.
    assert derivative(-d-DELTA) > MARGIN
    assert derivative(-d+DELTA) < -MARGIN
    assert derivative(R(0)) > MARGIN
    # |G'| ≤ 3/2. Testing A gives a lower bound for every mixing law.
    lower = mass(0, TARGET) - max(mass(0), mass(-d) + 2*DELTA) - MARGIN

    # F=log(q/p) satisfies F''=-1/4+d²λ(1-λ), where λ is the posterior
    # weight of the shifted component, strictly decreasing from 1 to 0.
    # Thus F'' has ≤ 2 roots; Rolle's theorem gives ≤ 4 roots of F.
    roots = (e, a, b, c)
    assert all(y-x > 2*DELTA for x, y in zip(roots, roots[1:]))
    for x, sign in zip(roots, (1, -1, 1, -1)):
        assert sign*gap(x-DELTA) < -MARGIN
        assert sign*gap(x+DELTA) > MARGIN
    # The positive set of p-q differs from (-∞,e) ∪ A by total length
    # at most 4 DELTA. Both densities are < 1/2, so |p-q| < 1.
    P = mass(0, TARGET, left_tail=True)
    Q = (1-w)*mass(0, left_tail=True) + w*mass(-d, left_tail=True)
    upper = P - Q + 4*DELTA + MARGIN
    return lower, upper


if __name__ == "__main__":
    lower, upper = certify()
    lo, hi = "0.047326956989048101268", "0.047326956989048101278"
    assert R(lo) < lower <= upper < R(hi)
    print(f"{lo} < inf TV < {hi}  (width 1e-20)")
