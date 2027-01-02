"""Finite lower and upper bounds using explicit policies and rational tree inequalities."""
from fractions import Fraction as F
from functools import cache
from mpmath import mp

mp.dps = 80
X = frozenset(range(1, 8))
depth = {x: x.bit_length()-1 for x in X}
tests = [frozenset(x for x in X if depth[x]>=depth[y] and
         x >> (depth[x]-depth[y]) == y) for y in range(2, 8)]
P = (F(1, 4), F(3, 4), F(5, 8))
# Depth order is root, parent, leaf. The inequalities are
# mean g dot alpha <= s + mean (answer - P) dot coeff.
ineq = [((1, 0, 0), (2, -2, 0), 0),
        ((0, 1, 0), (F(3, 2), F(-7, 2), 2), 0),
        ((F(1, 4), 0, 1), (2, F(-7, 2), F(3, 2)), F(1, 16))]


def certify():
    for alpha, coeff, s in ineq:
        @cache
        def best(C):
            def dot(v):
                return sum(F(v[depth[x]], 2**depth[x]) for x in C)
            return max([0, -dot(coeff)] + [best(C & q)+best(C-q)-dot(alpha)
                        for q in tests if C & q and C-q])
        assert best(X)+sum(alpha)+sum(z*u for z, u in zip(coeff, P)) == s
        print('rational tree inequality verified over', best.cache_info().currsize, 'states')


def bracket(b, k, h, digits=273):
    # k, h in layer order, leaves first. All bounds below are evaluated with
    # high precision, without directed rounding.
    T = mp.mpf(10)**digits
    a = 1/mp.mpf(b)
    p = 1/(1-a)
    beta = 1/(1+a+a*a)
    scale = T**(beta-1)
    k, h = list(map(mp.mpf, k)), list(map(mp.mpf, h))
    sd = [mp.sqrt(mp.mpf(u.numerator)/u.denominator) for u in
          (F(15, 64), F(3, 16), F(3, 16))]
    A, C, E = k[0]/16, 2*k[1], 2*k[2]
    B, D = h[0]/sd[0]**b, h[1]/sd[1]**b

    # Independent lower test, uniform for 0 <= tau <= V. At tau=yV choose
    # downward parent shift e1 and upward leaf shift e2. Bound terms by
    # maximizing y^i (1-y)^j separately.
    def peak(i, j):
        return (i/(i+j))**i*(j/(i+j))**j

    def feasible(V):
        e1 = scale*V/E
        e2 = (scale*V+scale*D*T*V*e1**b)/C
        v = (scale*V**(1+a)*peak(a, 1)
             + scale*D*T*V**(1+a)*e1**b*peak(1+a, b))/C
        return (e1+e2 < mp.mpf('0.04') and
                scale*V + B*T**beta*v**b <= A)
    lo, hi = mp.mpf(0), mp.mpf(100)
    for _ in range(130):
        mid = (lo+hi)/2
        if feasible(mid):
            lo = mid
        else:
            hi = mid

    # Upper bound by adding the independent supporting inequalities. A
    # positive combination gives unnormalized input masses and residual costs.
    def bound(log_x, log_y):
        x, y = mp.exp(log_x)*T**beta, mp.exp(log_y)*T**(beta*(1+a))
        # leaf, parent, root
        mass = [x/k[0], y/k[1], (T+x/4)/k[2]]
        w = [mp.mpf('1.5')*x+2*y, -mp.mpf('3.5')*(x+y)-2*T,
             2*x+mp.mpf('1.5')*y+2*T]
        norm = sum(abs(w[i]*sd[i]/(mass[i]*h[i])**a)**p for i in range(3))**(1/p)
        R = T/sum(mass)
        return (R*x/16+R**(1-a)*norm)/T**beta

    def dx(x, y):
        return mp.diff(lambda u: bound(u, y), x)

    def dy(x, y):
        return mp.diff(lambda u: bound(x, u), y)

    x, y = mp.findroot((dx, dy), (0, 0), tol=mp.mpf('1e-29'))
    upper = bound(x, y)
    assert lo <= upper and upper-lo < mp.mpf('1e-9')
    return lo, upper


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    certify()
    unit = [1, 1, 1]
    for b in (2, 3):
        for k, h in [(unit, unit), ([1, 2, 1], unit), ([2, .5, 3], [1, 9, 1]),
                     (unit, [1, 1, 9])]:
            l, u = bracket(b, k, h)
            print(b, k, h, mp.nstr(l, 15), mp.nstr(u, 15))
