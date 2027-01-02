"""Reference policy, threshold checks, and deterministic tests for Theorem 4."""
import math
from statistics import median
from random import Random
from itertools import product


def groups(k):
    n = max(5, (k-1).bit_length())
    return n + (1-n % 2)


def plan(k, T, M, p):
    """Return at most M nonempty batches. Use only the increasing suffix."""
    U = groups(k)*k
    if T <= U:
        return [T]
    a = 1-1/p
    # Work backwards from the prescribed final size. Use the equivalent
    # forward log recurrence to avoid amplifying roundoff.
    weights = [a**j for j in range(M)]
    S = math.fsum(weights)
    entropy = math.log(S)-math.log(a)*math.fsum(i*w for i, w in enumerate(weights))/S
    logbase = math.log(T/U)/S + entropy - math.log(S)
    logx, remaining, sizes = 0., T, []
    for j in range(M):
        logx = logbase + (M-1-j)*math.log(a) + a*logx
        if logx < 0 and j != M-1:
            continue
        B = remaining if j == M-1 else min(remaining, math.ceil(U*math.exp(logx)))
        sizes.append(B)
        remaining -= B
        if remaining == 0:
            break
    return sizes


def allocate(Q, B):
    n = [math.floor(B/(len(Q)*v)) for v in Q]
    n[Q.index(min(Q))] += B-sum(n)
    return n


def update(Q, rewards, p):
    """rewards[i] contains only observations of arm i in the completed batch."""
    a, l = 1-1/p, groups(len(Q))
    m = [len(row)//l for row in rewards]
    mu = [median(math.fsum(row[j*s:(j+1)*s])/s for j in range(l)) if s else 0.
          for row, s in zip(rewards, m)]
    score = [max(min(mi, mj)**a * max(0., y-x) for mj, y in zip(m, mu))
             for mi, x in zip(m, mu)]
    return [max(1., v/2, z**p) for v, z in zip(Q, score)], m, mu


def crossing(k, T, M, p):
    """Solve the implicit lower-bound recursion in log coordinates."""
    a, L = 1-1/p, math.log(math.e*k)
    target = math.log(T/k)

    def advance(logr):
        x = [-math.inf, -math.inf]
        for _ in range(M):
            x.append(logr+a*max(0., x[-1]-math.log(L), x[-2]))
        return x

    lo, hi = min(0., target), max(0., target)
    for _ in range(70):
        mid = (lo+hi)/2
        if advance(mid)[-1] >= target:
            hi = mid
        else:
            lo = mid
    x = advance(hi)
    assert abs(x[-1]-target) < 1e-9
    beta = (1-a)/(1-a**M)
    assert hi+1e-9 >= min(target, beta*target)
    sharp = min(target, (1-beta)*math.log(L)+beta*target)
    assert hi <= sharp+1e-9
    if M <= 2 or beta*a**(M-2)*(target-math.log(L)) >= math.log(L):
        assert abs(hi-sharp) < 1e-9
    # At every crossing the term after multiplying by the probability
    # lower bound eta/2 is compared with Kr, omitting common constants.
    t = [-math.inf, -math.inf]
    for j in range(1, M+1):
        logeta = (j-M)*math.log(2)
        logd = max(0., t[-1]-math.log(L), t[-2])
        t.append(x[j+1]-6*logeta)
        assert t[-1]-a*logd+(2+2*a)*logeta >= hi-6*a*math.log(4)-1e-8
    return math.exp(hi)*k


def tests():
    rng = Random(731)
    count = 0
    for k, T, M, p in product((2, 3, 16, 129, 10**5), (1, 19, 10**4, 10**9, 10**15),
                              (1, 2, 3, 5, 8, 16, 64, 256), (1.05, 1.2, 1.5, 1.9, 2.)):
        crossing(k, T, M, p)
        sizes = plan(k, T, M, p)
        assert 0 < len(sizes) <= M and sum(sizes) == T and min(sizes) > 0
        a = 1-1/p
        beta = (1-a)/(1-a**M)
        U = groups(k)*k
        path = sizes[0]+sum(c*min(1., (U/b)**a) for b, c in zip(sizes, sizes[1:]))
        assert path <= 8.001*U**(1-beta)*T**beta
        count += 1
    print(count, "horizon and crossing checks")
    # Challenge the pathwise estimate with misleading shifts, zero samples,
    # small batches, and previous evidence large enough to starve an arm.
    for _ in range(3000):
        p, k, B = rng.uniform(1.01, 2), rng.randint(2, 12), rng.randint(1, 1500)
        a = 1-1/p
        Q = [10**rng.uniform(0, 4) for i in range(k)]
        n = allocate(Q, B)
        assert sum(n)==B and min(n)>=0
        gaps = [0.]+[rng.random() for i in range(k-1)]
        rewards = [[-d+rng.uniform(-1, 1) for j in range(v)] for d, v in zip(gaps, n)]
        new, m, y = update(Q, rewards, p)
        Z = max(s**a*abs(d+z) for s, d, z in zip(m, gaps, y))
        assert new[0] <= 1+Q[0]/2+4*Z**p+1e-12
        for i in range(k):
            assert gaps[i]*(B/(k*groups(k)))**a <= 8*(new[i]+Q[0]+Z**p)
    print("3000 allocation and update checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    tests()
