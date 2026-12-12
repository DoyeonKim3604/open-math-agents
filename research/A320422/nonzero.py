"""Young polygon median problem A320422, nonzero binary word at orders divisible by 3.
Self-contained symbolic and exact arithmetic verifier. Run with Python 3.10+, without -O.
Sources and proof in the companion text. The binary word follows i-qedaudit,
https://github.com/i-qedaudit/open-math-agents/tree/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion
"""

from itertools import combinations, product, permutations
from collections import defaultdict, Counter
from math import gcd


def polydiv(m, n):
    q = 0
    while m.bit_length() >= n.bit_length():
        k = m.bit_length() - n.bit_length()
        m ^= n << k
        q |= 1 << k
    return (q, m)
pol = {}
for m in (1, 3, 5, 7, 15, 21, 35, 105):
    x = 1 << m | 1
    for t, v in pol.items():
        if m % t == 0:
            x, r = polydiv(x, v)
            assert r == 0
    pol[m] = x
root = [polydiv(1 << k, pol[105])[1] for k in range(106)]

def groups(S, count, rest):
    """Find all index sets giving a specific XOR by splitting their sorted lists."""
    A = range(1, len(S))
    T = defaultdict(list)

    def sig(v):
        a = 0
        for j in v:
            a ^= S[j]
        return a
    for a in combinations(A, count // 2):
        T[sig(a)].append(a)
    for b in combinations(A, count - count // 2):
        for a in T.get(rest ^ sig(b), []):
            if not a or a[-1] < b[0]:
                yield (a + b)
fixed = {r: list(groups([root[j] ^ root[105 - j] for j in range(53)], r, 0)) for r in range(1, 7)}
free = {r: [(0,) + p for p in groups(root[:105], r - 1, 1)] for r in range(2, 7)}
from functools import lru_cache

def protos():
    """Each unsigned position is (constant numerator at 105, first slope, second slope)."""
    A = [(w, False) for r in range(3, 7) for w in fixed[r]]
    A.extend(((w, True) for r in range(3, 7) for w in free[r]))
    for w, m in A:
        row = [(i, int(m), 0) for i in w]
        yield (row + [(0, 0, 0)] * (6 - len(row)))
        if len(row) <= 4:
            yield (row + [(0, 0, 0)] * (4 - len(row)) + [(0, 0, 1)] * 2)
        if len(row) == 3:
            for v, n in A:
                if len(v) == 3:
                    yield (row + [(i, 0, int(n)) for i in v])

@lru_cache(None)
def units(D):
    return [i for i in range(D) if gcd(i, D) == 1]

def dot(x, y):
    return sum((a * b for a, b in zip(x, y)))

def sol(W):
    """Enforce the signed sum identity by a unimodular change of variables."""
    H, A, B = zip(*W)
    h, a, b = (sum(H), sum(A), sum(B))
    if not a and (b or any(A)):
        A, B = (B, A)
        a, b = (b, a)
    if not a:
        assert not any(A) and (not b)
        if h % 105:
            return
        yield (H, B, 105)
        return
    g = gcd(a, b)
    aa, bb = (g, 0)
    if b:
        for j in range(-6, 7):
            if (g - b * j) % a == 0:
                aa, bb = ((g - b * j) // a, j)
                break
    else:
        aa = g // a
    assert aa * a + bb * b == g
    v = tuple((aa * x + bb * y for x, y in zip(A, B)))
    w = tuple(((-b * x + a * y) // g for x, y in zip(A, B))) if any(B) else (0,) * 6
    n = g
    while n % 2 == 0:
        n //= 2
    D = 105 * n
    d0 = -h * pow(g // n, -1, 105) % 105
    for i in range(n):
        yield (tuple((n * x + (d0 + 105 * i) * y for x, y in zip(H, v))), w, D)

def reps():
    """Normalize shifts of the surviving parameter, signs, Galois powers and permutations."""
    used = set()
    for row in protos():
        for signs in product((1, -1), repeat=5):
            for h, w, d in sol([tuple((s * k for k in r)) for r, s in zip(row, (1,) + signs)]):
                if any(w):
                    assert gcd(*w) == 1
                    e = next((k for k in product(range(-1, 2), repeat=6) if dot(k, w) == 1))
                    h = tuple(((x - y * dot(h, e)) % d for x, y in zip(h, w)))
                k = gcd(d, *h)
                d //= k
                h = tuple((v // k % d for v in h))
                u = tuple(sorted(zip(h, w)))
                if (d, u) in used:
                    continue
                for t in units(d):
                    for z in (1, -1) if any(w) else (1,):
                        used.add((d, tuple(sorted(((a * t % d, b * z) for a, b in u)))))
                yield (d, u)

def allW():
    """Undo signs at positions 13, 21, 32 after assigning the oriented values."""
    for d, u in reps():
        for v in set(permutations(u)):
            if min(v[:3]) == v[0]:
                yield (d, tuple(((z[0] * s % d, z[1] * s) for z, s in zip(v, (1, 1, 1, -1, -1, -1)))))

def angular():
    """Compute four times (x2, x3, b1, b2, b3) and verify the inverse identities."""
    for d, W in allW():
        laws = [(-2, 0, -2, 0, 2, 2), (-2, 0, 0, 0, 0, 2), (-1, 0, 0, -1, 0, 0), (-1, 0, -1, -1, 0, 1), (-1, 1, 0, -1, -1, 0)]
        v, w = zip(*W)
        b, c, x, y, z = [(dot(l, v) % d, dot(l, w)) for l in laws]
        X = ((0, 0), b, c)
        Y = (x, y, z)
        for (i, j), (v, t) in zip(((0, 1), (1, 2), (2, 0), (0, 2), (1, 0), (2, 1)), W):
            assert (2 * X[i][0] + 4 * Y[j][0] - 2 * sum((a for a, h in Y)) - 4 * v) % d == 0
            assert 2 * X[i][1] + 4 * Y[j][1] - 2 * sum((h for a, h in Y)) == 4 * t
        if len(set(((0, 0), b, c))) < 3 or len(set((x, y, z))) < 3:
            continue
        if x == (0, 0) or b == y or c == z:
            continue
        yield (d, (b, c, x, y, z))

def canonical(t, d):
    """Normalize a one-parameter line under reindexing, rotation and parameter changes."""
    assert d == 3
    b, c, x, y, z = t
    X = [(0, 0), b, c]
    Y = [x, y, z]
    out = []
    for perm in permutations(range(3)):
        A = [(a - X[perm[0]][0], h - X[perm[0]][1]) for w in (X, Y) for i in perm for a, h in [w[i]]]
        for s in (-1, 1):
            for j in range(3):
                for l in (-1, 1):
                    out.append(tuple((((s * a + j * h) % d, l * h) for a, h in A[1:])))
    return min(out)

def reps3():
    return sorted({canonical(T, d) for d, T in angular() if any((b for a, b in T))})

def coef(S, w, T, q):
    """Modular coefficients of the centered determinant in c."""
    b, c, x, y, z = S
    J = lambda a, h: pow(w, a, q) * pow(T, h, q) % q
    A = []
    for (a, h), (f, g) in zip(((0, 0), b, c), (x, y, z)):
        A.append(((J(-a, -h), -J(-f, -g)), (-J(a, h), J(f, g)), J(a - f, h - g) - J(f - a, g - h)))
    P = [0] * 3
    for (i, j, k), sgn in zip(permutations(range(3)), [1, -1, -1, 1, 1, -1]):
        for a, b in product(range(2), repeat=2):
            P[a + b] += sgn * A[i][0][a] * A[j][1][b] * A[k][2]
    return tuple((v % q for v in P))

def res(P, Q, q):
    """Quadratic resultant in c squared from two successive conjugates."""
    a, b, d = P
    c, f, g = Q
    l, m, n = ((c - f + g) % q, (2 * f - 4 * g) % q, 4 * g % q)
    r, s, t = (a * a, 2 * a * d - b * b, d * d)
    return ((r * n - t * l) ** 2 - (r * m - s * l) * (s * n - t * m)) % q

def root3(q):
    return next((j for j in range(2, q) if pow(j, 3, q) == 1))
from math import lcm, isqrt

def forms(S):
    """Laurent expansion in T with coefficients represented by 1 and omega."""
    b, c, x, y, z = S

    def N(v):
        return (-v[0] % 3, -v[1])

    def M(u, v):
        return ((u[0] + v[0]) % 3, u[1] + v[1])

    def A(v, w):
        return [[(0, N(v), 1), (1, N(w), -1)], [(0, v, -1), (1, w, 1)], [(0, M(v, N(w)), 1), (0, M(w, N(v)), -1)]]
    rows = [A((0, 0), x), A(b, y), A(c, z)]
    H = Counter()
    for (i, j, k), sgn in zip(permutations(range(3)), [1, -1, -1, 1, 1, -1]):
        for terms in product(rows[i][0], rows[j][1], rows[k][2]):
            u, w, v = zip(*terms)
            r, h = M(w[0], M(w[1], w[2]))
            a = sgn * v[0] * v[1] * v[2]
            if r == 2:
                for s in (0, 1):
                    H[sum(u), s, h] -= a
            else:
                H[sum(u), r, h] += a
    return {k: v for k, v in H.items() if v}

def plus(x, y):
    return ((x[0] + y[0]) % 3, x[1] + y[1])

def minus(x, y):
    return ((x[0] - y[0]) % 3, x[1] - y[1])

def expected(S, m=3):
    u, v, x, y, z = S
    return 3 * u[0] % m == 3 * v[0] % m == 0 and u[1] == v[1] == 0 and ((u[0] + y[0] - x[0]) % m == (v[0] + z[0] - x[0]) % m == 0) and (u[1] + y[1] == v[1] + z[1] == x[1])

def remove(F, A):
    """Exact division by 2c-[A]-[-A] if possible, after the caller scales by four."""
    n = max((k[0] for k in F))
    if n == 0:
        return
    T = Counter(F)
    H = Counter()
    for i in range(n, 0, -1):
        for (j, a, h), u in list(T.items()):
            if j != i or u == 0:
                continue
            assert u % 2 == 0
            H[i - 1, a, h] = u // 2
            del T[j, a, h]
            for r, k in [plus((a, h), A), minus((a, h), A)]:
                if r == 2:
                    for s in range(2):
                        T[i - 1, s, k] -= u // 2
                else:
                    T[i - 1, r, k] += u // 2
    if not any(T.values()):
        return {k: v for k, v in H.items() if v}

def fv(P, w, t, q):
    A = [0, 0, 0]
    for (i, a, b), v in P.items():
        A[i] += v * pow(w, a, q) * pow(t, b, q)
    return tuple((x % q for x in A))

def checkres(P, w, t, q, n):
    """An equation independent of c for degree two, one or zero."""
    R = fv(P, w, t, q)
    Q = fv(P, w * w, t * t, q)
    if n == 2:
        return res(R, Q, q)
    if n == 1:
        a, b, _ = R
        u, v, _ = Q
        return (b * b * (u - v) + 2 * a * a * v) % q
    return R[0]

def constraint(S):
    """Discard forbidden factors, then certify a nonzero eliminant and its width."""
    H = forms(S)
    if not H:
        assert expected(S)
        return
    u, v, x, y, z = S
    for a in [(0, 0), (1, 0), minus(x, (0, 0)), minus(y, u), minus(z, v)]:
        while True:
            T = remove({k: v * 4 for k, v in H.items()}, a)
            if T is None:
                break
            H = T
    n = max((k[0] for k in H))
    deg = max((k[2] for k in H)) - min((k[2] for k in H))
    bound = deg * max(1, 4 * n)
    assert any((checkres(H, root3(2017), t, 2017, n) for t in [2, 3, 5, 7, 11])), (S, H)
    return (H, n, bound)

@lru_cache(None)
def field(n):
    """Find a prime field and certify an element of exact order n."""
    for i in range(2, 200000, 2):
        q = i * n + 1
        if any((q % p == 0 for p in range(2, isqrt(q) + 1))):
            continue
        for j in range(2, min(q, 120)):
            w = pow(j, i, q)
            if all((pow(w, k, q) != 1 for k in range(1, n) if n % k == 0)):
                return (q, w)
    raise ArithmeticError(n)

@lru_cache(None)
def orders(H):
    """All odd m with phi(m) at most H."""
    primes = [q for q in range(3, H + 2, 2) if all((q % i for i in range(2, isqrt(q) + 1)))]

    def build(m, r, k):
        yield m
        for j in range(k, len(primes)):
            p = primes[j]
            if p - 1 > r:
                break
            d, s = (m * p, r // (p - 1))
            while s >= 1:
                yield from build(d, s, j + 1)
                d *= p
                s //= p
    return sorted(build(1, H, 0))

def candidates(S):
    """Conjugacy representatives of possible torsion parameter values."""
    T = constraint(S)
    if not T:
        return
    P, n, bound = T
    for m in orders(2 * bound):
        d = lcm(m, 3)
        q, w = field(d)
        for t in [1, -1] if m % 3 == 0 else [1]:
            if not checkres(P, pow(w, d // 3, q), pow(w, t * (d // m), q), q, n):
                yield (d, tuple((((a * (d // 3) + t * b * (d // m)) % d, 0) for a, b in S)))

def testfixed(d, S):
    """Test every remaining generator up to inversion for fixed angular data."""
    b, c, x, y, z = S
    if len(set(((0, 0), b, c))) < 3 or len(set((x, y, z))) < 3:
        return
    if x == (0, 0) or b == y or c == z or expected(S, d):
        return
    g = gcd(d, *(a for a, h in S))
    m = d // g
    angles = tuple(((a // g, 0) for a, h in S))
    q, w = field(m)
    if not any(coef(angles, w, 1, q)):
        issues.append((m, angles, 'coefficients'))
    for N in [m, 3 * m] + ([5 * m] if m % 5 else []) if m % 3 == 0 else [3 * m]:
        q, w = field(N)
        for j in range(1, (N + 1) // 2):
            if gcd(j, N) > 1:
                continue
            if any(((a - b) * (N // m) % N in (j, N - j) for (a, _), (b, _) in zip(((0, 0), *angles[:2]), angles[2:]))):
                continue
            counts[N] += 1
            for v in [1, -2, 4, 8, 16, 32, 64, 128, 256, 512]:
                A, B, D = coef(angles, pow(w, v * (N // m), q), 1, q)
                C = (pow(w, v * j, q) + pow(w, -v * j, q)) * pow(2, -1, q) % q
                if (A + B * C + D * C * C) % q:
                    break
            else:
                issues.append((N, j, angles))

def test():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert __debug__ and all((2017 % i != 0 for i in range(2, isqrt(2017) + 1)))
    print('fixed kernel counts', [len(fixed[k]) for k in range(1, 7)])
    print('paired kernel counts', [len(free[k]) for k in range(2, 7)])
    assert not fixed[1] and (not fixed[2]) and (not free[2])
    print('templates', sum((1 for r in reps())), 'assignments', sum((1 for r in allW())))
    print('angular charts', sum((1 for r in angular())), 'line charts', len(reps3()))
    R = [constraint(S) for S in reps3()]
    print('constraints', Counter((T[1] if T else -1 for T in R)), 'max degree', max((T[2] for T in R if T)))
    for d, S in angular():
        if not any((b for a, b in S)):
            testfixed(d, S)
    for S in reps3():
        for d, U in candidates(S):
            testfixed(d, U)
    print('tests', sum(counts.values()), 'max', max(counts), 'issues', len(issues), issues[:6])
    assert not issues and sum(counts.values()) == 281489
    print('PASS all odd orders divisible by 3 with nonzero binary word')
issues = []
counts = Counter()
test()

