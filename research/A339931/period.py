"""Necessary residue test only. No terms of A339931 are sampled.
For q and depth d, a rejected nonconstant periodic coloring cannot hold on
an interval of length >= (d+q-1)*(4+M*M)+d+q with maximum height M,
provided heights at different colors always differ by at least two.
Passage of the test does NOT imply existence. Run with assertions enabled.
"""
from itertools import product

def layers(C):
    q = len(C)
    R = range(q)
    S = [set(R) for i in R]
    P = lambda i, h: (i - 4 - h*h) % q
    while True:
        T = []
        for i in R:
            j = (i+1) % q
            keep = set()
            for h in S[i]:
                p = P(j,h)
                if C[p] != C[j] or not any((z-1)%q in S[p] for z in S[j]):
                    continue
                for b in S[i-1]:
                    k = P(i,b)
                    if C[k] == C[i] and (h-1)%q in S[k]:
                        keep.add(h)
                        break
            T.append(keep)
        yield T
        if T == S:
            return
        S = T

def reject(C):
    q = len(C)
    for d,S in enumerate(layers(C), 1):
        if not all(S) or any(len(set().union(*(s for c,s in zip(C,S) if c==a))) < q
                             for a in (0,1)):
            return d
    return None

# A global color swap lets us fix the first bit to zero.
assert __debug__
for q,cap in [(2,1),(3,1),(4,3),(5,1),(6,3),(7,2),(8,4),(9,8),(12,6)]:
    depths = []
    for tail in product((0,1), repeat=q-1):
        C = (0,) + tail
        if not any(C):
            continue
        d = reject(C)
        if q == 5 and sum(C) in (1,4):
            assert d is None
        else:
            assert d is not None and d <= cap, (C,d)
            depths.append(d)
    assert max(depths) == cap
    print(q, "excluded up to color swap:", len(depths), "max depth:", cap)

# All rounds for the lone exceptional pattern lifted from period 5 to 25.
C = (0,0,0,0,1)
small,large = list(layers(C)),list(layers(C*5))
assert reject(C*5) is None and len(small) == len(large)
for S,T in zip(small,large):
    assert T == [{h for h in range(25) if h%5 in S[i%5]} for i in range(25)]
print("period 5 surviving state:", small[-1], "lift to 25 unchanged")
