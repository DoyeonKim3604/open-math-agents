"""Exact dyadic checkpoint certificate for OEIS A357993 (Python 3.10+).
Run: python3 -B <this file> 2048 .  No packages or external inputs.
No assertion below is a conjectural assumption. A missed synchronization
or a violated invariant aborts the computation instead of advancing.
"""
import hashlib
import sys

def verify(top=2048):
    if not (3 <= top <= 100000) or not __debug__:
        raise ValueError("Run without -O, 3 <= top <= 100000")
    cap = max(512, 10*top)
    k = (2*cap).bit_length()
    queue = list(range(1,k+1))
    S = [None]
    value = 1  # first request has rank 1
    for i in range(1,cap+1):
        # after step i all integers greater than i+k are unused
        value = queue.pop(value.bit_count()-1)
        queue.append(i+k)
        S.append((value,tuple(queue)))
    hit = {v:i for i,(v,_) in enumerate(S[1:],1)}
    score = (-100000,1)
    digest = hashlib.sha256()
    latest = 0
    slack = 10**20
    for e in range(3,top+1):
        if e <= 7:
            delay = hit[1<<e] - (1<<e)
            d = 0
        else:
            # The full state after X-e picks is encoded by T (weights of
            # the e-1 unused positives below X), plus the unused tail X,...
            # The last value is X-3 of weight e-1.  X denotes 2**e.
            if e == 8:
                last, q = S[256-8]
                assert last == 253 and q[7] == 256
                T = [x.bit_count() for x in q[:7]]
            assert len(T) == e-1
            # Positive integers represent weights of old entries below X.
            # Entry -q represents the actual number X+q, including -0.
            A = T + [0]
            w = e-1
            delay = None
            # j <= 2**e keeps every selected nonnegative offset below X,
            # and d <= X-e keeps the synchronization before the next cut.
            limit = min(cap + e-1, (1<<e)-1)
            for j in range(1,limit+1):
                assert 1 <= w <= e
                u = A.pop(w-1)
                A.append(-j)
                w = u if u>0 else 1+(-u).bit_count()
                if u == 0:
                    assert delay is None
                    delay = j-e
                    if not delay < 2*e:
                        raise ArithmeticError(("counterexample",e,delay))
                d = j-e+1
                if d<=0 or delay is None or u>=0 or A[1]>=0 or S[d][0]!=-u:
                    continue
                # Compare the remaining e-1 entries against the canonical
                # unused numbers <= j=d+e-1. Both sets continue consecutively
                # above their stored part. No finite hash comparison is used.
                q = S[d][1]
                if any(A[i+1] != -q[i] for i in range(min(k,e-1))):
                    continue
                first = A[0]
                assert first != 0
                v = first if first>0 else 1+(-first).bit_count()
                T = [v]+[x+1 for x in T]
                break
            else:
                raise RuntimeError(("checkpoint not reached",e))
        assert delay < 2*e
        if delay*score[1] > score[0]*e:
            score = delay,e
        slack = min(slack,2*e-delay)
        latest = max(latest,d)
        digest.update(f"{e} {delay} {d}\n".encode("ascii"))
        if e in (8, 22, 139, top) or e%1000==0:
            print("e, delay, sync",e,delay,d,flush=True)
    print("checked",top-2,"exponents, maximum delay/e",score)
    print("min 2e-delay",slack,"max synchronization index",latest)
    print("SHA256(e delay d LF)",digest.hexdigest())

if __name__=="__main__":
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 2048)
