"""Exact coefficient check for the two-by-two trace resolvent inequality.

Run with Python 3.10+. All polynomials have integer coefficients in a,b,c,h,v,t.
The calculation builds the matrices and the two resolvent numerators directly.
"""
from collections import Counter
from itertools import product


class Polynomial(dict):
    def __add__(self, other):
        other = as_polynomial(other)
        result = Counter(self)
        result.update(other)
        return Polynomial({k: x for k, x in result.items() if x})

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({k: -x for k, x in self.items()})

    def __sub__(self, other):
        return self + -as_polynomial(other)

    def __rsub__(self, other):
        return as_polynomial(other) + -self

    def __mul__(self, other):
        other = as_polynomial(other)
        result = Counter()
        for (i, x), (j, y) in product(self.items(), other.items()):
            key = tuple(s + t for s, t in zip(i, j))
            result[key] += x * y
        return Polynomial({k: x for k, x in result.items() if x})

    __rmul__ = __mul__


ZERO = (0, 0, 0, 0, 0, 0)


def as_polynomial(x):
    if isinstance(x, Polynomial):
        return x
    return Polynomial({ZERO: x}) if x else Polynomial()


def variable(i):
    key = tuple(int(k == i) for k in range(6))
    return Polynomial({key: 1})


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2))
             for j in range(2)] for i in range(2)]


def with_identity(A, t):
    return [[A[i][j] + (t if i == j else 0) for j in range(2)] for i in range(2)]


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def adj(A):
    return [[A[1][1], -A[0][1]], [-A[1][0], A[0][0]]]


def trace(A):
    return A[0][0] + A[1][1]


def verify():
    a, b, c, h, v, t = (variable(i) for i in range(6))
    q = 1 + v * v
    m = (a + b + c) * q
    C = [[1 + h, 0], [0, 1]]
    A0 = [[a * q + b, b * v], [b * v, a * q + b * v * v]]
    B0 = [[c * q + b * v * v, -b * v], [-b * v, c * q + b]]
    for i, j in product(range(2), repeat=2):
        assert A0[i][j] + B0[i][j] == as_polynomial(m if i == j else 0)
    X = matmul(matmul(C, A0), C)
    Y = matmul(matmul(C, B0), C)
    Xt, Yt = with_identity(X, t), with_identity(Y, t)
    # This is m det(X+tI) det(Y+tI) times the proposed resolvent difference.
    right = m * det(Xt) * trace(matmul(matmul(X, Y), adj(Yt)))
    left = det(Yt) * trace(matmul(matmul(matmul(X, X), adj(Xt)), B0))
    numerator = right - left
    assert all(c > 0 and powers[4] % 2 == 0 for powers, c in numerator.items())
    groups = {k: [v for powers, v in numerator.items() if powers[5] == k]
              for k in range(4)}
    assert sum(map(len, groups.values())) == len(numerator)
    assert [len(groups[k]) for k in (3, 2, 1, 0)] == [78, 343, 529, 382]
    for k in (3, 2, 1, 0):
        print(f"t^{k}: {len(groups[k])} positive coefficients, "
              f"smallest {min(groups[k])}, largest {max(groups[k])}")


if __name__ == "__main__":
    verify()

