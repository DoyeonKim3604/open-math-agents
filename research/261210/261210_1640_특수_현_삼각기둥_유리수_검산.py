"""Check the three horizontal perimeter-antipode candidates in a 3-4-5 prism.

Run with Python 3. Only Fraction and integer square roots are used.
The analytic proof eliminates nonhorizontal chords and chords missing vertices.
"""

from fractions import Fraction as F
from math import isqrt


def diff(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def whole_sqrt(x):
    value = isqrt(x)
    assert value * value == x
    return value


def radicand(a, b, normal):
    edge = diff(b, a)
    # The cut is z = normal . (x - p) / 10.
    # Return the square of ten times the lifted length.
    value = 100 * dot(edge, edge) + dot(edge, normal) ** 2
    assert value.denominator == 1
    return int(value)


def radical_interval(radicands):
    scale = 10**6
    lower = sum(isqrt(value * scale**2) for value in radicands)
    return F(lower, scale), F(lower + len(radicands), scale)


def check_vertex(vertices, index, normal):
    p, v, w = (vertices[(index + i) % 3] for i in range(3))
    side_lengths = [whole_sqrt(dot(diff(a, b), diff(a, b)))
                    for a, b in [(p, v), (v, w), (w, p)]]
    half_perimeter = F(sum(side_lengths), 2)
    fraction = (half_perimeter - side_lengths[0]) / side_lengths[1]
    assert 0 < fraction < 1
    q = tuple(x + fraction * (y - x) for x, y in zip(v, w))

    assert dot(normal, diff(q, p)) == 0
    assert all(abs(dot(normal, diff(vertex, p))) < 10 for vertex in vertices)
    left = [radicand(p, v, normal), radicand(v, q, normal)]
    right = [radicand(p, w, normal), radicand(w, q, normal)]
    low_left, high_left = radical_interval(left)
    low_right, high_right = radical_interval(right)
    assert high_left < low_right or high_right < low_left
    sign = ">" if high_right < low_left else "<"
    print(f"{'ABC'[index]}: Q=({q[0]}, {q[1]}), roots {left} {sign} {right}")


if __name__ == "__main__":
    points = [(0, 0), (3, 0), (0, 4)]
    for index, normal in enumerate([(-2, 1), (1, 1), (2, 1)]):
        check_vertex(points, index, normal)
