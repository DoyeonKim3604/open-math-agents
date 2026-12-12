"""Exact finite diagnostic for MO 423115, not a counterexample to the MO question.

Run with Python 3.10 or later. Only the standard library is needed.
Actors 0 and 1 denote Alice and Bob. Both functions return Alice's score
minus Bob's. The exact function implements the ordinary minimax game and
does not use any proposed reduction or dominance test.
"""
from functools import cache

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")


def exact(items, order):
    """Unrestricted minimax. The remaining items are represented by a bit mask."""
    n = len(items)

    @cache
    def value(mask):
        j = n - mask.bit_count()
        if j == len(order):
            return 0
        available = (i for i in range(n) if mask >> i & 1)
        if order[j] == 0:
            return max(items[i][0] + value(mask ^ (1 << i)) for i in available)
        return min(-items[i][1] + value(mask ^ (1 << i)) for i in available)

    return value((1 << n) - 1)


def proposed(items, order):
    """The attempted recurrence in the companion note. It is false."""
    items = tuple(sorted(items, key=lambda t: -sum(t)))

    @cache
    def value(i, word):
        if not word:
            return 0
        k = word.count(0)
        ell = word.count(1)
        if k == 0:
            return -sum(sorted((b for a, b in items[i:]), reverse=True)[:ell])
        if ell == 0:
            return sum(sorted((a for a, b in items[i:]), reverse=True)[:k])

        a, b = items[i]
        A = sorted((s for s, t in items[i + 1:]), reverse=True)
        B = sorted((t for s, t in items[i + 1:]), reverse=True)
        x = word.index(0)
        y = word.index(1)
        X = a + value(i + 1, word[:x] + word[x + 1:])
        Y = -b + value(i + 1, word[:y] + word[y + 1:])

        if a + b >= A[k - 1] + B[ell - 1]:
            return X if word[0] == 0 else Y

        U = sum(A[:k]) - sum(B[:ell])
        if word[0] == 0:
            return max(X, min(U, Y))
        return min(Y, max(U, X))

    return value(0, order)


def check(name, items, expected):
    order = (0, 1) * 6
    assert len(items) == 15
    assert all(min(t) >= 0 for t in items)
    result = exact(items, order), proposed(items, order)
    assert result == expected
    print(name, "exact", result[0], "proposed", result[1])


if __name__ == "__main__":
    example = (
        (5000, 5000), (5000, 5000), (5000, 5000), (5000, 5000),
        (4352, 5037), (3577, 5600), (3828, 5079), (3605, 5143),
        (3084, 5625), (5795, 457), (5383, 571), (611, 5225),
        (5270, 545), (5402, 328), (5326, 171),
    )
    check("base", example, (504, 467))
    # The totals of this second example are all distinct.
    distinct = tuple((100 * a + 15 - i, 100 * b)
                     for i, (a, b) in enumerate(example))
    assert len(set(map(sum, distinct))) == len(distinct)
    check("distinct", distinct, (50432, 46732))

