"""Certify all positive counts through 1827 using divisors of 2**a * 5**b."""

import argparse


def divisor_counts(bound):
    # Prefix indexes are offset by one so that empty rectangles have sum zero.
    counts = [[0] * (bound + 2) for _ in range(bound + 2)]
    witnesses = {}
    for a in range(bound + 1):
        divisor = 2**a
        for b in range(bound + 1):
            digit_sum = sum(int(digit) for digit in str(divisor))
            is_niven = int(divisor % digit_sum == 0)
            count = (
                counts[a][b + 1]
                + counts[a + 1][b]
                - counts[a][b]
                + is_niven
            )
            counts[a + 1][b + 1] = count
            witnesses.setdefault(count, (a, b))
            divisor *= 5
    return counts, witnesses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=int, help="print one exponent pair for the requested count")
    args = parser.parse_args()

    counts, witnesses = divisor_counts(132)
    c100 = counts[101][101]
    if c100 != 1827:
        raise AssertionError(f"unexpected number of Niven divisors of 10**100: {c100}")
    missing = [n for n in range(1, c100 + 1) if n not in witnesses]
    if missing:
        raise AssertionError(f"missing counts: {missing}")

    print(f"Niven divisors of 10**100: {c100}")
    print(f"Every count from 1 through {c100} occurs with 0 <= a,b <= 132.")
    if args.witness is not None:
        if args.witness not in witnesses:
            parser.error("the search did not find that count")
        a, b = witnesses[args.witness]
        print(f"count {args.witness}: k = 2**{a} * 5**{b}")


if __name__ == "__main__":
    main()
