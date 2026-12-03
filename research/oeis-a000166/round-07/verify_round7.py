"""Reproduce the A000166 round 7 residue counts with the Python standard library."""

from itertools import product
from math import gcd, isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def signed_row(q):
    """F_r = (-1)^r D_r, using both the signed and ordinary recurrences."""
    f = d = 1
    next_d = 0
    row = []
    for r in range(q):
        assert f == (d if r % 2 == 0 else -d) % q
        row.append(f)
        f = (1 - (r + 1) * f) % q
        d, next_d = next_d, ((r + 1) * (d + next_d)) % q
    assert f == 1
    return row


def squares(q):
    return {r * r % q for r in range(q)}


def projected_rule(q, g, order, weights, period):
    """Project actual allowable phases modulo 'order' down to 'period'."""
    bases = (25, 49, 169, 289)
    assert is_prime(q) and order % period == 0
    assert pow(g, order, q) == 1
    assert all(pow(g, h, q) == b % q for h, b in zip(weights, bases))
    row = signed_row(q)
    square = squares(q)
    kept = set()
    for h in range(order):
        r = (3 * pow(g, h, q) + 1) % q
        if row[r] in square and (q != 11 or (r - 5) % 11 in square):
            kept.add(h % period)
    return weights, period, kept


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def verify_prefix():
    specs = [
        (11, 4, 5, (4, 2, 1, 4), 5),
        (31, 9, 15, (5, 13, 11, 7), 15),
        (61, 4, 30, (22, 19, 10, 17), 15),
        (181, 4, 90, (66, 15, 74, 85), 15),
    ]
    rules = [projected_rule(*spec) for spec in specs]
    for period, prefix, expected in [(5, rules[:1], 375), (15, rules, 12600)]:
        count = sum(
            all(dot(weights, v) % d in kept for weights, d, kept in prefix)
            for v in product(range(period), repeat=4)
        )
        assert count == expected
        print(f"period {period}: {count} of {period ** 4} exponent classes")

    matrix = [spec[3] for spec in specs]
    inverse = [(3, 7, 2, 10), (12, 2, 14, 9), (8, 2, 12, 14), (8, 14, 3, 12)]
    for left, right in [(matrix, inverse), (inverse, matrix)]:
        columns = list(zip(*right))
        assert all(dot(left[i], columns[j]) % 15 == int(i == j)
                   for i, j in product(range(4), repeat=2))
    sizes = [sum(v % d in kept for v in range(15)) for _, d, kept in rules]
    assert sizes == [9, 10, 10, 14] and 9 * 10 * 10 * 14 == 12600


def verify_offsets():
    # For a prime p, test the same squares by explicit squaring and Euler's criterion.
    p, q = 103, 16481
    assert is_prime(p) and is_prime(q) and gcd(p, q) == 1
    good_by_modulus = {}
    ordinary_counts = {}
    for modulus, offset_prime, offset in [(p, p, 2), (p**2, p, 2), (q, q, 3)]:
        row = signed_row(modulus)
        square = squares(modulus)
        offset_squares = squares(offset_prime)
        assert offset_squares == {v for v in range(offset_prime)
                                  if pow(v, (offset_prime - 1)//2, offset_prime) in (0, 1)}
        if modulus == p**2:
            # A unit square modulo p lifts to a square modulo p². A nonunit
            # square modulo p² is zero. Check every residue against this description.
            assert square == {v for v in range(modulus)
                              if v == 0 or (v % p != 0 and v % p in offset_squares)}
        ordinary = {u for u in range(modulus) if row[(3*u*u + 1) % modulus] in square}
        offset_ok = {u for u in range(modulus) if (u*u - offset) % offset_prime in offset_squares}
        good_by_modulus[modulus] = ordinary & offset_ok
        ordinary_counts[modulus] = len(ordinary)
        print(f"modulus {modulus}: ordinary {len(ordinary)}, offset {len(offset_ok)}, "
              f"intersection {len(ordinary & offset_ok)}")
    good_p = good_by_modulus[p]
    good_p2 = good_by_modulus[p**2]
    assert (len(good_p), len(good_p2), len(good_by_modulus[q])) == (36, 3300, 4240)
    row_p = signed_row(p)
    singular = sorted(u for u in good_p if row_p[(3*u*u + 1) % p] == 0)
    lifts = {u: [v for v in range(u, p**2, p) if v in good_p2] for u in singular}
    assert lifts == {10: [2894], 38: [6321], 65: [4288], 93: [7715]}
    assert all(sum(v in good_p2 for v in range(u, p**2, p)) == p
               for u in good_p if u not in singular)
    print(f"lifts at zero residues: {lifts}")

    # Coprimality gives an exact product by the Chinese remainder theorem.
    period = p**2 * q
    count = len(good_p2) * len(good_by_modulus[q])
    before_offsets = ordinary_counts[p**2] * ordinary_counts[q]
    assert (count, period) == (13992000, 174846929)
    print(f"two ordinary tests: {before_offsets} of {period}")
    print(f"ordinary and offset tests: {count} of {period} ({100*count/period:.6f}%)")


if __name__ == "__main__":
    verify_prefix()
    verify_offsets()
