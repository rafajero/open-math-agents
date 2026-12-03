"""Independent finite checks of the parameter-dependent prime tests for A000166."""

from math import factorial, isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def primes_through(limit):
    return [n for n in range(2, limit + 1) if is_prime(n)]


def left_factorial_mod(p):
    total, term = 0, 1
    for k in range(1, p + 1):
        total = (total + term) % p
        term = term * k % p
    return total


def signed_row_from_derangements(p):
    # Independent two-step recurrence for D_j. Record F_j = (-1)^j D_j.
    d, following = 1, 0
    row = []
    for j in range(p):
        row.append((d if j % 2 == 0 else -d) % p)
        d, following = following, (j + 1) * (d + following) % p
    return row


def make_rows(primes):
    result = {}
    for p in primes:
        left = left_factorial_mod(p)
        row = signed_row_from_derangements(p)
        squares = {i*i % p for i in range(p)}
        assert left == row[-1]
        result[p] = left, row, squares
    return result


def mark(bits, residue, p):
    length = len(range(residue, len(bits), p))
    bits[residue::p] = bytes(length)


def finite_search(limit=1_000_000, prime_bound=251):
    primes = primes_through(prime_bound)
    rows = make_rows(primes)
    # Parity and the 3-adic obstruction from round 7 already settle the complement.
    live = bytearray(int(u > 1 and u % 6 in (1, 5)) for u in range(limit + 1))
    print(f"eligible u in [2,{limit}]: {sum(live)}")
    rejected_primes = []
    for p, (left, _, squares) in rows.items():
        if 3 * (left - 1) % p not in squares:
            rejected_primes.append(p)
            mark(live, 0, p)
    print(f"after normalized cofactor: {sum(live)}")
    print(f"excluded prime divisors <= {prime_bound}: {rejected_primes}")

    fact, prefix = 1, 0
    last_examples = []
    for s in range(prime_bound):
        before = sum(live)
        if before <= 20:
            last_examples = [(u, s) for u, v in enumerate(live) if v]
        for p, (left, row, squares) in rows.items():
            if s >= p:
                continue
            value = fact * (left - prefix) % p
            # In the nonzero factorial range, compare with the actual signed row.
            assert (value in squares) == (row[p - 1 - s] in squares)
            if value in squares:
                continue
            for r in range(p):
                if (3*r*r + 2 + s) % p == 0:
                    mark(live, r, p)
        after = sum(live)
        if s in (0, 1, 2, 3, 5, 10, 20) or (before != after and after < 20):
            print(f"surviving after s <= {s}: {after}")
        if not after:
            break
        prefix, fact = prefix + fact, fact * (s + 1)
    else:
        raise AssertionError("the selected finite search left survivors")

    # Verify coverage independently, parameter by parameter, through D rather
    # than through a left-factorial sum. Every success supplies an actual divisor.
    independent = []
    for p, (_, row, squares) in rows.items():
        bad_factor = 3 * (row[-1] - 1) % p not in squares
        independent.append((p, bad_factor, row, squares))

    def witness(u, cap):
        n = 3*u*u + 1
        for p, bad_factor, row, squares in independent:
            if bad_factor and u % p == 0:
                return p, -1
            shift = (-n-1) % p
            if shift <= cap and row[n % p] not in squares:
                assert (n+shift+1) % p == 0
                return p, shift
        return None

    checked = 0
    for u in range(2, limit + 1):
        if u % 6 in (1, 5):
            assert witness(u, s) is not None, u
            checked += 1
    print(f"independent divisor witnesses: {checked}, p <= {prime_bound}, s <= {s}")
    for u, t in last_examples:
        if t == s:
            assert witness(u, s-1) is None
            print(f"last layer: u={u}, witness={witness(u, s)}")
    return s


def check_examples():
    # u=151 passes the four local tests compared in round 7.
    u = 151
    for q, p, d in [(103**2, 103, 2), (16481, 16481, 3)]:
        row = signed_row_from_derangements(q)
        assert row[(3*u*u+1) % q] in {i*i % q for i in range(q)}
        assert (u*u-d) % p in {i*i % p for i in range(p)}
    assert left_factorial_mod(151) == 10
    assert pow(27, 75, 151) == 150
    # Seeds used in the prime-cutoff proof, including the p-squared ordinary test.
    for q, j, root in [(103**2, 76, 1617), (103, 76, 31), (16481, 4, 3)]:
        assert signed_row_from_derangements(q)[j] == root*root % q
    assert 34**2 % 103 == (5**2-2) % 103
    assert 6968**2 % 16481 == (1**2-3) % 16481
    # A seed which survives the cofactor test and the u²+1 test, with all
    # prime factors of these two numbers accounted for.
    assert 59**2 + 1 == 2*1741
    for p, factor, root in [(59, 3, 9), (1741, 1, 451)]:
        assert is_prime(p)
        assert root**2 % p == factor*(left_factorial_mod(p)-1) % p
    n = 3*59**2 + 1
    assert (n+5+1) % 19 == 0
    assert factorial(5)*(left_factorial_mod(19)-sum(factorial(i) for i in range(5))) % 19 == 2
    assert 2 not in {i*i % 19 for i in range(19)}
    # A larger divisor resolves the last example without a translated test.
    assert 358609 == 97*3697 and is_prime(3697)
    assert left_factorial_mod(3697) == 3210
    assert pow(3*(3210-1), (3697-1)//2, 3697) == 3697-1
    # Explicit example in u = 1 (mod 4D_13). Its witness divides u-2.
    signed13 = -2290792932
    assert signed_row_from_derangements(10609)[13] == signed13 % 10609
    period = -4*signed13
    u = period + 1
    p = 3989191
    assert is_prime(2297) and is_prime(p) and u-2 == 2297*p
    assert (3*u*u + 1) % p == 13 and pow(signed13, (p-1)//2, p) == p-1
    # Shifts t=2 and t=4 of the parameter behave differently on u=295.
    assert 295-2 == 293 and 295+2 == 3**3*11
    assert all(is_prime(p) and signed13 % p in {i*i % p for i in range(p)}
               for p in (293, 3, 11))
    assert (295-4) % 97 == 0 and (3*295**2+1) % 97 == 49
    assert signed_row_from_derangements(97)[49] == 42
    assert 42 not in {i*i % 97 for i in range(97)}


if __name__ == "__main__":
    check_examples()
    finite_search()
