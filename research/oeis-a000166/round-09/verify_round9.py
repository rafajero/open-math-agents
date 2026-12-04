"""Reproduce the A000166 square tests with the Python standard library."""
from array import array
from functools import cache
from math import isqrt

LIMIT = 1_000_000
SHIFTS = (2, 4)


def smallest_prime_factors(bound):
    factors = array("I", range(bound + 1))
    for p in range(2, isqrt(bound) + 1):
        if factors[p] == p:
            for value in range(p * p, bound + 1, p):
                if factors[value] == value:
                    factors[value] = p
    return factors


def prime_divisors(value, factors):
    while value > 1:
        p = factors[value]
        yield p
        while value % p == 0:
            value //= p


def derangement(n):
    previous, current = 1, 0
    if n == 0:
        return previous
    for j in range(2, n + 1):
        previous, current = current, (j - 1) * (current + previous)
    return current


def jacobi(a, odd):
    value = a % odd
    sign = 1
    while value:
        while value % 2 == 0:
            value //= 2
            if odd % 8 in (3, 5):
                sign = -sign
        if value % 4 == odd % 4 == 3:
            sign = -sign
        odd, value = value, odd % value
    return sign if odd == 1 else 0


def signed_table(q):
    residues = [1]
    for j in range(1, q):
        residues.append((1 - j * residues[-1]) % q)
    return residues


def small_prime_tests(primes):
    # The n-1 multiplicity condition in H2 holds since n-1 = 3u²
    # and none of that condition's eight primes is 3.
    return [(p, signed_table(p * p)) for p in primes if p <= 71]


def meets_h2_index_conditions(u, small_tests):
    n = 3 * u * u + 1
    if n <= 10_000 or n % 8 not in (4, 6):
        return False
    return all(values[n % p] % p or values[n % (p * p)] == 0
               for p, values in small_tests)


def offset_experiment():
    spf = smallest_prime_factors(LIMIT + 4)
    primes = [p for p in range(3, len(spf), 2) if spf[p] == p]
    small_tests = small_prime_tests([2, *primes])
    seeds = {t: -derangement(3 * t * t + 1) for t in SHIFTS}

    @cache
    def nonsquare(t, p):
        return pow(seeds[t] % p, (p - 1) // 2, p) == p - 1

    # Independent sieve: compute each seed by the signed first-order recurrence,
    # use Jacobi reciprocity, and strike progressions instead of factoring u±t.
    flags = {}
    for t in SHIFTS:
        signed = 1
        for j in range(1, 3 * t * t + 2):
            signed = 1 - j * signed
        assert signed == seeds[t]
        flags[t] = bytearray(LIMIT + 1)
        for p in primes:
            if jacobi(signed, p) == -1:
                for start in (t % p, -t % p):
                    count = (LIMIT - start) // p + 1
                    flags[t][start::p] = bytes([1]) * count

    counts = [0] * 4
    h2_counts = [0] * 4
    first = []
    first_h2 = []
    survivors = []
    for u in range(5, LIMIT + 1, 2):
        if not u % 3:
            continue
        mask = 0
        for bit, t in enumerate(SHIFTS):
            found = any(nonsquare(t, p) for offset in (u - t, u + t)
                        for p in prime_divisors(offset, spf))
            assert found == bool(flags[t][u]), (u, t)
            mask |= int(found) << bit
        counts[mask] += 1
        meets = meets_h2_index_conditions(u, small_tests)
        if meets:
            h2_counts[mask] += 1
        if mask == 0:
            survivors.append(u)
            if len(first) < 10:
                first.append(u)
            if meets and len(first_h2) < 10:
                first_h2.append(u)
    print("offset masks [neither, 2 only, 4 only, both]:", counts, flush=True)
    print("same masks with H2 index hypotheses:", h2_counts, flush=True)
    print("first escaping parameters:", first, flush=True)
    print("first escaping parameters with H2 index hypotheses:", first_h2, flush=True)
    for u in dict.fromkeys((first[0], first_h2[0])):
        print("prime factors at u =", u,
              {z: list(prime_divisors(z, spf)) for z in (u-2, u+2, u-4, u+4)},
              flush=True)
    assert counts == [1959, 51080, 10374, 269919]
    assert h2_counts == [1300, 34764, 7210, 187711]
    assert (first[0], first_h2[0]) == (11, 241)
    return survivors, small_tests


def signed_falling_sum(n, p):
    # F(n)=sum_i (-1)^i n(n-1)...(n-i+1). A product of 2p consecutive
    # integers is zero modulo p². The earlier zero may be used immediately.
    q = p * p
    term = total = 1
    for i in range(min(n, 2 * p - 1)):
        term = -term * ((n - i) % q) % q
        if not term:
            break
        total = (total + term) % q
    return total


def valuation_experiment(survivors, small_tests):
    bound = 2237
    factors = smallest_prime_factors(bound)
    first_witness = {}
    total_by_prime = {}
    for p in range(73, bound + 1, 2):
        if factors[p] != p:
            continue
        q = p * p
        row = [1]
        for j in range(1, 2 * p):
            row.append((1 - j * row[-1]) % q)

        # An independent second-order recurrence checks divisibility by p.
        unsigned = [1, 0]
        for j in range(2, p):
            unsigned.append((j - 1) * (unsigned[-1] + unsigned[-2]) % p)

        matches = 0
        for u in survivors:
            n = 3 * u * u + 1
            k, r = divmod(n, p)
            value = (row[r] + k * (row[p + r] - row[r])) % q
            assert (value % p == 0) == (unsigned[r] == 0)
            if unsigned[r] == 0:
                assert value == signed_falling_sum(n, p), (u, p)
                if value:
                    matches += 1
                    first_witness.setdefault(u, (p, value))
        total_by_prime[p] = matches
    h2 = [u for u in survivors if meets_h2_index_conditions(u, small_tests)]
    assert len(first_witness) == 768
    assert sum(u in first_witness for u in h2) == 506
    assert first_witness[241] == (2237, 2384642)
    assert first_witness[329] == (83, 3154)
    first_remaining = next(u for u in h2 if u not in first_witness)
    assert first_remaining == 281
    for t in (6, 8):
        seed = -derangement(3*t*t+1)
        witnesses = {p for z in (281-t, 281+t) for p in prime_divisors(z, factors)
                     if jacobi(seed, p) == -1}
        assert witnesses == (set() if t == 6 else {17})
    print("witness prime range:", 73, bound, flush=True)
    print("exact prime divisor found among all survivors:", len(first_witness), "/", len(survivors),
          flush=True)
    print("among survivors satisfying H2 index hypotheses:",
          sum(u in first_witness for u in h2), "/", len(h2), flush=True)
    print("sample witnesses (parameter, first prime and signed residue):",
          [(u, first_witness.get(u)) for u in (11, 95, 241, 281, 329)], flush=True)
    print("first H2 survivors of both methods:", [u for u in h2 if u not in first_witness][:10],
          flush=True)
    print("at 281: offset 6 misses; offset 8 yields prime 17", flush=True)
    print("most effective single prime:", max(total_by_prime.items(), key=lambda item: item[1]),
          flush=True)
    for p, u, exceptional_n, exceptional_u in (
            (83, 329, 5008, [2576, 4313]),
            (2237, 241, 2556649, [1382707, 3621462])):
        q = p * p
        n = 3 * u * u + 1
        r = n % p
        a = signed_falling_sum(r, p)
        b = signed_falling_sum(p + r, p) - a
        assert a % p == b % p == 0 and b % q
        k = (-(a // p) * pow(b // p, -1, p)) % p
        assert r + k * p == exceptional_n
        lifts = [v for base in (u % p, -u % p) for v in range(base, q, p)]
        assert sorted(v for v in lifts if (3*v*v+1) % q == exceptional_n) == exceptional_u
        print("prime, ordinary root, lift coefficients, exceptional index, exceptional parameters:",
              p, r, a//p, (b//p)%p, exceptional_n, exceptional_u, flush=True)


if __name__ == "__main__":
    valuation_experiment(*offset_experiment())
