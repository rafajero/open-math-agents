"""Reproduce the A000166 round 10 computations with the Python standard library."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round-09"))
import verify_round9 as prior


def round_nine_remainder():
    """Recover the exact parameter set, including all index hypotheses of H2."""
    candidates, small_tests = prior.offset_experiment()
    candidates = [u for u in candidates if prior.meets_h2_index_conditions(u, small_tests)]
    assert len(candidates) == 1300
    factors = prior.smallest_prime_factors(2237)
    for p in range(73, 2238, 2):
        if factors[p] != p:
            continue
        row = prior.signed_table(p)
        remaining = []
        for u in candidates:
            n = 3*u*u+1
            if row[n % p] or prior.signed_falling_sum(n, p) == 0:
                remaining.append(u)
        candidates = remaining
    assert len(candidates) == 794 and candidates[0] == 281
    return candidates


def offset_eight(candidates):
    """Fully factor both neighbours and cross-check against an independent sieve."""
    bound = max(candidates) + 8
    spf = prior.smallest_prime_factors(bound)
    seed = -prior.derangement(193)
    marked = bytearray(bound + 1)
    for p in range(3, bound + 1, 2):
        if spf[p] != p or prior.jacobi(seed, p) != -1:
            continue
        for start in (8 % p, -8 % p):
            marked[start::p] = bytes([1]) * len(range(start, bound + 1, p))

    counts = Counter()
    remaining = []
    for u in candidates:
        n = 3*u*u+1
        directions = []
        for neighbour in (u - 8, u + 8):
            hit = False
            for p in prior.prime_divisors(neighbour, spf):
                value = 1
                for j in range(1, n % p + 1):
                    value = (1 - j * value) % p
                assert value == seed % p
                hit |= pow(value, (p-1)//2, p) == p-1
            directions.append(hit)
        counts[tuple(directions)] += 1
        assert bool(marked[u]) == any(directions)
        if not any(directions):
            remaining.append(u)
    print("offset 8 counts by (minus, plus):", sorted(counts.items()))
    print("offset 8 detections:", len(candidates)-len(remaining), "of", len(candidates))
    print("remaining:", len(remaining), "first ten:", remaining[:10])
    assert len(remaining) == 94 and remaining[0] == 1091
    return remaining


def check_full_target_filters(candidates):
    """Check every residue of the two prime squares, independently of u."""
    allowed = []
    remaining = candidates
    for p, roots, expected in (
            (83, {1: 1, 28: 5008}, 3405),
            (2237, {1: 1, 20: 2948386, 1995: 2556649}, 2592686)):
        q = p*p
        squares = bytearray(q)
        for x in range(q//2 + 1):
            squares[x*x % q] = 1
        base = prior.signed_table(p)
        assert set(roots) == {r for r, value in enumerate(base) if value == 0}
        mod_p_squares = {x*x % p for x in range(p)}
        admissible = [value in mod_p_squares for value in base]
        # Use the unsigned two-term D recurrence, then restore the sign.
        prev, curr = 1, 0
        total = 0
        for j in range(q):
            r = j % p
            keep = admissible[r] and (r not in roots or j == roots[r])
            signed = prev if j % 2 == 0 else -prev
            assert keep == bool(squares[signed % q])
            total += keep
            prev, curr = curr, (j+1)*(prev+curr) % q
        assert total == expected
        allowed.append(total)
        accepted = []
        for u in remaining:
            n = 3*u*u+1
            j, r = n % q, n % p
            keep = admissible[r] and (r not in roots or j == roots[r])
            assert keep == bool(squares[prior.signed_falling_sum(n, p)])
            if keep:
                accepted.append(u)
        remaining = accepted
        print("square classes modulo", q, ":", total)
    print("combined square classes:", allowed[0]*allowed[1], "of", (83*2237)**2)
    assert len(remaining) == 27 and remaining[0] == 1091
    print("two-prime filters on offset-8 survivors:", len(candidates), "to", len(remaining))
    return remaining


def exact_prime_scan(candidates, bound=17627):
    """Scan the same prime interval for every surviving parameter."""
    spf = prior.smallest_prime_factors(bound)
    indices = {u: 3*u*u+1 for u in candidates}
    first = {}
    by_last_prime = []
    for p in range(2239, bound+1, 2):
        if spf[p] != p:
            continue
        signed = prior.signed_table(p)
        remainders = {n % p for n in indices.values()}
        prev, curr = 1, 0
        for j in range(max(remainders)+1):
            if j in remainders:
                assert signed[j] == (prev if j % 2 == 0 else -prev) % p
            prev, curr = curr, (j+1)*(prev+curr) % p
        roots = {r for r in remainders if signed[r] == 0}
        if not roots:
            continue

        q = p*p
        wanted = roots | {p+r for r in roots}
        values = {}
        prev, curr = 1, 0
        for j in range(max(wanted)+1):
            if j in wanted:
                values[j] = (prev if j % 2 == 0 else -prev) % q
            prev, curr = curr, (j+1)*(prev+curr) % q
        for u, n in indices.items():
            k, r = divmod(n, p)
            if r not in roots:
                continue
            value = (values[r]+k*(values[p+r]-values[r])) % q
            assert value % p == 0 and value == prior.signed_falling_sum(n, p)
            if value:
                first.setdefault(u, (p, value))
                if p == bound:
                    by_last_prime.append(u)

    assert first[1091] == (17627, 42445816)
    p, r = 17627, 10190
    q = p*p
    start = prior.signed_falling_sum(r, p)
    slope = (prior.signed_falling_sum(r+p, p)-start) % q
    assert (start, slope) == (p*351, p*14583)
    assert [i for i in range(p) if (start+i*slope) % q == 0] == [7198]
    exceptional = {b+p*k for b in (1091, 16536) for k in range(p)
                   if (3*(b+p*k)**2+1) % q == 126889336}
    assert exceptional == {21909270, 288801859}

    remaining = [u for u in candidates if u not in first]
    assert len(first) == 8 and len(remaining) == 19 and remaining[0] == 30121
    assert by_last_prime == [1091]
    print("exact factors for 2237 < p <=", bound, ":", len(first), "of", len(candidates))
    print("first witness per parameter:", sorted(first.items()))
    print("parameters detected by", bound, "alone:", by_last_prime)
    print("remaining after the full interval:", remaining)
    return remaining


if __name__ == "__main__":
    after_eight = offset_eight(round_nine_remainder())
    after_two_primes = check_full_target_filters(after_eight)
    exact_prime_scan(after_two_primes)
