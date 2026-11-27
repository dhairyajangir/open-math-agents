"""Search the excess-630 odd-weird route with exact arithmetic.

See https://www.proofatlas.ai/collaboration/odd-weird-numbers/ for the route.
For t supported on primes above 630, the required equation is
32656 * sigma(t) - 32865 * t = 105.
"""

from fractions import Fraction
from math import isqrt, prod

A, B, C = 32656, 32865, 105
RATIO = Fraction(B, A)
FIRST_PRIMES = (631, 641, 643, 647, 653)


def prime_list(limit, minimum=631):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = b'\x00' * ((limit - p*p) // p + 1)
    return tuple(p for p in range(max(2, minimum), limit + 1) if sieve[p])


def bound_for_five_bases():
    largest_four_limit = prod(Fraction(p, p - 1) for p in FIRST_PRIMES[:4])
    if largest_four_limit >= RATIO:
        raise ArithmeticError('The four-prime limiting index must be deficient')
    # For the largest base p, L * p/(p-1) > B/A is necessary.
    return RATIO // (RATIO - largest_four_limit)


def five_base_supports(primes):
    """Yield all five-prime supports whose limiting index exceeds B/A."""
    count = len(primes)

    def search(prefix, start, numerator, denominator):
        missing = 5 - len(prefix)
        if missing == 0:
            yield prefix
            return

        for index in range(start, count - missing + 1):
            # The following consecutive bases maximize the remaining ratios.
            block = primes[index : index + missing]
            upper_num = numerator * prod(block)
            upper_den = denominator * prod(p - 1 for p in block)
            if A * upper_num <= B * upper_den:
                break

            p = primes[index]
            if missing == 1:
                yield (*prefix, p)
            else:
                yield from search((*prefix, p), index + 1, numerator * p,
                                  denominator * (p - 1))

    yield from search((), 0, 1, 1)


def prime_power_terms(p, exponent):
    power = p ** exponent
    return power, (p * power - 1) // (p - 1)


def equation_value(primes, exponents):
    values = [prime_power_terms(p, e) for p, e in zip(primes, exponents)]
    return A * prod(s for _, s in values) - B * prod(n for n, _ in values)


def search_exponents(primes, statistics, minima=None, fixed=None, balance=(A, B, C)):
    """Exhaust all positive exponents for one support, without an assumed cap."""
    a, b, c = balance
    # Divide the equation by t. Its left-minus-right side has the sign of
    # equation_value - C and strictly increases in each exponent.
    def search(fixed, remaining, minima, fixed_n, fixed_s):
        statistics['boxes'] += 1
        min_values = [prime_power_terms(primes[i], minima[i]) for i in remaining]
        low_n = fixed_n * prod(n for n, _ in min_values)
        low_s = fixed_s * prod(s for _, s in min_values)
        low_value = a * low_s - b * low_n
        if low_value >= c:
            if low_value == c:
                yield tuple(fixed.get(i, minima[i]) for i in range(len(primes)))
            return
        if not remaining:
            return

        upper_num = fixed_s * prod(primes[i] for i in remaining)
        upper_den = fixed_n * prod(primes[i] - 1 for i in remaining)
        if a * upper_num <= b * upper_den:
            return

        # Raising all remaining exponents to this common floor eventually
        # makes the normalized difference positive. Thus some exponent lies
        # below cutoff. Enumerate the *first* such coordinate to partition.
        cutoff = 1
        while True:
            tail = [prime_power_terms(primes[i], max(cutoff, minima[i])) for i in remaining]
            tail_value = a * fixed_s * prod(s for _, s in tail) - b * fixed_n * prod(n for n, _ in tail)
            if tail_value >= c:
                break
            cutoff *= 2
        statistics['max_cutoff'] = max(statistics['max_cutoff'], cutoff)
        if tail_value == c:
            yield tuple(fixed.get(i, max(minima[i], cutoff)) for i in range(len(primes)))

        tightened = list(minima)
        for i in remaining:
            other = tuple(j for j in remaining if j != i)
            for e in range(tightened[i], cutoff):
                p, s = prime_power_terms(primes[i], e)
                fixed[i] = e
                yield from search(fixed, other, tightened, fixed_n * p, fixed_s * s)
                del fixed[i]
            tightened[i] = max(cutoff, tightened[i])

    fixed = {} if fixed is None else dict(fixed)
    minima = [1] * len(primes) if minima is None else minima
    fixed_values = [prime_power_terms(primes[i], e) for i, e in fixed.items()]
    return search(fixed, tuple(i for i in range(len(primes)) if i not in fixed), minima,
                  prod(n for n, _ in fixed_values), prod(s for _, s in fixed_values))


def main():
    limit = bound_for_five_bases()
    print(f'Five-base maximum-prime bound: {limit}', flush=True)
    statistics = {'supports': 0, 'boxes': 0, 'max_cutoff': 1}
    for support in five_base_supports(prime_list(limit)):
        statistics['supports'] += 1
        for exponents in search_exponents(support, statistics):
            assert equation_value(support, exponents) == C
            multiplier = prod(p ** e for p, e in zip(support, exponents))
            print('WITNESS', tuple(zip(support, exponents)), 98595 * multiplier, flush=True)
            return
        if statistics['supports'] % 200_000 == 0:
            print(statistics, flush=True)
    print('EXHAUSTED', statistics, flush=True)


if __name__ == '__main__':
    main()
