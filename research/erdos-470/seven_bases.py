"""Exhaust a smallest-prime shard for seven-base excess-630 multipliers."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from math import prod

from excess630 import A, B, C, equation_value, prime_list
from six_bases import check_prefix


def prefixes(primes, smallest, bound):
    """Yield six-prime prefixes with a potentially abundant seventh extension."""

    def search(prefix, start, u, v, m, sigma):
        missing = 6 - len(prefix)
        if missing == 0:
            if A*sigma < B*m:
                yield prefix
            return
        for i in range(start, len(primes) - missing + 1):
            block = primes[i:i+missing]
            if block[-1] > bound:
                break
            # The last prime is at least as large as the sixth prime.
            optimistic = (*block, block[-1])
            if A*u*prod(optimistic) <= B*v*prod(p-1 for p in optimistic):
                break
            p = primes[i]
            yield from search((*prefix, p), i+1, u*p, v*(p-1), m*p, sigma*(p+1))

    i = bisect_left(primes, smallest)
    if i < len(primes) and primes[i] == smallest:
        yield from search((smallest,), i+1, smallest, smallest-1, smallest, smallest+1)


def run(first, last):
    if first < 631 or last < first:
        raise ValueError('Supply an increasing prime interval above 630')
    optimistic = A*Fraction(first, first-1)**5
    if optimistic >= B:
        raise ValueError('This shard requires a deficient upper bound for its first five primes')

    # If x=1/(p-1) and B-R >= B*(2*x), then R*(1+x)^2 <= B.
    # Indeed, (1-2*x)*(1+x)^2 = 1-3*x^2-2*x^3.
    bound = (2*B)//(B-optimistic)+1
    primes = prime_list(bound)
    prime_table = prime_list(1000000)
    stats = Counter()
    for p in primes[bisect_left(primes, first):bisect_right(primes, last)]:
        if A*p**7 <= B*(p-1)**7:
            break
        for prefix in prefixes(primes, p, bound):
            stats['prime_prefixes'] += 1
            for factors in check_prefix(prefix, prime_table, stats):
                bases, exponents = zip(*factors)
                assert equation_value(bases, exponents) == C
                print('POTENTIAL WITNESS', factors, 98595*prod(q**e for q,e in factors), flush=True)
                return
        print('THROUGH SMALLEST PRIME', p, dict(stats), flush=True)
    print('EXHAUSTED SHARD', first, last, dict(stats), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first_smallest', type=int)
    parser.add_argument('last_smallest', type=int)
    args = parser.parse_args()
    run(args.first_smallest, args.last_smallest)
