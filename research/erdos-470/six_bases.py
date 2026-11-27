"""Exhaust six-base multipliers on the excess-630 route by smallest-prime shard."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from math import prod
from pathlib import Path

from deficient_paths import probable_prime
from excess630 import A, B, C, prime_list, prime_power_terms, search_exponents


def first_five(primes, smallest):
    """Overenumerate the first five prime bases of any possible solution."""

    def search(prefix, start, m, sigma, upper_num, upper_den):
        missing = 4 - len(prefix)
        if missing == 0:
            # The prefix including the fifth prime must remain strictly deficient.
            deficit = B*m-A*sigma
            if deficit <= 0:
                raise ArithmeticError('A four-base prefix exceeds the threshold')
            start = max(start, bisect_right(primes, (A*sigma)//deficit))
            for p in primes[start:]:
                # Both tails have limiting indices at most p/(p-1).
                if A*upper_num*p*p <= B*upper_den*(p-1)**2:
                    break
                yield (*prefix, p)
            return
        for i in range(start, len(primes) - missing):
            p = primes[i]
            tail = primes[i:i+missing]
            next_prime = primes[i+missing]
            if A*upper_num*prod(tail)*next_prime**2 <= B*upper_den*prod(q-1 for q in tail)*(next_prime-1)**2:
                break
            yield from search((*prefix,p), i+1, m*p, sigma*(p+1), upper_num*p, upper_den*(p-1))

    index = bisect_left(primes, smallest)
    if index < len(primes) and primes[index] == smallest:
        yield from search((smallest,), index+1, smallest, smallest+1, smallest, smallest-1)


def check_prefix(prefix, prime_table, stats, balance=(A, B, C), minimum_prime=631):
    """Partition exponent boxes until the last prime has a short finite window."""
    length = len(prefix)
    a, b, c = balance

    def search(minima, fixed):
        stats['prefix_boxes'] += 1
        values = [prime_power_terms(p, e) for p, e in zip(prefix, minima)]
        m = prod(n for n, _ in values)
        sigma = prod(s for _, s in values)
        deficit = b*m-a*sigma
        if deficit <= 0:
            return
        ordered_lower = prefix[-1]+1 if prefix else minimum_prime
        lower = max(ordered_lower, (a*sigma-c+deficit-1)//deficit)
        top_num = a*prod(s if i in fixed else p for i, (p, (_, s)) in enumerate(zip(prefix, values)))
        top_den = prod(n if i in fixed else p-1 for i, (p, (n, _)) in enumerate(zip(prefix, values)))
        limit_deficit = b*top_den-top_num
        if limit_deficit == 0:
            raise ArithmeticError('The limiting prefix index unexpectedly equals the threshold')
        if limit_deficit > 0:
            upper = (b*top_den-1)//limit_deficit
            if upper < lower:
                return
            if upper-lower <= 320:
                if upper <= prime_table[-1]:
                    candidates = prime_table[bisect_left(prime_table,lower):bisect_right(prime_table,upper)]
                else:
                    # A composite that survives the test can only add work;
                    # primality above 64 bits must be certified for a positive hit.
                    candidates = (q for q in range(lower | 1, upper+1, 2) if probable_prime(q))
                for q in candidates:
                    stats['last_primes_checked'] += 1
                    bases = (*prefix,q)
                    for es in search_exponents(bases, stats, minima=[*minima,1], fixed=fixed,
                                               balance=balance):
                        terms = [prime_power_terms(p, e) for p, e in zip(bases, es)]
                        assert a*prod(s for _, s in terms)-b*prod(n for n, _ in terms) == c
                        yield tuple(zip(bases,es))
                return

        i = min((i for i in range(length) if i not in fixed),key=minima.__getitem__)
        yield from search(minima, {**fixed,i:minima[i]})
        raised = list(minima)
        raised[i] += 1
        yield from search(raised,fixed)

    yield from search([1]*length,{})


def run(first, last):
    # Four smallest upper factors times (p/(p-1))^2 bound the fifth prime.
    four=(631,641,643,647)
    un,ud=prod(four),prod(p-1 for p in four)
    limit=1024
    while A*un*limit*limit > B*ud*(limit-1)**2:
        limit*=2
    primes=prime_list(limit)
    prime_table=prime_list(100000)
    stats=Counter()
    for p in primes[bisect_left(primes,first):bisect_right(primes,last)]:
        for prefix in first_five(primes,p):
            stats['prime_prefixes']+=1
            for factors in check_prefix(prefix,prime_table,stats):
                print('POTENTIAL WITNESS',factors,98595*prod(q**e for q,e in factors),flush=True)
                return
        print('THROUGH SMALLEST PRIME',p,dict(stats),flush=True)
    print('EXHAUSTED SHARD',first,last,dict(stats),flush=True)


def replay(path):
    """Resolve the cells left undecided by the outward-rounded filter."""
    stats = Counter()
    prime_table = prime_list(1000000)
    with path.open() as cells:
        for line in cells:
            kind, *fields = line.split()
            values = tuple(map(int, fields))
            if kind == 'P' and len(values) == 5:
                stats['deferred_prefixes'] += 1
                candidates = check_prefix(values, prime_table, stats)
            elif kind == 'S' and len(values) in (6, 13):
                stats['deferred_supports'] += 1
                bases = values[:6]
                minima = values[6:12] or (1,) * 6
                free = values[12] if len(values) == 13 else 31
                fixed = {i: minima[i] for i in range(5) if not free & (1 << i)}
                candidates = (tuple(zip(bases, es)) for es in
                              search_exponents(bases, stats, minima=minima, fixed=fixed))
            elif kind == 'Q' and len(values) == 13:
                stats['deferred_windows'] += 1
                prefix, minima = values[:5], (*values[5:10], 1)
                free, low, high = values[10:13]
                fixed = {i: minima[i] for i in range(5) if not free & (1 << i)}
                candidates = (tuple(zip((*prefix, q), es))
                              for q in range(low | 1, high+1, 2) if probable_prime(q)
                              for es in search_exponents((*prefix, q), stats, minima=minima, fixed=fixed))
            else:
                raise ValueError(f'Malformed deferred cell: {line!r}')
            for factors in candidates:
                print('POTENTIAL WITNESS', factors, 98595*prod(q**e for q,e in factors), flush=True)
                return
            if (stats['deferred_prefixes'] + stats['deferred_supports'] + stats['deferred_windows']) % 10000 == 0:
                print(dict(stats), flush=True)
    print('EXHAUSTED DEFERRED CELLS',dict(stats),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first_smallest',type=int,nargs='?')
    parser.add_argument('last_smallest',type=int,nargs='?')
    parser.add_argument('--replay',type=Path)
    args=parser.parse_args()
    if args.replay is not None:
        replay(args.replay)
    elif args.first_smallest is not None and args.last_smallest is not None:
        run(args.first_smallest, args.last_smallest)
    else:
        parser.error('supply the smallest-prime interval or --replay')
