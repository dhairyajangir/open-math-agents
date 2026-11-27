"""Exhaust bounded support families on the excess-2190 route."""

import argparse
from collections import Counter
from math import prod

from excess630 import A, B, prime_list, prime_power_terms, search_exponents

OFFSET = 365


def support_bound(fixed, count, primes):
    first = (*fixed,*primes[:count-1])
    numerator = A*prod(first)
    denominator = B*prod(p-1 for p in first)
    if numerator >= denominator:
        raise ValueError('This family needs a bound on earlier exponent boxes')
    return (denominator-1)//(denominator-numerator)


def supports(fixed, count, primes):
    def visit(prefix, depth, start, numerator, denominator):
        if depth == count:
            yield prefix
            return
        missing = count-depth
        for i in range(start,len(primes)-missing+1):
            best_remaining = primes[i:i+missing]
            if numerator*prod(best_remaining) <= denominator*prod(p-1 for p in best_remaining):
                break
            p = primes[i]
            yield from visit((*prefix,p),depth+1,i+1,numerator*p,denominator*(p-1))
    yield from visit(fixed,0,0,A*prod(fixed),B*prod(p-1 for p in fixed))


def run(fixed, count, supports_only):
    if count <= 0 or tuple(sorted(set(fixed))) != fixed or any(p not in (941,1249,1879) for p in fixed):
        raise ValueError('Supply a positive rough prime count and distinct ordered exceptional primes')
    if 941 in fixed and 1249 in fixed:
        raise ValueError('The pair 941 and 1249 represents the excess directly')
    seed = prime_list(1000000,2191)
    bound = support_bound(fixed,count,seed)
    if bound > seed[-1]:
        raise ValueError('Increase the prime sieve before running this family')
    primes = tuple(p for p in seed if p <= bound)
    if supports_only:
        for support in supports(fixed,count,primes):
            print('S',*support)
        return
    print('Largest possible rough prime',bound,flush=True)
    stats = Counter()
    for support in supports(fixed,count,primes):
        stats['supports'] += 1
        for exponents in search_exponents(support,stats,balance=(A,B,OFFSET)):
            terms = [prime_power_terms(p,e) for p,e in zip(support,exponents)]
            n, s = prod(n for n,_ in terms),prod(s for _,s in terms)
            assert A*s-B*n == OFFSET
            print('POTENTIAL WITNESS',tuple(zip(support,exponents)),98595*n,flush=True)
            return
        if stats['supports'] % 100000 == 0:
            print(dict(stats),flush=True)
    print('EXHAUSTED',fixed,count,dict(stats),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rough_prime_count',type=int)
    parser.add_argument('exceptional',type=int,nargs='*')
    parser.add_argument('--supports-only',action='store_true')
    args = parser.parse_args()
    run(tuple(args.exceptional),args.rough_prime_count,args.supports_only)
