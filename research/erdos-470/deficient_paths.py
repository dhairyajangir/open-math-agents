"""Construct candidate odd weird numbers by adjoining primes at a deficiency boundary.

This is a witness search. The explored branching and subset-sum cutoffs are finite.
"""

import argparse
from collections import Counter
from math import isqrt, prod
from random import Random

BASES_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
BASES_LARGE = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def probable_prime(n):
    if n < 2:
        return False
    for p in BASES_LARGE:
        if n % p == 0:
            return n == p
    odd = n - 1
    power = 0
    while odd % 2 == 0:
        odd //= 2
        power += 1
    bases = BASES_64 if n < 2**64 else BASES_LARGE
    for base in bases:
        if base % n == 0:
            continue
        x = pow(base, odd, n)
        if x in (1, n - 1):
            continue
        for _ in range(power - 1):
            x = x*x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def successive_primes(start, step):
    p = start if start % 2 else start + step
    while p >= 3:
        if probable_prime(p):
            yield p
        p += 2 * step


def factor_small(n):
    factors = []
    for p in range(3, isqrt(n) + 1, 2):
        if p*p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            factors.append((p, e))
    if n > 1:
        factors.append((n, 1))
    return tuple(factors)


def sigma(factors):
    return prod((p ** (e + 1) - 1) // (p - 1) for p, e in factors)


def proper_divisors_at_most(n, factors, target):
    ds = [1]
    for p, exponent in factors:
        old = tuple(ds)
        for e in range(1, exponent + 1):
            power = p ** e
            if power > target:
                break
            ds.extend(d * power for d in old if d * power <= target)
    return sorted(d for d in ds if d < n)


def subset_sum(n, factors, target):
    stop = (1 << (target + 1)) - 1
    goal = 1 << target
    reachable = 1
    for d in proper_divisors_at_most(n, factors, target):
        reachable |= (reachable << d) & stop
        if reachable & goal:
            return True
    return False


def run(args):
    rng = Random(args.seed)
    seeds = []
    for n in range(3, args.seed_max + 1, 2):
        fs = factor_small(n)
        s = sigma(fs)
        if 4 * s >= 7 * n and s < 2*n:
            seeds.append((n, s, fs))
    rng.shuffle(seeds)
    stats = Counter()
    for m, s, fs in seeds:
        frontier = [(m, s, fs)]
        for depth in range(args.depth):
            successors = []
            for n, sn, factors in frontier:
                deficiency = 2*n - sn
                threshold = (sn - 1) // deficiency
                if threshold <= factors[-1][0] or threshold.bit_length() > args.max_prime_bits:
                    continue
                stats['deficient_cores'] += 1
                for index, p in enumerate(successive_primes(threshold, -1)):
                    if index >= args.below or p <= factors[-1][0]:
                        break
                    excess = sn - deficiency*p
                    if excess > args.max_excess:
                        stats['skipped_large_excess'] += 1
                        break
                    nn, ss = n*p, sn*(p + 1)
                    new_factors = (*factors, (p, 1))
                    if nn < args.min_number:
                        continue
                    stats['checked_candidates'] += 1
                    stats['largest_candidate_bits'] = max(stats['largest_candidate_bits'], nn.bit_length())
                    if not subset_sum(nn, new_factors, excess):
                        print('POTENTIAL WITNESS', nn, new_factors, 'excess', excess, flush=True)
                        assert ss - 2*nn == excess > 0
                        return
                for index, p in enumerate(successive_primes(sn // deficiency + 1, 1)):
                    if index >= args.above:
                        break
                    successors.append((n*p, sn*(p + 1), (*factors, (p, 1))))
            if not successors:
                break
            # Mix minimum deficiency and nondeterministic tie-breaking in a reproducible beam.
            successors.sort(key=lambda row: (2*row[0] - row[1]) * (1 + rng.random()))
            frontier = successors[:args.beam]
        stats['seeds'] += 1
        if stats['seeds'] % 50 == 0:
            print(dict(stats), flush=True)
    print('NO WITNESS IN SEARCH', dict(stats), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--seed-max', type=int, default=20000)
    p.add_argument('--seed', type=int, default=470)
    p.add_argument('--depth', type=int, default=5)
    p.add_argument('--above', type=int, default=3)
    p.add_argument('--below', type=int, default=4)
    p.add_argument('--beam', type=int, default=10)
    p.add_argument('--max-prime-bits', type=int, default=120)
    p.add_argument('--max-excess', type=int, default=2000000)
    p.add_argument('--min-number', type=int, default=1)
    run(p.parse_args())
