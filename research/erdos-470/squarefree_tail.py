"""Resolve wide seven-base squarefree prefixes by certified factorization."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import PIPE, TimeoutExpired, run

from deficient_paths import probable_prime
from excess630 import A, B, C, equation_value


class Factorizer:
    def __init__(self, timeout, ecm=None):
        self.timeout = timeout
        self.ecm = ecm

    @lru_cache(maxsize=32768)
    def factor(self, n):
        # This command supplies candidates only. The product and primality of
        # every returned factor are checked before ruling out a prefix.
        try:
            result = run(['factor', str(n)], stdout=PIPE, stderr=PIPE,
                         timeout=self.timeout, text=True, check=False)
        except TimeoutExpired:
            return self.split(n) if self.ecm is not None else None
        if result.returncode:
            return None
        label, colon, factors = result.stdout.partition(':')
        if not colon or label != str(n):
            return None
        parts = tuple(map(int, factors.split()))
        return parts if all(2 <= p <= n for p in parts) and prod(parts) == n else None

    def split(self, n):
        try:
            result = run([str(self.ecm),str(n),'13000','1000000','64'], stdout=PIPE,
                         stderr=PIPE, timeout=120, text=True, check=False)
        except TimeoutExpired:
            return None
        if result.returncode or not result.stdout.strip().isdigit():
            return None
        d = int(result.stdout)
        if not 1 < d < n or n % d:
            return None
        left, right = self.factor(d), self.factor(n//d)
        return (*left,*right) if left is not None and right is not None else None

    @lru_cache(maxsize=32768)
    def prime(self, n):
        if n < 10000:
            return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))
        if not probable_prime(n):
            return False
        factors = self.factor(n-1)
        if factors is None or not all(self.prime(q) for q in set(factors)):
            return False
        # Lucas's primality criterion, in its form allowing a different
        # Fermat witness for each prime divisor of n-1.
        for q in set(factors):
            for a in range(2,128):
                if pow(a,n-1,n) == 1 and gcd(pow(a,(n-1)//q,n)-1,n) == 1:
                    break
            else:
                return False
        return True

    def check(self, row):
        kind, *fields = row.split()
        prefix = tuple(map(int, fields))
        if kind != 'P' or len(prefix) != 5:
            raise ValueError(f'Malformed prefix: {row!r}')
        s = A*prod(p+1 for p in prefix)
        d = B*prod(prefix)-s
        target = s*s+d*(s-C)
        factors = self.factor(target)
        if factors is None:
            return 'factoring unfinished', prefix
        if not all(self.prime(q) for q in set(factors)):
            return 'primality proof unfinished', prefix
        bound = isqrt(target-1)
        divisors = [1]
        for p, e in Counter(factors).items():
            previous = tuple(divisors)
            for j in range(1,e+1):
                power = p**j
                divisors.extend(v*power for v in previous if v*power <= bound)
        for u in divisors:
            p, r = divmod(u+s,d)
            if r or p <= prefix[-1] or not probable_prime(p):
                continue
            q, r = divmod(target//u+s,d)
            if r or q <= p or not probable_prime(q):
                continue
            bases = (*prefix,p,q)
            assert equation_value(bases,(1,)*7) == C
            if not self.prime(p) or not self.prime(q):
                return 'possible completion needing a primality proof', bases
            return 'witness', bases
        return 'exhausted', prefix


def replay(source, remaining, timeout, workers, ecm):
    factorizer = Factorizer(timeout, ecm)
    stats = Counter()
    with ThreadPoolExecutor(max_workers=workers) as pool, source.open() as records, remaining.open('w') as unresolved:
        for count, (outcome, primes) in enumerate(pool.map(factorizer.check, records), 1):
            stats[outcome] += 1
            if outcome == 'witness':
                print('WITNESS', primes, 98595*prod(primes), flush=True)
                return
            if outcome == 'possible completion needing a primality proof':
                print('POTENTIAL WITNESS', primes, flush=True)
            if outcome != 'exhausted':
                print('P', *primes[:5], file=unresolved)
            if count % 100 == 0:
                print(dict(stats), flush=True)
    print('FINISHED', dict(stats), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('remaining',type=Path)
    parser.add_argument('--timeout',type=float,default=1.0)
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--ecm',type=Path)
    args = parser.parse_args()
    replay(args.input,args.remaining,args.timeout,args.workers,args.ecm)
