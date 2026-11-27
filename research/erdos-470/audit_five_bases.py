"""Independently replay the exact exclusion of all five-base excess-630 multipliers."""

from bisect import bisect_left, bisect_right
from math import isqrt, prod

A, B, C = 32656, 32865, 105


def is_prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and all(n % d for d in range(3, isqrt(n) + 1, 2)))


def audit():
    # The largest four-base upper index comes from the four smallest bases.
    four = (631, 641, 643, 647)
    u, v = prod(four), prod(p - 1 for p in four)
    max_prime = (B*v - 1) // (B*v - A*u)
    primes = tuple(p for p in range(631, max_prime + 1, 2) if is_prime(p))
    assert primes[:4] == four
    stats = {'supports': 0, 'possible_minima': 0, 'boxes': 0, 'max_floor': 1}

    def check(bases, minima, unbounded):
        stats['boxes'] += 1
        powers = [p ** e for p, e in zip(bases, minima)]
        sums = [(p*x - 1)//(p - 1) for p, x in zip(bases, powers)]
        lo = A*prod(sums) - B*prod(powers)
        if lo >= C:
            if lo == C:
                raise ArithmeticError(f'Multiplier found: {bases}, {minima}')
            return
        if not unbounded:
            return
        num = A*prod(p if i in unbounded else sums[i] for i, p in enumerate(bases))
        den = prod(p-1 if i in unbounded else powers[i] for i, p in enumerate(bases))
        if num <= B*den:
            return
        # Pin a smallest free exponent at its floor, or raise its floor.
        # An infinite branch would raise all remaining floors without bound.
        i = min(unbounded, key=minima.__getitem__)
        check(bases, minima, unbounded - {i})
        raised = list(minima)
        raised[i] += 1
        stats['max_floor'] = max(stats['max_floor'], raised[i])
        check(bases, raised, unbounded)

    def search(prefix, index, up_num, up_den):
        missing = 5 - len(prefix)
        if missing == 1:
            # Upper test uses limiting prime-power ratios. The squarefree
            # lower test is affine in the last prime and gives the other end.
            diff = B*up_den - A*up_num
            hi = bisect_right(primes, (B*up_den-1)//diff, lo=index)
            stats['supports'] += hi - index
            low_num = A*prod(p+1 for p in prefix)
            low_diff = B*prod(prefix) - low_num
            low = (low_num - C + low_diff - 1)//low_diff
            lo = bisect_left(primes, low, lo=index, hi=hi)
            for p in primes[lo:hi]:
                stats['possible_minima'] += 1
                check((*prefix, p), [1]*5, set(range(5)))
            return
        for i in range(index, len(primes) - missing + 1):
            tail = primes[i:i+missing]
            if A*up_num*prod(tail) <= B*up_den*prod(p-1 for p in tail):
                break
            p = primes[i]
            search((*prefix, p), i+1, up_num*p, up_den*(p-1))

    search((), 0, 1, 1)
    print(stats)


if __name__ == '__main__':
    audit()
