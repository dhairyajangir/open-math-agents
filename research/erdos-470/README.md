# Prime-base exclusions for the excess-630 route

For $t$ with all prime factors above 630, the equation
$$
32656\,\sigma(t)-32865\,t=105
$$
has no solution with at most six distinct prime factors. A squarefree solution needs at least eight prime factors. A seven-base solution must have smallest prime below 797. These exclusions leave the existence of an odd weird number open. [ProofAtlas route](https://www.proofatlas.ai/collaboration/odd-weird-numbers/)

The accompanying [Lean file](Excess630.lean) checks that a solution makes $98595t$ odd and weird, with a kernel-checked divisor subset-sum gap at 630. The exact search establishes the prime-base exclusions outside Lean.

## Bounds and exponent boxes

Write $A=32656$, $B=32865$, and $C=105$. The four largest limiting prime-power factors have product
$$
L=\frac{631\cdot641\cdot643\cdot647}{630\cdot640\cdot642\cdot646}<\frac BA .
$$
This excludes up to four bases. A five-base multiplier with largest prime $p$ needs $Lp/(p-1)>B/A$, so $p\le7745$. For six bases the fifth prime needs $L[p/(p-1)]^2>B/A$, so $p\le15489$. The smallest base is below 1000 because $(1000/999)^6<B/A$.

Every proper prefix $m$ of a solution is deficient, meaning $A\sigma(m)<Bm$. Otherwise, for the coprime remaining factor $r>1$,
$$
 A\sigma(mr)-Bmr\ge A\sigma(m)(\sigma(r)-r)\ge A\sigma(m)>C.
$$
We enumerate the first five bases in increasing order. At intermediate stages the next available primes maximize the limiting index. If even that product is at or below $B/A$, later completions of the same prefix also fail. Discard choices whose squarefree prefix already fails deficiency.

For a prefix exponent box, let $m_0$ be its coordinatewise minimum and put $S_0=A\sigma(m_0)$, $D_0=Bm_0-S_0>0$. The final prime satisfies
$$
q\ge\left\lceil\frac{S_0-C}{D_0}\right\rceil.
$$
For any particular deficient prefix $m$, the terminal prime power contributes at least $1+1/q$ to the normalized divisor sum. This gives $q\ge(A\sigma(m)-C)/(Bm-A\sigma(m))$. The right-hand side grows with every prefix exponent in the deficient region, yielding the bound at $m_0$.

Let $U/V$ bound the prefix index above. Set free factors to their limits $p/(p-1)$ and keep fixed factors exact. If $BV>AU$, then $q\le\lfloor(BV-1)/(BV-AU)\rfloor$ because $AUq>BV(q-1)$ is necessary. With a wide or unbounded prime window, split the least free exponent into its minimum and all higher values. Along an infinite branch the free set eventually stabilizes and its minima tend to infinity. Its limiting index cannot equal $B/A$. The largest free prime divides the numerator and divides neither the denominator nor $B$. With no free prime, $A\sigma(m)$ is even and $Bm$ is odd. A limit above $B/A$ eventually violates deficiency. A limit below $B/A$ forces the unrounded prime window endpoints to approach values one unit apart.

On a fixed support, $A\sigma(t)/t-B-C/t$ increases strictly in every exponent. The minimum and limiting upper bound give the pruning tests. The fast pass computes conservative bounds with denominator $2^{48}$. It truncates lower geometric terms and rounds upper terms and products outward. On six or seven bases $C2^{48}/t<1$. Every undecided box goes to exact arithmetic. The fast pass's exponent cutoff only triggers a handoff.

When one exponent remains free, write $m$ for the fixed part, $S=A\sigma(m)$, and $p$ for the free base. Then
$$
(Sp-Bm(p-1))p^e=S+C(p-1).
$$
Exact division and repeated removal of $p$ give the only candidate exponent. With two or more free exponents the exact verifier uses the minimum and limiting upper bound and splits the least free exponent. An infinite branch would eventually hit a positive minimum because its limiting upper bound is strictly positive.

## Seven bases

For fixed squarefree first five primes with product $m$, write $S=A\sigma(m)$, $D=Bm-S>0$. The last two primes $p<q$, each appearing once, satisfy
$$
q=\frac{S(p+1)-C}{Dp-S},\qquad
(Dp-S)(Dq-S)=S^2+D(S-C).
$$
The Lean file checks the second identity as an equivalence. Deficiency through $p$ forces $p>S/D$. If $p\ge 2S/D+1$, then $Dp^2-S(2p+1)+C>0$, which gives $q<p$. The fifth base is at most 23234 by $AL[p/(p-1)]^3>B$.

For least base 631 through 906 the two direct squarefree passes checked 23,874,418,890 and 8,787,439,563 penultimate-prime choices, respectively. In the 2,853 wider cases we factored $S^2+D(S-C)$, checked each factor product, proved primality of each factor recursively with Lucas's criterion, and enumerated all divisors $u=Dp-S$ with $u^2<S^2+D(S-C)$. The final six cases used the Montgomery-curve helper to find factors for the same exact checks. [FLINT's ECM documentation](https://flintlib.org/doc/algorithms/number-theory/ecm.html)

For arbitrary exponents and smallest prime at least 797, the first-five index is bounded by $(797/796)^5<B/A$. Each of the two remaining factors is at most $p_6/(p_6-1)$, so the sixth prime has a uniform finite bound. The filter and exact replay exhaust the support and exponent boxes. No seven-base support has smallest base at least 1098 because $(1098/1097)^7\le B/A$. [The Python verifier](seven_bases.py) independently replayed the interval from 1009 through 1098.

The exact replay also uses the necessary residue $t\equiv32343\pmod{32656}$. For any prime-power box, the fixed powers determine a residue modulo each of 16, 13 and 157. The products of the powers of the remaining bases lie in the subgroup generated by their residues. If the required remaining residue is outside any one of those subgroups, the box can be discarded.

The same bounds give a finite procedure for any fixed number of bases. At a proper prefix with limiting index greater than $B/A$, split its least free exponent. Splitting cannot continue indefinitely because on an infinite branch the minima would eventually violate deficiency. Once the limiting prefix index $U/V$ falls below $B/A$, if $r$ primes remain then the next prime satisfies $AU[q/(q-1)]^r>BV$. This gives finitely many choices for the next prime. Keep the prefix's exponent constraints on each extension and repeat. At full length, use the fixed-support verifier.

## Reproducing the exclusions

Run from this directory with Python 3, GMP, and the GNU factor command installed. Add the GMP include and library directories to the compiler command if needed.

~~~sh
python3 excess630.py
python3 audit_five_bases.py

c++ -std=c++17 -O3 six_bases_filter.cpp -lgmpxx -lgmp -o /tmp/excess630-six
/tmp/excess630-six 631 1000 /tmp/excess630-six-stage1.txt
/tmp/excess630-six --replay /tmp/excess630-six-stage1.txt /tmp/excess630-six-stage2.txt
/tmp/excess630-six --exact /tmp/excess630-six-stage2.txt
python3 six_bases.py --replay /tmp/excess630-six-stage2.txt

/tmp/excess630-six --seven-squarefree 631 906 /tmp/excess630-seven-wide.txt
/tmp/excess630-six --squarefree-replay /tmp/excess630-seven-wide.txt /tmp/excess630-seven-factor.txt
c++ -std=c++17 -O3 ecm_tail.cpp -lgmpxx -lgmp -o /tmp/excess630-ecm
python3 squarefree_tail.py /tmp/excess630-seven-factor.txt /tmp/excess630-seven-left.txt --timeout 7 --ecm /tmp/excess630-ecm

for interval in 797:808 809:852 853:906 907:1008 1009:1098; do
    /tmp/excess630-six --seven "${interval%:*}" "${interval#*:}" /tmp/excess630-seven-stage1.txt
    /tmp/excess630-six --seven-replay /tmp/excess630-seven-stage1.txt /tmp/excess630-seven-stage2.txt
    /tmp/excess630-six --seven-exact /tmp/excess630-seven-stage2.txt
done
~~~

The five-base programs each exhausted 3,176,740 prime supports. The six-base filter scanned 46,625,616 prefixes and 567,620,127 candidate supports. Its exact replay exhausted 2,697,185 deferred records in 42,078,053 boxes. The independent Python verifier checked all 2,697,185 records in 84,153,105 boxes. For the five seven-base shards, the exact verifier exhausted 21,366,610, 53,983,060, 4,299,055, 19,694, and 57 deferred records, respectively. The 797–808 and 809–852 replays checked 272,121,864 and 721,919,558 exponent boxes with the residue test.

## Other small excesses for the same core

For odd $98595t$ with $\gcd(98595,t)=1$, the excess $\sigma(98595t)-2\cdot98595t$ is 6 modulo 12. The Lean subset-sum certificate shows that weirdness with excess below 5946 requires excess 630 or 2190. At 630, every prime dividing $t$ must exceed 630. At 2190, the only smaller primes allowed in $t$ are 941, 1249 and 1879. The pair 941 and 1249 represents 2190 directly. With that pair excluded, the certificate also checks the converse at 2190.

The equation for excess 2190 is $32656\sigma(t)-32865t=365$. For the case where 941 is the only exceptional prime, the product of the limiting indices at the smallest eleven rough primes and at 941 is below $32865/32656$. With twelve rough primes, the largest is at most 2496 by the same product bound. A Python exponent partition exhausted all 16,161 supports and 47,676,203 boxes. The GMP verifier independently exhausted the same supports in 12,949,883 boxes.

Applying that product bound to each allowed set of exceptional primes gives minimum total support sizes 15, 13, 14, 15, 13, and 14 for the sets $\varnothing$, $\{941\}$, $\{1249\}$, $\{1879\}$, $\{941,1879\}$, and $\{1249,1879\}$, respectively. With the 941-only case excluded at size 13, every thirteen-prime multiplier would include both 941 and 1879.

~~~sh
python3 excess2190_search.py 12 941
python3 excess2190_search.py 12 941 --supports-only > /tmp/excess2190-supports.txt
c++ -std=c++17 -O3 -DEXCESS_MAX_BASES=13 six_bases_filter.cpp -lgmpxx -lgmp -o /tmp/excess2190
/tmp/excess2190 --exact-count 13 365 /tmp/excess2190-supports.txt
~~~
