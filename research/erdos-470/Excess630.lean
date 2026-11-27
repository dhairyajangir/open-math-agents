import FormalConjectures.ErdosProblems.«470»
import Mathlib

/-! An exact Lean bridge from the excess-630 equation to Erdős Problem 470(i). -/

namespace Erdos470Excess630

open ArithmeticFunction.sigma Finset

private def smallDivisors : Finset ℕ := {1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315}

set_option maxRecDepth 4096 in
private theorem bounded_divisors : ∀ d : Fin 631, 0 < (d : ℕ) →
    (d : ℕ) ∣ 98595 → (d : ℕ) ∈ smallDivisors := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem gap : ∀ s ∈ smallDivisors.powerset, (∑ d ∈ s, d) ≠ 630 := by
  decide +kernel

private theorem core_sigma : σ 1 98595 = 195936 := by
  rw [show (98595 : ℕ) = 315 * 313 by decide,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 315 313)]
  have h : σ 1 315 = 624 := by decide +kernel
  have h' : σ 1 313 = 314 := by decide +kernel
  rw [h, h']
  norm_num

/-- With positive excess, weirdness is equivalent to a gap in subset sums of
the proper divisors at most the excess. -/
theorem weird_iff_excess_gap (n e : ℕ) (he : 0 < e) (hsig : σ 1 n = 2 * n + e) :
    n.Weird ↔ ∀ s ⊆ n.properDivisors.filter (· ≤ e), (∑ d ∈ s, d) ≠ e := by
  have htotal : ∑ d ∈ n.properDivisors, d = n + e := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
    omega
  constructor
  · rintro ⟨_, hn⟩ s hs hsum
    have hsub : s ⊆ n.properDivisors := hs.trans (filter_subset ..)
    apply hn
    refine ⟨?_, n.properDivisors \ s, sdiff_subset, ?_⟩
    · by_contra! hn
      have hn0 : n = 0 := by omega
      subst n
      norm_num at hsig
      omega
    · have h := sum_sdiff (f := id) hsub
      dsimp at h
      omega
  · intro hgap
    refine ⟨by show n < ∑ d ∈ n.properDivisors, d; omega, ?_⟩
    rintro ⟨_, s, hs, hsum⟩
    let t := n.properDivisors \ s
    have hsumT : ∑ d ∈ t, d = e := by
      have h := sum_sdiff (f := id) hs
      dsimp [t] at *
      omega
    apply hgap t ?_ hsumT
    intro d hd
    refine mem_filter.mpr ⟨(mem_sdiff.mp hd).1, ?_⟩
    have hle := single_le_sum (f := id) (fun i _ => Nat.zero_le i) hd
    dsimp at hle
    omega

/-- An odd integer with excess two would solve the existence question. -/
theorem weird_of_excess_two (n : ℕ) (odd : Odd n) (hsig : σ 1 n = 2 * n + 2) :
    n.Weird := by
  apply (weird_iff_excess_gap n 2 (by decide) hsig).mpr
  intro s hs hsum
  have small : s ⊆ {1} := by
    intro d hd
    obtain ⟨hdiv, hle⟩ := mem_filter.mp (hs hd)
    have hp := Nat.pos_of_mem_properDivisors hdiv
    have hne : d ≠ 2 := by
      intro eq
      subst d
      have htwo := (Nat.mem_properDivisors.mp hdiv).1
      rw [Nat.dvd_iff_mod_eq_zero] at htwo
      rw [Nat.odd_iff] at odd
      omega
    have : d = 1 := by omega
    simp [this]
  have hle := sum_le_sum_of_subset_of_nonneg (f := id) small (fun i _ _ => Nat.zero_le i)
  simp at hle
  omega

/-- Any multiplier satisfying the equation and the lower bound on its prime factors
produces an odd weird number. The finite divisor-subset gap is kernel checked. -/
theorem weird_of_excess630 (t : ℕ)
    (rough : ∀ p : ℕ, p.Prime → p ∣ t → 630 < p)
    (balance : 32656 * σ 1 t = 32865 * t + 105) : (98595 * t).Weird ∧ Odd (98595 * t) := by
  have ht : 0 < t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    subst t
    norm_num at balance
  have cop : Nat.Coprime 98595 t := by
    apply Nat.coprime_of_dvd
    intro p hp hpc hpt
    have large := rough p hp hpt
    rw [show (98595 : ℕ) = 315 * 313 by decide] at hpc
    rcases hp.dvd_mul.mp hpc with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 315) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 313) h
      omega
  let n := 98595 * t
  have hsig : σ 1 n = 2 * n + 630 := by
    change σ 1 (98595 * t) = _
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop, core_sigma]
    dsimp [n]
    omega
  change n.Weird ∧ Odd n
  refine ⟨(weird_iff_excess_gap n 630 (by decide) hsig).mpr ?_, ?_⟩
  · intro T hT hsumT
    have hsub : T ⊆ smallDivisors := by
      intro d hd
      obtain ⟨hdiv, hd630⟩ := mem_filter.mp (hT hd)
      have hp : 0 < d := Nat.pos_of_mem_properDivisors hdiv
      have dcop : d.Coprime t := by
        apply Nat.coprime_of_dvd
        intro p hp' hpd hpt
        exact (not_lt_of_ge ((Nat.le_of_dvd hp hpd).trans hd630)) (rough p hp' hpt)
      have hdc : d ∣ 98595 := dcop.dvd_of_dvd_mul_right (Nat.mem_properDivisors.mp hdiv).1
      exact bounded_divisors ⟨d, by omega⟩ hp hdc
    exact gap T (mem_powerset.mpr hsub) hsumT
  · have htodd : Odd t := by
      have h2 : ¬2 ∣ t := fun h => (by decide : ¬630 < (2 : ℕ)) (rough 2 Nat.prime_two h)
      rw [Nat.odd_iff]
      rw [Nat.dvd_iff_mod_eq_zero] at h2
      omega
    exact (by decide : Odd (98595 : ℕ)).mul htodd

end Erdos470Excess630

namespace Erdos470Excess630

open ArithmeticFunction.sigma

/-- A balanced multiplier lies in an exact residue class, with a matching
affine formula for its divisor sum. -/
theorem balance_coordinates (t : ℕ) (balance : 32656 * σ 1 t = 32865 * t + 105) :
    ∃ k : ℕ, t + 313 = 32656 * k ∧ σ 1 t + 315 = 32865 * k := by
  have h : 32865 * (t + 313) = 32656 * (σ 1 t + 315) := by omega
  have dvd : 32656 ∣ 32865 * (t + 313) := ⟨σ 1 t + 315, h⟩
  have cop : Nat.Coprime 32656 32865 := by decide
  obtain ⟨k, hk⟩ := cop.dvd_of_dvd_mul_left dvd
  exact ⟨k, hk, by omega⟩

/-- The balance forces the multiplier to be 7 modulo 8. -/
theorem not_square_of_balance (t : ℕ) (balance : 32656 * σ 1 t = 32865 * t + 105) :
    ¬ IsSquare t := by
  obtain ⟨k, hk, _⟩ := balance_coordinates t balance
  have hmod : t % 8 = 7 := by omega
  rintro ⟨r, hr⟩
  rw [hr, Nat.mul_mod] at hmod
  have hlt := Nat.mod_lt r (by decide : 0 < 8)
  generalize h : r % 8 = s at hlt hmod
  interval_cases s <;> norm_num at hmod

/-- Every prime common to the multiplier and its divisor sum would divide
105, which is impossible under the roughness condition. -/
theorem coprime_sigma_of_balance (t : ℕ)
    (rough : ∀ p : ℕ, p.Prime → p ∣ t → 630 < p)
    (balance : 32656 * σ 1 t = 32865 * t + 105) : t.Coprime (σ 1 t) := by
  apply Nat.coprime_of_dvd
  intro p prime dt ds
  have ds' : p ∣ 32656 * σ 1 t := dvd_mul_of_dvd_right ds _
  rw [balance] at ds'
  have dt' : p ∣ 32865 * t := dvd_mul_of_dvd_right dt _
  have d := Nat.dvd_sub ds' dt'
  have simpl : 32865 * t + 105 - 32865 * t = 105 := by omega
  rw [simpl] at d
  have := Nat.le_of_dvd (by decide : 0 < 105) d
  have := rough p prime dt
  omega

private theorem prime_power_index_bound (r p : ℕ) (hp : r + 1 ≤ p) (e : ℕ) :
    r * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 ≤ (r + 1) * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    have h := Nat.mul_le_mul_left p ih
    nlinarith only [hp, h]

private theorem sigma_index_bound (t r : ℕ) (ht : t ≠ 0)
    (rough : ∀ p ∈ t.primeFactors, r + 1 ≤ p) :
    r ^ t.primeFactors.card * σ 1 t ≤ (r + 1) ^ t.primeFactors.card * t := by
  have hprod := Finset.prod_le_prod' (s := t.primeFactors)
    (f := fun p => r * ∑ i ∈ Finset.range (t.factorization p + 1), p ^ i)
    (g := fun p => (r + 1) * p ^ t.factorization p) fun p hp => by
      have hb := prime_power_index_bound r p (rough p hp) (t.factorization p)
      omega
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const, ← Nat.prod_primeFactors_pow_factorization ht] at hprod
  have hsig := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) ht
  simp only [mul_one] at hsig
  rwa [← hsig] at hprod

/-- A kernel-checked bound for the first four prime bases. The sharper bounds
in the search use the individual smallest primes. -/
theorem five_le_card_primeFactors (t : ℕ)
    (rough : ∀ p : ℕ, p.Prime → p ∣ t → 630 < p)
    (balance : 32656 * σ 1 t = 32865 * t + 105) :
    5 ≤ t.primeFactors.card := by
  have ht : t ≠ 0 := by
    intro h
    subst t
    simp at balance
  have hprod := sigma_index_bound t 630 ht (fun p hp =>
    rough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  by_contra! hc
  generalize hcard : t.primeFactors.card = k at hprod hc
  interval_cases k <;> norm_num at hprod <;> omega

/-- The search on seven-base multipliers needs no separate shard starting
at or above 1098. -/
theorem exists_prime_lt_1098_of_seven (t : ℕ)
    (hcard : t.primeFactors.card = 7)
    (balance : 32656 * σ 1 t = 32865 * t + 105) :
    ∃ p ∈ t.primeFactors, p < 1098 := by
  have ht : t ≠ 0 := by
    intro h
    subst t
    simp at balance
  by_contra! h
  have hprod := sigma_index_bound t 1097 ht h
  rw [hcard] at hprod
  norm_num at hprod
  omega

/-- The exact test for the last free prime-power exponent. Here `z` is
the prime power and `g` is its divisor sum. -/
theorem prime_power_tail_iff (S T C p z g : ℤ) (hp : p ≠ 1)
    (geom : (p - 1) * g = p * z - 1) :
    S * g = T * z + C ↔ (T - (T - S) * p) * z = S + C * (p - 1) := by
  have identity :
      (p - 1) * (S * g - (T * z + C)) =
        (T - (T - S) * p) * z - (S + C * (p - 1)) := by
    calc
      _ = S * ((p - 1) * g) - (p - 1) * (T * z + C) := by ring
      _ = _ := by rw [geom]; ring
  have hne : p - 1 ≠ 0 := fun h => hp (sub_eq_zero.mp h)
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at identity
    exact sub_eq_zero.mp identity.symm
  · intro h
    rw [h, sub_self] at identity
    exact sub_eq_zero.mp ((mul_eq_zero.mp identity).resolve_left hne)

/-- A two-prime completion with both new exponents one is equivalent to a
factorization with factors congruent to `-S` modulo `D`. -/
theorem squarefree_tail_iff (S T C D p q : ℤ) (hD : D = T - S) (hn : D ≠ 0) :
    S * (p + 1) * (q + 1) = T * p * q + C ↔
      (D * p - S) * (D * q - S) = T * S - D * C := by
  have identity :
      (D * p - S) * (D * q - S) - (T * S - D * C) =
        D * (T * p * q + C - S * (p + 1) * (q + 1)) := by
    rw [hD]
    ring
  constructor
  · intro h
    rw [← sub_eq_zero, identity, ← h, sub_self, mul_zero]
  · intro h
    rw [h, sub_self] at identity
    exact (sub_eq_zero.mp ((mul_eq_zero.mp identity.symm).resolve_left hn)).symm

end Erdos470Excess630
