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

private def subsetSumMask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let previous := subsetSumMask ds; previous ||| (previous <<< d)

private theorem subset_sum_of_bit (ds : List ℕ) (distinct : ds.Nodup) (e : ℕ)
    (bit : (subsetSumMask ds).testBit e = true) :
    ∃ s ⊆ ds.toFinset, (∑ a ∈ s, a) = e := by
  induction ds generalizing e with
  | nil =>
    cases e with
    | zero => exact ⟨∅, empty_subset _, by simp⟩
    | succ e =>
      have h : 1 < 2 ^ (e+1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos e
        omega
      rw [show subsetSumMask [] = 1 by rfl, Nat.testBit_eq_false_of_lt h] at bit
      contradiction
  | cons d ds ih =>
    obtain ⟨notMem, nodup⟩ := List.nodup_cons.mp distinct
    simp only [subsetSumMask, Nat.testBit_lor, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at bit
    rw [List.toFinset_cons]
    rcases bit with low | ⟨bound, high⟩
    · obtain ⟨s, sub, sum⟩ := ih nodup e low
      exact ⟨s, sub.trans (subset_insert _ _), sum⟩
    · obtain ⟨s, sub, sum⟩ := ih nodup (e-d) high
      have absent : d ∉ s := fun h => notMem (List.mem_toFinset.mp (sub h))
      refine ⟨insert d s, insert_subset_insert _ sub, ?_⟩
      rw [sum_insert absent, sum]
      omega

private theorem bit_of_subset_sum (ds : List ℕ) (s : Finset ℕ)
    (sub : s ⊆ ds.toFinset) :
    (subsetSumMask ds).testBit (∑ d ∈ s, d) = true := by
  induction ds generalizing s with
  | nil =>
    have empty : s = ∅ := by simpa using sub
    subst s
    decide
  | cons d ds ih =>
    rw [List.toFinset_cons] at sub
    simp only [subsetSumMask, Nat.testBit_lor, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases mem : d ∈ s
    · have sub' : s.erase d ⊆ ds.toFinset := by
        intro a ha
        rcases mem_insert.mp (sub (mem_erase.mp ha).2) with rfl | hs
        · exact ((mem_erase.mp ha).1 rfl).elim
        · exact hs
      have hsum := sum_erase_add s (fun x : ℕ => x) mem
      have bound : d ≤ ∑ a ∈ s, a := by omega
      have shifted : (∑ a ∈ s, a) - d = ∑ a ∈ s.erase d, a := by omega
      exact Or.inr ⟨bound, shifted.symm ▸ ih (s.erase d) sub'⟩
    · apply Or.inl
      apply ih
      intro a ha
      rcases mem_insert.mp (sub ha) with rfl | hs
      · exact (mem ha).elim
      · exact hs

private def supportingDivisors : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 313, 315, 939, 1565, 2191, 2817, 4695]

private def pointMask : List ℕ → ℕ
  | [] => 0
  | e :: es => (1 <<< e) ||| pointMask es

private theorem bit_of_mem_pointMask (es : List ℕ) (e : ℕ) (h : e ∈ es) :
    (pointMask es).testBit e = true := by
  induction es with
  | nil => simp at h
  | cons a es ih =>
    simp only [pointMask, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | he
    · left
      simp [Nat.testBit_shiftLeft]
    · exact Or.inr (ih he)

private theorem bit_of_mask_cover (es : List ℕ) (e : ℕ) (he : e ∈ es)
    (cover : subsetSumMask supportingDivisors &&& pointMask es = pointMask es) :
    (subsetSumMask supportingDivisors).testBit e = true := by
  have bit := bit_of_mem_pointMask es e he
  have same := congrArg (fun n : ℕ => n.testBit e) cover
  simpa [Nat.testBit_land, bit] using same

private def coveredSmallExcess : List ℕ :=
  ((List.range 495).filter fun k => k ≠ 52 ∧ k ≠ 182).map (fun k => 6 + 12*k)

set_option maxRecDepth 8192 in
private theorem cover_small_mask :
    subsetSumMask supportingDivisors &&& pointMask coveredSmallExcess =
      pointMask coveredSmallExcess := by decide +kernel

private theorem supportingDivisors_nodup : supportingDivisors.Nodup := by decide +kernel

private theorem supportingDivisors_spec :
    ∀ d ∈ supportingDivisors.toFinset, d ∣ 98595 ∧ d ≤ 4695 := by decide +kernel

private theorem supportingDivisors_cover : ∀ k : Fin 495,
    (k : ℕ) ≠ 52 → (k : ℕ) ≠ 182 →
    (subsetSumMask supportingDivisors).testBit (6 + 12 * (k : ℕ)) = true := by
  intro k h52 h182
  apply bit_of_mask_cover coveredSmallExcess _ ?_ cover_small_mask
  apply List.mem_map.mpr
  exact ⟨k, by simp [h52, h182, k.isLt], rfl⟩

private theorem proper_supporting_subset (t e : ℕ) (ht : 0 < t)
    (s : Finset ℕ) (sub : s ⊆ supportingDivisors.toFinset) (sum : (∑ d ∈ s, d) ≤ e) :
    s ⊆ (98595 * t).properDivisors.filter (· ≤ e) := by
  have nlarge : 98595 ≤ 98595 * t := by simpa using Nat.mul_le_mul_left 98595 ht
  intro d hd
  obtain ⟨dvd, upper⟩ := supportingDivisors_spec d (sub hd)
  have d_le : d ≤ ∑ a ∈ s, a := single_le_sum (f := id) (fun i _ => Nat.zero_le i) hd
  exact mem_filter.mpr
    ⟨Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd t, (by omega : d < 98595).trans_le nlarge⟩,
      d_le.trans sum⟩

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

/-- In the fixed-core family, every positive excess below 5946 other than
630 and 2190 is represented by proper divisors. -/
theorem small_excess_of_weird_core (t e : ℕ)
    (coprime : Nat.Coprime 98595 t) (odd : Odd (98595 * t))
    (hw : (98595 * t).Weird) (hsig : σ 1 (98595 * t) = 2 * (98595 * t) + e)
    (small : e < 5946) : e = 630 ∨ e = 2190 := by
  by_contra! h
  have hsmod : σ 1 (98595 * t) % 12 = 0 := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime coprime, core_sigma, Nat.mul_mod]
    norm_num
  have htodd : t % 2 = 1 := by
    rw [Nat.odd_iff, Nat.mul_mod] at odd
    simpa using odd
  have ht : t = 2 * (t/2) + 1 := by omega
  have htmod : (2 * (98595 * t)) % 12 = 6 := by
    have hc : 2 * (98595 * t) = 6 + 12 * (32865 * (t/2) + 16432) := by
      calc
        _ = 2 * (98595 * (2 * (t/2) + 1)) := by rw [← ht]
        _ = _ := by ring
    rw [hc]
    simp
  have hmod : e % 12 = 6 := by
    have hm := congrArg (· % 12) hsig
    rw [hsmod, Nat.add_mod, htmod] at hm
    omega
  have he : e = 6 + 12 * (e/12) := by omega
  let k : Fin 495 := ⟨e/12, by omega⟩
  have h52 : (k : ℕ) ≠ 52 := by
    change e/12 ≠ 52
    omega
  have h182 : (k : ℕ) ≠ 182 := by
    change e/12 ≠ 182
    omega
  have bit := supportingDivisors_cover k h52 h182
  change (subsetSumMask supportingDivisors).testBit (6 + 12 * (e/12)) = true at bit
  rw [← he] at bit
  obtain ⟨s, sub, sum⟩ := subset_sum_of_bit supportingDivisors supportingDivisors_nodup e bit
  have htpos : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    subst t
    norm_num at odd
  exact (weird_iff_excess_gap _ e (by omega) hsig).mp hw s
    (proper_supporting_subset t e htpos s sub sum.le) sum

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

private def coveredComplements (e : ℕ) (omitted : List ℕ) : List ℕ :=
  (List.range e).filter fun q => q % 2 = 1 ∧ e-q ∉ omitted

private theorem covered_complement (p e : ℕ) (odd : Odd p) (even : e % 2 = 0)
    (positive : 0 < p) (le : p ≤ e) (omitted : List ℕ) (notOmitted : p ∉ omitted)
    (mask : subsetSumMask supportingDivisors &&& pointMask (coveredComplements e omitted) =
      pointMask (coveredComplements e omitted)) :
    (subsetSumMask supportingDivisors).testBit (e-p) = true := by
  apply bit_of_mask_cover _ _ ?_ mask
  have pmod := Nat.odd_iff.mp odd
  have qmod : (e-p) % 2 = 1 := by omega
  have qp : e-(e-p) = p := by omega
  have qlt : e-p < e := by omega
  simp [coveredComplements, qmod, qp, qlt, notOmitted]

set_option maxRecDepth 8192 in
private theorem cover630_mask :
    subsetSumMask supportingDivisors &&& pointMask (coveredComplements 630 [3,5,319,323]) =
      pointMask (coveredComplements 630 [3,5,319,323]) := by decide +kernel

private theorem low_prime_covered (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (absent : ¬ p ∣ 98595) (small : p ≤ 630) :
    (subsetSumMask supportingDivisors).testBit (630-p) = true := by
  refine covered_complement p 630 (hp.odd_of_ne_two hp2) (by decide) hp.pos small _ ?_ cover630_mask
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact absent (by decide)
  · exact absent (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp

private theorem not_weird_if_prime_fills (t e p : ℕ) (ht : 0 < t) (he : 0 < e)
    (small : p ≤ e) (esize : e < 98595) (hpt : p ∣ t) (absent : ¬ p ∣ 98595)
    (hsig : σ 1 (98595 * t) = 2 * (98595 * t) + e)
    (bit : (subsetSumMask supportingDivisors).testBit (e-p) = true) :
    ¬ (98595 * t).Weird := by
  intro hw
  obtain ⟨s, sub, sum⟩ := subset_sum_of_bit supportingDivisors supportingDivisors_nodup (e-p) bit
  have notMem : p ∉ s := fun h => absent (supportingDivisors_spec p (sub h)).1
  have nlarge : 98595 ≤ 98595 * t := by simpa using Nat.mul_le_mul_left 98595 ht
  have p_lt := (small.trans_lt esize).trans_le nlarge
  have p_mem : p ∈ (98595*t).properDivisors.filter (· ≤ e) := mem_filter.mpr
    ⟨Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hpt _, p_lt⟩, small⟩
  have s_mem := proper_supporting_subset t e ht s sub (sum.le.trans (Nat.sub_le e p))
  refine (weird_iff_excess_gap _ e he hsig).mp hw (insert p s) (insert_subset p_mem s_mem) ?_
  rw [sum_insert notMem, sum]
  omega

/-- Roughness is necessary as well as sufficient in the coprime odd
fixed-core family with excess 630. -/
theorem weird_core_excess630_iff (t : ℕ)
    (coprime : Nat.Coprime 98595 t) (odd : Odd (98595 * t))
    (hsig : σ 1 (98595 * t) = 2 * (98595 * t) + 630) :
    (98595 * t).Weird ↔ ∀ p : ℕ, p.Prime → p ∣ t → 630 < p := by
  constructor
  · intro hw p hp hpt
    by_contra! small
    have htpos : 0 < t := by
      by_contra! h
      have : t = 0 := by omega
      subst t
      norm_num at odd
    have hp2 : p ≠ 2 := by
      intro h
      subst p
      have hn : 2 ∣ 98595 * t := dvd_mul_of_dvd_right hpt _
      rw [Nat.dvd_iff_mod_eq_zero] at hn
      have oddMod := Nat.odd_iff.mp odd
      rw [hn] at oddMod
      contradiction
    have absent : ¬ p ∣ 98595 := by
      intro hd
      have h := Nat.dvd_gcd hd hpt
      have hg : Nat.gcd 98595 t = 1 := coprime
      rw [hg] at h
      exact hp.ne_one (Nat.dvd_one.mp h)
    have bit := low_prime_covered p hp hp2 absent small
    exact not_weird_if_prime_fills t 630 p htpos (by decide) small (by decide) hpt absent hsig bit hw
  · intro rough
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime coprime, core_sigma] at hsig
    exact (weird_of_excess630 t rough (by omega)).1

/-- The exceptional small primes allowed by the excess-2190 criterion. -/
def exceptional2190 (p : ℕ) : Prop := p = 941 ∨ p = 1249 ∨ p = 1879

private def omitted2190 : List ℕ := [313,939,941,1249,1255,1563,1565,1879,1883]

set_option maxRecDepth 8192 in
private theorem cover2190_mask :
    subsetSumMask supportingDivisors &&& pointMask (coveredComplements 2190 omitted2190) =
      pointMask (coveredComplements 2190 omitted2190) := by decide +kernel

private theorem prime_below_2190_covered (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (absent : ¬ p ∣ 98595) (absentEx : ¬ exceptional2190 p) (small : p ≤ 2190) :
    (subsetSumMask supportingDivisors).testBit (2190-p) = true := by
  refine covered_complement p 2190 (hp.odd_of_ne_two hp2) (by decide) hp.pos small _ ?_ cover2190_mask
  intro hm
  simp only [omitted2190, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absent (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact absentEx (by simp [exceptional2190])
  · exact absentEx (by simp [exceptional2190])
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact absentEx (by simp [exceptional2190])
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp

set_option maxRecDepth 8192 in
private theorem core_divisor_below_2190 : ∀ d : Fin 2191,
    (d : ℕ) ∣ 98595 → (d : ℕ) ∈ supportingDivisors.toFinset := by
  decide +kernel

private theorem core_gap2190 :
    (subsetSumMask supportingDivisors).testBit 2190 = false := by decide +kernel

private theorem complement_gap2190 (p : ℕ) (h : exceptional2190 p) :
    (subsetSumMask supportingDivisors).testBit (2190 - p) = false := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem exceptional_supporting_divisor (t d : ℕ) (odd : Odd (98595*t))
    (restriction : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ 2190 → exceptional2190 p)
    (h : d ∈ (98595*t).properDivisors.filter (· ≤ 2190)) :
    d ∈ supportingDivisors.toFinset ∨ (d ∣ t ∧ exceptional2190 d) := by
  obtain ⟨proper, le⟩ := mem_filter.mp h
  have div := (Nat.mem_properDivisors.mp proper).1
  have hdpos := Nat.pos_of_mem_properDivisors proper
  by_cases core : d ∣ 98595
  · exact Or.inl (core_divisor_below_2190 ⟨d, by omega⟩ core)
  · have prime : ∃ p, p.Prime ∧ p ∣ d ∧ p ∣ t := by
      by_contra! h
      have cop : d.Coprime t := Nat.coprime_of_dvd fun p hp hpd hpt => h p hp hpd hpt
      exact core (cop.dvd_of_dvd_mul_right div)
    obtain ⟨p, hp, hpd, hpt⟩ := prime
    have hex := restriction p hp hpt ((Nat.le_of_dvd hdpos hpd).trans le)
    have pge : 941 ≤ p := by rcases hex with rfl | rfl | rfl <;> decide
    obtain ⟨k, eq⟩ := hpd
    have nk : 941 * k ≤ d := by rw [eq]; exact Nat.mul_le_mul_right k pge
    have kne : k ≠ 2 := by
      intro two
      have even : 2 ∣ 98595*t := dvd_trans (show 2 ∣ d by
        rw [eq, two]
        exact dvd_mul_left 2 p) div
      rw [Nat.dvd_iff_mod_eq_zero] at even
      have oddMod := Nat.odd_iff.mp odd
      rw [even] at oddMod
      contradiction
    have kpos : 0 < k := by
      by_contra! h
      have zero : k = 0 := by omega
      simp [zero] at eq
      omega
    have one : k = 1 := by omega
    right
    rw [eq, one, Nat.mul_one]
    exact ⟨hpt, hex⟩

set_option maxHeartbeats 750000 in
/-- At excess 2190 the only permitted small primes are 941, 1249 and 1879;
941 and 1249 cannot both occur. -/
theorem weird_core_excess2190_iff (t : ℕ)
    (coprime : Nat.Coprime 98595 t) (odd : Odd (98595*t))
    (hsig : σ 1 (98595*t) = 2 * (98595*t) + 2190) :
    (98595*t).Weird ↔
      (∀ p : ℕ, p.Prime → p ∣ t → p ≤ 2190 → exceptional2190 p) ∧
      ¬ (941 ∣ t ∧ 1249 ∣ t) := by
  have ht : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    subst t
    norm_num at odd
  constructor
  · intro hw
    constructor
    · intro p hp hpt small
      by_contra absentEx
      have hp2 : p ≠ 2 := by
        intro eq
        subst p
        have hn : 2 ∣ 98595*t := dvd_mul_of_dvd_right hpt _
        rw [Nat.dvd_iff_mod_eq_zero] at hn
        have oddMod := Nat.odd_iff.mp odd
        rw [hn] at oddMod
        contradiction
      have absent : ¬ p ∣ 98595 := by
        intro hd
        have hh := Nat.dvd_gcd hd hpt
        have hg : Nat.gcd 98595 t = 1 := coprime
        rw [hg] at hh
        exact hp.ne_one (Nat.dvd_one.mp hh)
      have bit := prime_below_2190_covered p hp hp2 absent absentEx small
      exact not_weird_if_prime_fills t 2190 p ht (by decide) small (by decide) hpt absent hsig bit hw
    · rintro ⟨h941,h1249⟩
      have nlarge : 98595 ≤ 98595*t := by simpa using Nat.mul_le_mul_left 98595 ht
      refine (weird_iff_excess_gap _ 2190 (by decide) hsig).mp hw {941,1249} ?_ (by decide)
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
          ⟨dvd_mul_of_dvd_right h941 _, (by decide : 941 < 98595).trans_le nlarge⟩, by decide⟩
      · exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
          ⟨dvd_mul_of_dvd_right h1249 _, (by decide : 1249 < 98595).trans_le nlarge⟩, by decide⟩
  · rintro ⟨restriction, noPair⟩
    apply (weird_iff_excess_gap _ 2190 (by decide) hsig).mpr
    intro s sub sum
    by_cases core : s ⊆ supportingDivisors.toFinset
    · have bit := bit_of_subset_sum supportingDivisors s core
      rw [sum, core_gap2190] at bit
      contradiction
    · have noncore : ∃ p ∈ s, p ∉ supportingDivisors.toFinset := by
        by_contra! h
        exact core (fun p hp => h p hp)
      obtain ⟨p, hp, notCore⟩ := noncore
      have hpclass := (exceptional_supporting_divisor t p odd restriction (sub hp)).resolve_left notCore
      have rest : s.erase p ⊆ supportingDivisors.toFinset := by
        intro q hq
        have qmem := (mem_erase.mp hq).2
        rcases exceptional_supporting_divisor t q odd restriction (sub qmem) with core | qclass
        · exact core
        · exfalso
          have ne := (mem_erase.mp hq).1
          have pair : {p,q} ⊆ s := by
            intro a ha
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption
          have bound := sum_le_sum_of_subset_of_nonneg (f := id) pair (fun i _ _ => Nat.zero_le i)
          have not_mem : p ∉ ({q} : Finset ℕ) := by simpa using ne.symm
          rw [sum_insert not_mem, sum_singleton] at bound
          simp only [id] at bound
          rw [sum] at bound
          obtain ⟨p_dvd, p_ex⟩ := hpclass
          obtain ⟨q_dvd, q_ex⟩ := qclass
          rcases p_ex with rfl | rfl | rfl <;> rcases q_ex with rfl | rfl | rfl <;>
            norm_num at ne <;> norm_num at bound
          · exact noPair ⟨p_dvd,q_dvd⟩
          · exact noPair ⟨q_dvd,p_dvd⟩
      have bit := bit_of_subset_sum supportingDivisors (s.erase p) rest
      have hsum := sum_erase_add s (fun x : ℕ => x) hp
      have shifted : (∑ a ∈ s.erase p, a) = 2190-p := by omega
      rw [shifted, complement_gap2190 p hpclass.2] at bit
      contradiction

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

/-- With two fixed terminal primes, their unknown powers lie on a factored
hyperbola. Here the divisor sums of the two powers are `gx` and `gy`. -/
theorem two_prime_power_tail_iff (S T C p q x y gx gy D : ℤ)
    (hp : p ≠ 1) (hq : q ≠ 1) (hD : D = S * p * q - T * (p - 1) * (q - 1))
    (hDne : D ≠ 0) (hx : (p - 1) * gx = p * x - 1)
    (hy : (q - 1) * gy = q * y - 1) :
    S * gx * gy = T * x * y + C ↔
      (D * x - S * q) * (D * y - S * p) = (p - 1) * (q - 1) * (S * T + D * C) := by
  have identity :
      D * ((p - 1) * (q - 1)) * (S * gx * gy - (T * x * y + C)) =
        (D * x - S * q) * (D * y - S * p) - (p - 1) * (q - 1) * (S * T + D * C) := by
    calc
      _ = D * (S * ((p - 1) * gx) * ((q - 1) * gy) -
          (p - 1) * (q - 1) * (T * x * y + C)) := by ring
      _ = _ := by rw [hx, hy, hD]; ring
  have hne : D * ((p - 1) * (q - 1)) ≠ 0 :=
    mul_ne_zero hDne (mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hq))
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
