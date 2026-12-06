/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.AGP.SeedModulus

/-! # Auxiliary primes for the Larsen construction

The first input needed from the auxiliary primes is a bound on the Carmichael
exponent of their product when their predecessors have small prime factors.
-/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A maximal prime power in the LCM occurs in a predecessor from the input set. -/
private theorem pred_lcm_prime_power (P : Finset ℕ) {y z : ℝ}
    (hp : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y)
    (hs : ∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ z)
    {q : ℕ} (hq : q ∈ (P.lcm (fun p ↦ p - 1)).primeFactors) :
    let L := P.lcm (fun p ↦ p - 1)
    (q : ℝ) ≤ z ∧ (q : ℝ) ^ L.factorization q ≤ y := by
  intro L
  have hne (p : ℕ) (hpP : p ∈ P) : p - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (hp p hpP).1.one_lt).ne'
  have hpos : 0 < L.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
  have he : L.factorization q = P.sup (fun p ↦ (p - 1).factorization q) :=
    Finset.factorization_lcm hne q
  have hP : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty, Nat.bot_eq_zero] at he
    exact hpos.ne' he
  obtain ⟨p, hpP, hmax⟩ := Finset.exists_mem_eq_sup P hP (fun p ↦ (p - 1).factorization q)
  have hfac := he.trans hmax
  have hqf : q ∈ (p - 1).primeFactors := Finsupp.mem_support_iff.mpr (hfac ▸ hpos.ne')
  have hpow : q ^ L.factorization q ≤ p :=
    (hfac.symm ▸ (Nat.ordProj_le q (hne p hpP))).trans (Nat.sub_le _ _)
  have hpow' : (q : ℝ) ^ L.factorization q ≤ (p : ℝ) := by
    exact_mod_cast hpow
  exact ⟨hs p hpP q hqf, hpow'.trans (hp p hpP).2⟩

/-- A set of natural numbers at most a nonnegative real `z` has at most
`z + 1` elements, by inclusion in the range of its floor plus one. -/
private theorem card_le_of_le_real (S : Finset ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hS : ∀ q ∈ S, (q : ℝ) ≤ z) : (S.card : ℝ) ≤ z + 1 := by
  have hf : S ⊆ Finset.range (⌊z⌋₊ + 1) := fun q hq ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hS q hq)))
  have hc := Finset.card_le_card hf
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le.mpr hc : (S.card : ℝ) ≤ ↑(⌊z⌋₊ + 1))
  rw [Nat.cast_add, Nat.cast_one] at hc'
  exact hc'.trans (add_le_add (Nat.floor_le hz) le_rfl)

/-- Factor the logarithm of a nonzero natural number as a sum over its
maximal prime powers. -/
private theorem log_nat_eq_sum_prime_powers (L : ℕ) (hL : L ≠ 0) :
    Real.log (L : ℝ) =
    ∑ q ∈ L.primeFactors, Real.log ((q : ℝ) ^ L.factorization q) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hL]
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow]
  · intro q hq
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)

/-- For primes bounded by `y` whose predecessors have prime factors at most `z`,
the logarithm of the Carmichael exponent of their product is at most
`(z + 1) * log y`. Each maximal prime power occurs in one predecessor. -/
theorem log_carmichael_prod_le (P : Finset ℕ) {y z : ℝ} (hy : 1 ≤ y) (hz : 0 ≤ z)
    (hp : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y)
    (hs : ∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ z) :
    Real.log (ArithmeticFunction.carmichael (P.prod id) : ℝ) ≤ (z + 1) * Real.log y := by
  rw [carmichael_prod_eq_lcm_pred P (fun p hpP ↦ (hp p hpP).1)]
  let L := P.lcm (fun p ↦ p - 1)
  have hne (p : ℕ) (hpP : p ∈ P) : p - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (hp p hpP).1.one_lt).ne'
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr hne
  have hsupport (q : ℕ) (hq : q ∈ L.primeFactors) :
      (q : ℝ) ≤ z ∧ (q : ℝ) ^ L.factorization q ≤ y := pred_lcm_prime_power P hp hs hq
  have hc := card_le_of_le_real L.primeFactors hz (fun q hq ↦ (hsupport q hq).1)
  change Real.log (L : ℝ) ≤ _
  rw [log_nat_eq_sum_prime_powers L hL]
  calc
    _ ≤ (L.primeFactors.card : ℝ) * Real.log y := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := L.primeFactors) (g := fun _ ↦ Real.log y)
          (fun q hq ↦
            Real.log_le_log (pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos) _)
              (hsupport q hq).2))
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg hy)

/-- If `0 ≤ a < 1`, primes at most `y` with `y ^ a`-smooth predecessors
have a product with Carmichael exponent at most `exp (ε * (y / log y))`,
uniformly in the finite prime set for all sufficiently large `y`. The
logarithm bound reduces this to the domination of `(log y)^2` by `y ^ (1-a)`. -/
theorem carmichael_smooth_prod_eventually {a ε : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
      (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) →
      (ArithmeticFunction.carmichael (P.prod id) : ℝ) ≤ Real.exp (ε * (y / Real.log y)) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ha₁)).bound
    (half_pos hε)
  filter_upwards [h, Filter.eventually_ge_atTop (2 : ℝ)] with y hlog hy
  intro P hp hs
  have hy₀ : 0 ≤ y := zero_le_two.trans hy
  have hy₁ : 1 ≤ y := one_le_two.trans hy
  have hlog₀ : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  have hpow := Real.rpow_nonneg hy₀ a
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy₀ _)] at hlog
  apply Real.le_exp_of_log_le
  refine (log_carmichael_prod_le P hy₁ hpow hp hs).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hlog₀]
  calc
    (y ^ a + 1) * Real.log y * Real.log y =
        (y ^ a + 1) * Real.log y ^ 2 := by ring
    _ ≤ (2 * y ^ a) * Real.log y ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by linarith only [Real.one_le_rpow hy₁ ha]) (sq_nonneg _)
    _ ≤ (2 * y ^ a) * ((ε / 2) * y ^ (1 - a)) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg zero_le_two hpow)
    _ = ε * y := by
      calc
        _ = ε * (y ^ a * y ^ (1 - a)) := by ring
        _ = ε * y := by
          rw [← Real.rpow_add (zero_lt_two.trans_le hy), add_sub_cancel, Real.rpow_one]

/-- For a fixed positive cutoff fraction `κ`, at most `16 * κ * (y / log y)`
primes lie at or below `2 * κ * y` for all sufficiently large `y`.
Chebyshev's upper bound applies after rescaling the argument. -/
private theorem larsen_small_primes_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊2 * κ * y⌋₊ : ℝ) ≤ 16 * κ * (y / Real.log y) := by
  have hc : 0 < 2 * κ := mul_pos zero_lt_two hκ
  have hscale : Filter.Tendsto (fun y : ℝ ↦ 2 * κ * y) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos hc).mpr Filter.tendsto_id
  filter_upwards [hscale.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    hscale.eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (-(2 * Real.log (2 * κ))),
    Filter.eventually_ge_atTop (2 : ℝ)] with y H hx hylog hy
  have hy₀ := zero_lt_two.trans_le hy
  have hlog := Real.log_pos (one_lt_two.trans_le hy)
  have hx₀ := zero_lt_two.trans_le hx
  have hhalf : Real.log y / 2 ≤ Real.log (2 * κ * y) := by
    rw [Real.log_mul hc.ne' hy₀.ne']
    linarith only [hylog]
  have hconst : Real.log 4 + 1 ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)]
  calc
    _ ≤ (Real.log 4 + 1) * (2 * κ * y) / Real.log (2 * κ * y) := H
    _ ≤ 4 * (2 * κ * y) / (Real.log y / 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hx₀.le)
        ((half_pos hlog).le.trans hhalf)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) hx₀.le) (half_pos hlog) hhalf)
    _ = _ := by ring

/-- In a finite set of primes, discarding primes at most `B` and one
specified integer loses at most `primeCounting B + 1` elements.
The loss bound counts small primes and uses the cardinality bound for an erase. -/
private theorem prime_cutoff_erase_card (P : Finset ℕ) (B e : ℕ)
    (hp : ∀ p ∈ P, p.Prime) :
    P.card ≤ ((P.filter fun p ↦ B < p).erase e).card + Nat.primeCounting B + 1 := by
  let R := P.filter fun p ↦ B < p
  let S := P.filter fun p ↦ ¬B < p
  have hsmall : S ⊆ Nat.primesLE B := fun p hpS ↦
    let h := Finset.mem_filter.mp hpS
    Nat.mem_primesLE.mpr ⟨Nat.not_lt.mp h.2, hp p h.1⟩
  have hS : S.card ≤ Nat.primeCounting B := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card hsmall
  have hR : R.card ≤ (R.erase e).card + 1 := by
    by_cases he : e ∈ R
    · exact (Finset.card_erase_add_one he).ge
    · rw [Finset.erase_eq_of_notMem he]
      exact Nat.le_succ _
  have hcard : R.card + S.card = P.card := P.card_filter_add_card_filter_not (fun p ↦ B < p)
  calc
    P.card = R.card + S.card := hcard.symm
    _ ≤ ((R.erase e).card + 1) + Nat.primeCounting B := add_le_add hR hS
    _ = _ := by rw [add_right_comm]

/-- A supply of at least `η * (y / log y)` primes bounded by `y` with
`y ^ a`-smooth predecessors gives at least half as many after removing
primes up to `2 * κ * y` and an arbitrary exceptional integer `e`.
The retained product has Carmichael exponent at most
`exp (ε * (y / log y))` for all sufficiently large `y`. -/
theorem larsen_smooth_primes_trim_eventually {a η κ ε : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hη : 0 < η) (hκ : 0 < κ)
    (hκsmall : κ ≤ η / 64) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
      (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) →
      η * (y / Real.log y) ≤ P.card →
      ∀ e : ℕ, ∃ Q ⊆ P, e ∉ Q ∧
        (η / 2) * (y / Real.log y) ≤ Q.card ∧
        (∀ p ∈ Q, p.Prime ∧ 2 * κ * y < (p : ℝ) ∧ (p : ℝ) ≤ y) ∧
        (∀ p ∈ Q, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) ∧
        (ArithmeticFunction.carmichael (Q.prod id) : ℝ) ≤ Real.exp (ε * (y / Real.log y)) := by
  have hlog := Real.isLittleO_log_id_atTop.bound (div_pos hη (by norm_num only : (0 : ℝ) < 4))
  filter_upwards [larsen_small_primes_eventually hκ, carmichael_smooth_prod_eventually ha ha₁ hε,
    hlog, Filter.eventually_ge_atTop (2 : ℝ)] with y hsmall hexponent hone hy
  intro P hp hs hP e
  have hy₀ := zero_lt_two.trans_le hy
  have hlog₀ := Real.log_pos (one_lt_two.trans_le hy)
  have hz₀ := div_nonneg hy₀.le hlog₀.le
  have hκy : (Nat.primeCounting ⌊2 * κ * y⌋₊ : ℝ) ≤ (η / 4) * (y / Real.log y) :=
    hsmall.trans (mul_le_mul_of_nonneg_right (by linarith only [hκsmall]) hz₀)
  have hOne : 1 ≤ (η / 4) * (y / Real.log y) := by
    rw [id_eq, Real.norm_of_nonneg hlog₀.le, Real.norm_of_nonneg hy₀.le] at hone
    rw [← mul_div_assoc, le_div_iff₀ hlog₀, one_mul]
    exact hone
  let B := ⌊2 * κ * y⌋₊
  let Q := (P.filter fun p ↦ B < p).erase e
  have hsub : Q ⊆ P := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hQ : (P.card : ℝ) ≤ (Q.card : ℝ) + Nat.primeCounting B + 1 := by
    exact_mod_cast prime_cutoff_erase_card P B e (fun p hpP ↦ (hp p hpP).1)
  have hQs : ∀ p ∈ Q, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a :=
    fun p hpQ ↦ hs p (hsub hpQ)
  have hQexp := hexponent Q (fun p hpQ ↦ hp p (hsub hpQ)) hQs
  refine ⟨Q, hsub, Finset.notMem_erase _ _, ?_, ?_, hQs, hQexp⟩
  · change (Nat.primeCounting B : ℝ) ≤ _ at hκy
    linarith only [hP, hQ, hκy, hOne]
  · intro p hpQ
    have h := hp p (hsub hpQ)
    exact ⟨h.1, Nat.lt_of_floor_lt (Finset.mem_filter.mp (Finset.mem_erase.mp hpQ).2).2, h.2⟩

end PseudoPrime.AnalyticNumberTheory.AGP
