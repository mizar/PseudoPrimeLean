/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFixedTail
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeLower
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalarShape
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit entry for arbitrary refined-spline tail coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd composite above the explicit entry for a real
coefficient strictly above the critical value has a prime strong
Miller–Rabin witness strictly below that coefficient times the squared
logarithm. The uniform case uses the certified prime sums at the midpoint
coefficient, where the signed correction to the upper bound is negative. -/
theorem refined_witness_at_tail_entry {n : ℕ} {c : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : 4 / (9 * (1.28285503593182889755 : ℝ) ^ 2) < c)
    (hEntry : refinedSplineTailEntry 1.28285503593182889755 2 c ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  let C : ℝ := 1.28285503593182889755
  let d := (c + 4 / (9 * C ^ 2)) / 2
  let X := d * Real.log n ^ 2
  have hmid : 4 / (9 * C ^ 2) < d := by
    dsimp only [d, C]
    linarith only [hCoeff]
  have hd : 0 < d := (by norm_num only [C] : 0 < 4 / (9 * C ^ 2)).trans hmid
  have hLog : 8 ≤ Real.log n := (le_max_left _ _).trans hEntry
  have hS : 80 ≤ Real.log X := (le_max_left _ _).trans (spline_log_ge_entry hd hEntry)
  have hL : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hLog
  by_cases hu : UniformKorseltTriple n
  · apply uniform_with_factors hn ho hu
    intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
    have hN := refined_spline_norm_ge_two
    have hN₀ := (by norm_num only : (0 : ℝ) ≤ 2).trans hN
    have hMass : (∫ u : ℝ, refinedSplineLinear u ^ 2) * C ≤ refinedAppendixMass := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by norm_num only [C]) hN₀).trans
        refined_appendix_mass_certified.le
    have hX : 0 < X := mul_pos hd (sq_pos_of_pos hL)
    apply refined_spline_witness_of_norm_lower (C := C) (P := refinedMidPrimeSum hp hq hr X)
      (by norm_num only [C]) (by norm_num only) hN hCoeff hMass hEntry
    dsimp only
    intro hpass
    have hUpper := refined_mid_prime_upper_log51 hGRH hn ho hu hprod hp hq hr hX
      ((by norm_num only : (51 : ℝ) ≤ 80).trans hS) hpass refined_correlation_decay
      refined_correlation_pole_certified
    rw [refinedMidSignedError, ite_eq_right (by linarith only [hS]),
      max_eq_right (by linarith only [hS]), mul_zero, add_zero] at hUpper
    have hLower := refined_prime_lower_log53 hGRH.riemann hn ho hu hprod hp hq hr hX
      ((by norm_num only : (53 : ℝ) ≤ 80).trans hS) hpass
    rw [refinedMidEnvelopeError, refinedMidScalarA, div_mul_eq_mul_div, ← mul_assoc] at hLower
    exact ⟨by linarith only [hUpper], hLower⟩
  · obtain ⟨p, hp, hb, hf⟩ := quarter_nonuniform_log8 hn ho hc hu hGRH hLog
    have hQuarter : (1 / 4 : ℝ) < c :=
      (by norm_num only : (1 / 4 : ℝ) < 4 / (9 * (1.28285503593182889755 : ℝ) ^ 2)).trans
        hCoeff
    exact ⟨p, hp, hb.trans_lt (mul_lt_mul_of_pos_right hQuarter (sq_pos_of_pos hL)), hf⟩

/-- Bound the weighted scalar error at a tail endpoint using upper and
lower enclosures for the cutoff and the positive square root. -/
private theorem refined_tail_gap_at_endpoint {c L t r : ℝ} (hc : 0 < c)
    (hL : 0 < L) (hr : 0 ≤ r) (hrc : r ^ 2 ≤ c)
    (hS : 57.1125 ≤ Real.log (c * L ^ 2)) (ht : Real.log (c * L ^ 2) ≤ t)
    (hgap : -153.42 + 0.000000001 + 0.05455035675 * (t * (t - 4.03)) <
      (∫ u : ℝ, refinedSplineLinear u ^ 2) * (1.28285503593182889755 * r - 2 / 3) * L) :
    refinedMidTailValue (Real.log (c * L ^ 2)) <
      (∫ u : ℝ, refinedSplineLinear u ^ 2) *
        (1.28285503593182889755 - 2 / (3 * Real.sqrt c)) := by
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  let C : ℝ := 1.28285503593182889755
  let S := Real.log (c * L ^ 2)
  let u := Real.sqrt c
  have hu := Real.sqrt_pos.mpr hc
  have hsqrt : r ≤ u := (Real.le_sqrt hr hc.le).mpr hrc
  have hN : 0 ≤ N := (by norm_num only : (0 : ℝ) ≤ 2).trans refined_spline_norm_ge_two
  have hScale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num only [C] : 0 ≤ C))
        (2 / 3)) hN) hL.le
  have he : Real.exp (S / 2) = u * L := by
    have heq : c * L ^ 2 = (u * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
    dsimp only [S]
    rw [heq, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num only : (2 : ℝ) ≠ 0),
      Real.exp_log (mul_pos hu hL)]
  change Real.exp (-S / 2) * refinedMidTailFactor S < N * (C - 2 / (3 * u))
  rw [neg_div, Real.exp_neg, he, mul_comm, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (mul_pos hu hL)).mpr
  have hDiv : 2 / (3 * u) * u = (2 / 3 : ℝ) := by
    rw [← div_div, div_mul_cancel₀ _ hu.ne']
  calc
    _ ≤ _ := refined_mid_tail_factor_le hS ht
    _ < N * (C * r - 2 / 3) * L := hgap
    _ ≤ N * (C * u - 2 / 3) * L := hScale
    _ = _ := by rw [← hDiv]; ring

/-- A rational tail row follows under GRH from its two log enclosures and
one rational comparison of the signed scalar error with the mass margin.
The comparison transfers to every larger logarithm by the derivative sign. -/
theorem refined_tail_of_endpoint_bounds {n : ℕ} {c : ℚ} {L₀ t r : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hc₀ : (1 / 4 : ℝ) < c) (hL₀ : 8 ≤ L₀) (hL : L₀ ≤ Real.log n)
    (hS : 57.1125 ≤ Real.log ((c : ℝ) * L₀ ^ 2))
    (ht : Real.log ((c : ℝ) * L₀ ^ 2) ≤ t) (hr : 0 ≤ r) (hrc : r ^ 2 ≤ c)
    (hgap : -153.42 + 0.000000001 + 0.05455035675 * (t * (t - 4.03)) <
      (10937248049524429650639079311813681 / 5120000000000000000000000000000000 : ℝ) *
        (1.28285503593182889755 * r - 2 / 3) * L₀) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcPos := (by norm_num only : (0 : ℝ) < 1 / 4).trans hc₀
  have hLog := hL₀.trans hL
  have hL₀' := (by norm_num only : (0 : ℝ) < 8).trans_le hL₀
  have hLog' := hL₀'.trans_le hL
  apply HasRejectingPrime.exists_strict_rat hn (Rat.cast_ne_zero.mp hcPos.ne')
  by_cases hu : UniformKorseltTriple n
  · apply uniform_witness_from_factors hn ho hu
    intro p q r' _ _ _ _ _ _ _ _ _ _ hprod hp hq hr'
    let X := (c : ℝ) * Real.log n ^ 2
    let S := Real.log X
    let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
    let C : ℝ := 1.28285503593182889755
    have hS₀ : Real.log ((c : ℝ) * L₀ ^ 2) ≤ S :=
      Real.log_le_log (mul_pos hcPos (sq_pos_of_pos hL₀'))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀'.le hL 2) hcPos.le)
    have hX : 0 < X := mul_pos hcPos (sq_pos_of_pos hLog')
    have hValue := refined_tail_gap_at_endpoint hcPos hL₀' hr hrc hS ht
      (by rw [refined_spline_norm_exact]; exact hgap)
    have hAnti := refined_mid_tail_after_peak hS (hS.trans hS₀) hS₀
    have hN : 0 ≤ N := (by norm_num only : (0 : ℝ) ≤ 2).trans refined_spline_norm_ge_two
    have hMass : C * N ≤ refinedAppendixMass :=
      (mul_le_mul_of_nonneg_right (by norm_num only [C]) hN).trans
        refined_appendix_mass_certified.le
    have hMargin : N * (C - 2 / (3 * Real.sqrt c)) ≤
        refinedAppendixMass - 2 * N / (3 * Real.sqrt c) := by
      rw [mul_sub, ← mul_div_assoc, mul_comm N 2, mul_comm N C]
      exact sub_le_sub_right hMass _
    refine spline_witness_of_scaled_gap (N := N) (J := refinedAppendixMass)
      (P := refinedMidPrimeSum hp hq hr' X - refinedMidSignedError S)
      (E := refinedMidTailFactor S) hcPos hMargin hLog' ?_ ?_
    · change refinedMidTailFactor S * Real.exp (-S / 2) < _
      rw [mul_comm]
      exact hAnti.trans_lt hValue
    · dsimp only
      intro hpass
      have h53 := (by norm_num only : (53 : ℝ) ≤ 57.1125).trans (hS.trans hS₀)
      have hUpper := refined_mid_prime_upper_log51 hGRH hn ho hu hprod hp hq hr' hX
        ((by norm_num only : (51 : ℝ) ≤ 53).trans h53) hpass refined_correlation_decay
        refined_correlation_pole_certified
      have hLower := refined_prime_lower_log53 hGRH.riemann hn ho hu hprod hp hq hr' hX
        h53 hpass
      have hError := refined_mid_errors_add S
      rw [refinedMidFactor, ite_eq_right (by linarith only [h53]),
        max_eq_right (by linarith only [h53]), mul_zero, add_zero] at hError
      exact ⟨by linarith only [hUpper], by linarith only [hLower, hError]⟩
  · exact (show HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) from
        quarter_nonuniform_log8 hn ho hc hu hGRH hLog).mono
      (mul_le_mul_of_nonneg_right hc₀.le (sq_nonneg _))

/-- A degree-four polynomial with nonnegative terms bounds the
exponential from below on the nonnegative part of the last unit interval. -/
private theorem tail_exp_add_lower (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2.7182818283 : ℝ) ^ k * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) ≤
      Real.exp ((k : ℝ) + x) := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial_succ, Nat.factorial_zero] at h
  have hPoly : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    linarith only [hx, pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
  rw [Real.exp_add, show (k : ℝ) = (k : ℝ) * 1 by rw [mul_one], Real.exp_natCast_mul]
  exact mul_le_mul
    (pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_d9.le k) (by linarith only [h])
    hPoly (pow_nonneg (Real.exp_nonneg _) _)

/-- The smallest cutoff among the tail rows lies above the upper end of
the certified peak band. The integer exponent and residual are bounded separately. -/
private theorem tail_log_at_min_cutoff :
    57.1125 ≤ Real.log ((0.27006127589074 : ℝ) * (6.2 * 10 ^ 12) ^ 2) := by
  have hb : Real.exp (0.1125 : ℝ) ≤ 80 / 71 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only)
      (by norm_num only)).trans (by norm_num only)
  apply (Real.le_log_iff_exp_le (by norm_num only)).mpr
  calc
    _ = Real.exp 1 ^ 57 * Real.exp (0.1125 : ℝ) := by
      rw [show (57.1125 : ℝ) = (57 : ℕ) * (1 : ℝ) + 0.1125 by norm_num only,
        Real.exp_add, Real.exp_natCast_mul]
    _ ≤ (2.72 : ℝ) ^ 57 * (80 / 71) :=
      mul_le_mul
        (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num only)) 57)
        hb (Real.exp_nonneg _) (pow_nonneg (by norm_num only) _)
    _ ≤ _ := by norm_num only

/-- The tail rows use rational root and exponential certificates. The
fixed lower logarithmic cutoff applies whenever the cutoff exceeds the
smallest one in the table. -/
private theorem refined_tail_of_rational_exp {n : ℕ} {c : ℚ} {L₀ x r : ℝ} {k : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hc₀ : (1 / 4 : ℝ) < c) (hL₀ : 8 ≤ L₀) (hL : L₀ ≤ Real.log n)
    (hmin : (0.27006127589074 : ℝ) * (6.2 * 10 ^ 12) ^ 2 ≤ (c : ℝ) * L₀ ^ 2)
    (hx : 0 ≤ x)
    (hX : (c : ℝ) * L₀ ^ 2 ≤
      (2.7182818283 : ℝ) ^ k * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24))
    (hr : 0 ≤ r) (hrc : r ^ 2 ≤ c)
    (hgap : -153.42 + 0.000000001 + 0.05455035675 * (((k : ℝ) + x) * ((k : ℝ) + x - 4.03)) <
      (10937248049524429650639079311813681 / 5120000000000000000000000000000000 : ℝ) *
        (1.28285503593182889755 * r - 2 / 3) * L₀) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hpos : 0 < (0.27006127589074 : ℝ) * (6.2 * 10 ^ 12) ^ 2 := by norm_num only
  have hS := tail_log_at_min_cutoff.trans (Real.log_le_log hpos hmin)
  have ht := (Real.log_le_iff_le_exp (hpos.trans_le hmin)).mpr (hX.trans (tail_exp_add_lower k hx))
  exact refined_tail_of_endpoint_bounds hGRH hn ho hc hc₀ hL₀ hL hS ht hr hrc hgap

/-- Under GRH, the coefficient `0.27006127589074` gives a strict prime
witness bound for every odd composite with logarithm at least `6.2 * 10 ^ 12`.
The signed comparison is certified at the endpoint and decreases afterwards. -/
theorem refined_tail_27006127589074 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 6.2 * 10 ^ 12 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.27006127589074 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006127589074 : ℚ) : ℝ) = 0.27006127589074 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 57) (x := 0.61) (r := 0.519674201679032745113042980)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.270061275889821752` times the squared logarithm for odd composites with
logarithm at least `3.1 * 10 ^ 20`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_270061275889821752 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 3.1 * 10 ^ 20 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.270061275889821752 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061275889821752 : ℚ) : ℝ) = 0.270061275889821752 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 93) (x := 0.06) (r := 0.519674201678149260809767983)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.27006127588982176` times the squared logarithm for odd composites with
logarithm at least `1.2 * 10 ^ 19`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_27006127588982176 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 1.2 * 10 ^ 19 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.27006127588982176 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006127588982176 : ℚ) : ℝ) = 0.27006127588982176 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 86) (x := 0.56) (r := 0.519674201678149268506898199)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.2700612758898218` times the squared logarithm for odd composites with
logarithm at least `2 * 10 ^ 18`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_2700612758898218 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 2 * 10 ^ 18 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758898218 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758898218 : ℚ) : ℝ) = 0.2700612758898218 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 82) (x := 0.98) (r := 0.519674201678149306992549277)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.270061275889822` times the squared logarithm for odd composites with
logarithm at least `2.8 * 10 ^ 17`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_270061275889822 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 2.8 * 10 ^ 17 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.270061275889822 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061275889822 : ℚ) : ℝ) = 0.270061275889822 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 79) (x := 0.04) (r := 0.519674201678149499420804667)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.27006127588983` times the squared logarithm for odd composites with
logarithm at least `5.1 * 10 ^ 15`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_27006127588983 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 5.1 * 10 ^ 15 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.27006127588983 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006127588983 : ℚ) : ℝ) = 0.27006127588983 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 71) (x := 0.03) (r := 0.519674201678157196551020258)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.2700612758899` times the squared logarithm for odd composites with
logarithm at least `3.4 * 10 ^ 14`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_2700612758899 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 3.4 * 10 ^ 14 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758899 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758899 : ℚ) : ℝ) = 0.2700612758899 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 65) (x := 0.62) (r := 0.519674201678224546440406673)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.27006127589` times the squared logarithm for odd composites with
logarithm at least `1.2 * 10 ^ 14`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_27006127589 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 1.2 * 10 ^ 14 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.27006127589 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006127589 : ℚ) : ℝ) = 0.27006127589 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 63) (x := 0.53) (r := 0.519674201678320760568101538)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.2700612758902` times the squared logarithm for odd composites with
logarithm at least `4 * 10 ^ 13`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_2700612758902 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 4 * 10 ^ 13 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758902 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758902 : ℚ) : ℝ) = 0.2700612758902 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 61) (x := 0.34) (r := 0.519674201678513188823491213)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.2700612758905` times the squared logarithm for odd composites with
logarithm at least `1.5 * 10 ^ 13`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_2700612758905 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 1.5 * 10 ^ 13 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758905 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758905 : ℚ) : ℝ) = 0.2700612758905 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 59) (x := 0.37) (r := 0.519674201678801831206575592)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

/-- Under GRH, a prime strong Miller–Rabin witness lies below the coefficient
`0.2700612758907` times the squared logarithm for odd composites with
logarithm at least `7.6 * 10 ^ 12`. The scalar estimate uses the tail derivative sign. -/
theorem refined_tail_2700612758907 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 7.6 * 10 ^ 12 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758907 * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758907 : ℚ) : ℝ) = 0.2700612758907 := by norm_num only
  rw [← hcast]
  refine refined_tail_of_rational_exp (k := 58) (x := 0.01) (r := 0.519674201678994259461965089)
    hGRH hn ho hc ?_ ?_ hL ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num only [hcast]

end PseudoPrime.PrimeTestBounds.MillerRabin
