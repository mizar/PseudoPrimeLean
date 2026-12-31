/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFiniteEndpoints
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedExplicitTail
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeLower
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFixedTail
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSmallInputs
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.Analysis.ExplicitLogSqrtAbsorption
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Closing the gap between the finite and tail bounds -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The sharper signed upper and lower bounds combine into this factor
past the right edge of the spline support. -/
private noncomputable def gapFactor (s : ℝ) : ℝ :=
  -153.569 + 156 * Real.exp (-s / 2) + 1.371 * refinedPsiBudget s

/-- The logarithm at 55 and the lower slope bound on the comparison band
give an affine lower bound for the logarithm in the Chebyshev main term. -/
private theorem gap_log_lower {s : ℝ} (hs : 55 ≤ s) (hU : s ≤ 62) :
    3.82501 + (s - 55) / 62 ≤ Real.log (5 * s / 6) := by
  have hs₀ : 0 < s := (by norm_num only : (0 : ℝ) < 55).trans_le hs
  have h55 :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (275 / 6 : ℚ) 6 10 3.82501 3.82502 = true by
          decide +kernel)).1
  have h₁ : (3.82501 : ℝ) ≤ Real.log (275 / 6) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] using h55
  have h₂ := Real.one_sub_inv_le_log_of_pos (div_pos hs₀ (by norm_num only : (0 : ℝ) < 55))
  rw [inv_div] at h₂
  have h₃ : (s - 55) / 62 ≤ (s - 55) / s := div_le_div_of_nonneg_left (sub_nonneg.mpr hs) hs₀ hU
  rw [sub_div s 55 s, div_self hs₀.ne'] at h₃
  have heq : Real.log (275 / 6) + Real.log (s / 55) = Real.log (5 * s / 6) := by
    rw [← Real.log_mul (by norm_num only : (275 / 6 : ℝ) ≠ 0) (div_pos hs₀ (by norm_num only)).ne']
    congr 1
    ring
  linarith only [h₁, h₂, h₃, heq]

/-- The exponential anchor at half of 58.81 is enclosed by a rational logarithm check. -/
private theorem gap_exp_anchor : (5894250000000 : ℝ) ≤ Real.exp (58.81 / 2) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (5894250000000 : ℚ) 43 12 29.404 29.405 = true by
          decide +kernel)).2
  apply (Real.log_le_iff_le_exp (by norm_num only : (0 : ℝ) < 5894250000000)).mp
  norm_num only [Rat.cast_ofNat, Rat.cast_ofScientific] at h ⊢
  exact h

/-- Squaring the exponential tangent at half the displacement provides a
quadratic lower bound about the anchor throughout the comparison band. -/
private theorem gap_exp_lower_poly {s : ℝ} (hs : 55 ≤ s) :
    (5894250000000 : ℝ) * (1 + (s - 58.81) / 4) ^ 2 ≤ Real.exp (s / 2) := by
  have hx : 0 ≤ 1 + (s - 58.81) / 4 := by linarith only [hs]
  have h := Real.add_one_le_exp ((s - 58.81) / 4)
  rw [add_comm] at h
  have hsq := pow_le_pow_left₀ hx h 2
  rw [pow_two (Real.exp _), ← Real.exp_add] at hsq
  exact
    (mul_le_mul gap_exp_anchor hsq (sq_nonneg _) (Real.exp_nonneg _)).trans_eq
      (by
        rw [← Real.exp_add]; congr 1; ring)

/-- Above log cutoff 55 the remaining exponential term is at most one billionth. -/
private theorem gap_small_error {s : ℝ} (hs : 55 ≤ s) : 156 * Real.exp (-s / 2) ≤ 0.000000001 := by
  have h28 : (156000000000 : ℝ) ≤ Real.exp 27 := by
    have h := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 27
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
    exact (by norm_num only : (156000000000 : ℝ) ≤ 2.7182818283 ^ (27 : ℕ)).trans h
  have h := Real.exp_le_exp.mpr (by linarith only [hs] : -s / 2 ≤ -27)
  rw [Real.exp_neg, ← one_div] at h
  have h' := one_div_le_one_div_of_le (by norm_num only : (0 : ℝ) < 156000000000) h28
  exact (mul_le_mul_of_nonneg_left (h.trans h') (by norm_num only)).trans (by norm_num only)

/-- Bound the Chebyshev contribution by a quadratic using the affine logarithm
lower bound. Nonnegativity of the shifted main-term argument permits squaring. -/
private theorem gap_budget_le {s : ℝ} (hs : 55 ≤ s) (ht : s ≤ 62) :
    1.371 * refinedPsiBudget s ≤
      0.218201427 * ((s / 2 - (3.82501 + (s - 55) / 62) + 1) ^ 2 + 1 + 5 * s / 6) +
        1.371 * 0.532 := by
  let a := s / 2 - Real.log (5 * s / 6)
  have hs₀ : 0 < s := by linarith only [hs]
  have hlog :=
    Real.log_le_log (by linarith only [hs₀] : 0 < 5 * s / 6)
      (by linarith only [hs₀] : 5 * s / 6 ≤ s)
  have hp := mul_nonneg hs₀.le (by linarith only [hs] : 0 ≤ s - 4)
  have hsqrt : Real.sqrt s ≤ s / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hs], by nlinarith only [hp]⟩
  have ha : 0 ≤ a := sub_nonneg.mpr (hlog.trans ((Analysis.log_le_sqrt_of_pos hs₀).trans hsqrt))
  have hsq :=
    pow_le_pow_left₀ (by linarith only [ha] : 0 ≤ a + 1)
      (by
        dsimp only [a]
        linarith only [gap_log_lower hs ht] : a + 1 ≤ s / 2 - (3.82501 + (s - 55) / 62) + 1)
      2
  have hnum : 0 ≤ a ^ 2 + 2 * a + 2 + 5 * s / 6 := by nlinarith only [ha, hs₀, sq_nonneg a]
  have hcoef : (1.371 : ℝ) / (2 * Real.pi) ≤ 0.218201427 := by
    apply (div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
    linarith only [Real.pi_gt_d20]
  have hmul := mul_le_mul_of_nonneg_right hcoef hnum
  have hquad := mul_le_mul_of_nonneg_left hsq (by norm_num only : (0 : ℝ) ≤ 0.218201427)
  change 1.371 * ((a ^ 2 + 2 * a + 2 + 5 * s / 6) / (2 * Real.pi) + 0.532) ≤ _
  rw [mul_add,
    show
      1.371 * ((a ^ 2 + 2 * a + 2 + 5 * s / 6) / (2 * Real.pi)) =
        1.371 / (2 * Real.pi) * (a ^ 2 + 2 * a + 2 + 5 * s / 6)
      by ring]
  rw [show (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 by ring] at hquad
  linarith only [hmul, hquad]

/-- A rational quadratic comparison bounds the signed scalar error on
the entire intermediate band. Complete the square near the minimum. -/
private theorem gap_scalar_lt {s : ℝ} (hs : 55 ≤ s) (hU : s ≤ 62) :
    Real.exp (-s / 2) * gapFactor s < 0.000000000001960 := by
  have hpoly : gapFactor s < 0.000000000001960 * (5894250000000 * (1 + (s - 58.81) / 4) ^ 2) := by
    have hsq :
      0 ≤
        (0.000000000001960 * 5894250000000 / 16 - 0.218201427 * (1 / 2 - 1 / 62) ^ 2) *
          (s - 58.814) ^ 2 :=
      mul_nonneg (by norm_num only) (sq_nonneg _)
    unfold gapFactor
    nlinarith only [gap_budget_le hs hU, gap_small_error hs, hsq]
  have h := hpoly.trans_le (mul_le_mul_of_nonneg_left (gap_exp_lower_poly hs) (by norm_num only))
  calc
    _ < Real.exp (-s / 2) * (0.000000000001960 * Real.exp (s / 2)) :=
      mul_lt_mul_of_pos_left h (Real.exp_pos _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]

/-- The finite and tail endpoints put the intermediate logarithmic cutoff
within the band used in the quadratic scalar comparison. -/
private theorem gap_cutoff_band {L : ℝ} (hL : 2 * 10 ^ 12 ≤ L) (hU : L ≤ 4 * 10 ^ 13) :
    Real.log (0.27006127589021 * L ^ 2) ∈ Set.Icc (55 : ℝ) 62 := by
  have h₀ :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck ((0.27006127589021 : ℚ) * (2 * 10 ^ 12) ^ 2) 80 0 55
              56 =
            true
          by decide +kernel)).1
  have hlo : (55 : ℝ) ≤ Real.log ((0.27006127589021 : ℝ) * (2 * 10 ^ 12) ^ 2) := by
    norm_num only [Rat.cast_ofNat, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofScientific] at h₀ ⊢
    exact h₀
  have h₁ :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck ((0.27006127589021 : ℚ) * (4 * 10 ^ 13) ^ 2) 89 1 61
              62 =
            true
          by decide +kernel)).2
  have hhi : Real.log ((0.27006127589021 : ℝ) * (4 * 10 ^ 13) ^ 2) ≤ 62 := by
    norm_num only [Rat.cast_ofNat, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofScientific] at h₁ ⊢
    exact h₁
  have hc : (0 : ℝ) < 0.27006127589021 := by norm_num only
  have hA : (0 : ℝ) < 2 * 10 ^ 12 := by norm_num only
  have hL₀ := hA.trans_le hL
  exact
    ⟨hlo.trans
        (Real.log_le_log (mul_pos hc (sq_pos_of_pos hA))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hL 2) hc.le)),
      (Real.log_le_log (mul_pos hc (sq_pos_of_pos hL₀))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hU 2) hc.le)).trans
        hhi⟩

/-- The ratio 9562565 / 18401077 lies below the square root and above the
threshold required by the mass comparison. Both inequalities are exact. -/
private theorem gap_mass_margin :
    0.000000000001960 <
      (∫ u : ℝ, refinedSplineLinear u ^ 2) *
        (1.28285503593182889755 - 2 / (3 * Real.sqrt 0.27006127589021)) := by
  let r : ℝ := 9562565 / 18401077
  have hr : 0 < r := by norm_num only [r]
  have hs : r ≤ Real.sqrt 0.27006127589021 :=
    (Real.le_sqrt hr.le (by norm_num only)).mpr (by norm_num only [r])
  have hdiv : (2 : ℝ) / (3 * Real.sqrt 0.27006127589021) ≤ 2 / (3 * r) :=
    div_le_div_of_nonneg_left (by norm_num only) (mul_pos (by norm_num only) hr)
      (mul_le_mul_of_nonneg_left hs (by norm_num only))
  rw [refined_spline_norm_exact]
  exact
    (by norm_num only [r] :
          (0.000000000001960 : ℝ) <
            (10937248049524429650639079311813681 / 5120000000000000000000000000000000) *
              (1.28285503593182889755 - 2 / (3 * r))).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv _) (by norm_num only))

/-- Combine the signed prime-sum bounds for the uniform case in the
remaining interval. The scalar comparison is strict at its target coefficient. -/
private theorem gap_uniform_witness {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hL : 2 * 10 ^ 12 ≤ Real.log n) (hU : Real.log n ≤ 4 * 10 ^ 13) :
    HasRejectingPrime n (0.27006127589021 * Real.log n ^ 2) := by
  apply uniform_witness_from_factors hn ho hu
  intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
  let c : ℝ := 0.27006127589021
  let X := c * Real.log n ^ 2
  let S := Real.log X
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  let C : ℝ := 1.28285503593182889755
  have hc : 0 < c := by norm_num only [c]
  have hL₀ : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 2 * 10 ^ 12).trans_le hL
  have hX : 0 < X := mul_pos hc (sq_pos_of_pos hL₀)
  obtain ⟨hs, ht⟩ := gap_cutoff_band hL hU
  have hN : 0 ≤ N := by
    rw [show N = _ from refined_spline_norm_exact]
    norm_num only
  have hMass : C * N ≤ refinedAppendixMass :=
    (mul_le_mul_of_nonneg_right (by norm_num only [C]) hN).trans refined_appendix_mass_certified.le
  have hMargin :
    N * (C - 2 / (3 * Real.sqrt c)) ≤ refinedAppendixMass - 2 * N / (3 * Real.sqrt c) := by
    rw [mul_sub, ← mul_div_assoc, mul_comm N 2, mul_comm N C]
    exact sub_le_sub_right hMass _
  have hGap : gapFactor S * Real.exp (-S / 2) < N * (C - 2 / (3 * Real.sqrt c)) := by
    rw [mul_comm (gapFactor S)]
    exact (gap_scalar_lt hs ht).trans gap_mass_margin
  refine
    spline_witness_of_scaled_gap (N := N) (J := refinedAppendixMass) (P :=
      refinedMidPrimeSum hp hq hr X + 153.949) (E := gapFactor S) hc hMargin hL₀ hGap ?_
  dsimp only
  intro hpass
  have hUpper :=
    refined_prime_upper_past_support hGRH hn ho hu hprod hp hq hr hX
      ((by norm_num only : (50 + 155 / 10 ^ 8 : ℝ) ≤ 55).trans hs) hpass refined_correlation_decay
      refined_correlation_pole_certified
  have hbudget :=
    refined_psi_budget_le hGRH.riemann hX ((by norm_num only : (47 / 2 : ℝ) ≤ 55).trans hs)
  have hb := (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans hbudget
  have hpsi : X - refinedPsiBudget S * Real.sqrt X ≤ Chebyshev.psi X := by
    have h := (div_le_iff₀ (Real.sqrt_pos.mpr hX)).mp hbudget
    linarith only [h, neg_le_abs (Chebyshev.psi X - X)]
  have hLower :=
    refined_prime_lower_log28_of_psi hGRH.riemann hn ho hu hprod hp hq hr hX
      ((by norm_num only : (28.251 : ℝ) ≤ 55).trans hs) hb hpsi hpass
  constructor
  · linarith only [hUpper]
  · change refinedAppendixMass * Real.sqrt X - gapFactor S ≤ refinedMidPrimeSum hp hq hr X + 153.949
    dsimp only [gapFactor, S]
    linarith only [hLower]

/-- Under GRH, every odd composite with logarithm at least eight has
a rejecting prime strictly below coefficient 0.27006127589021 times
the squared logarithm. The refined comparison joins the previously
certified finite and tail intervals. -/
public theorem refined_global_witness_27006127589021 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127589021 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  by_cases hA : Real.log n ≤ 2 * 10 ^ 12
  · obtain ⟨p, hp, hb, hf⟩ := refined_finite_2700612758902 hGRH hn ho hc hL hA
    exact ⟨p, hp, hb.trans_le (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)), hf⟩
  by_cases hB : 4 * 10 ^ 13 ≤ Real.log n
  · obtain ⟨p, hp, hb, hf⟩ := refined_tail_2700612758902 hGRH hn ho hc hB
    exact ⟨p, hp, hb.trans_le (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)), hf⟩
  by_cases hu : UniformKorseltTriple n
  · have hw := gap_uniform_witness hGRH hn ho hu (le_of_not_ge hA) (le_of_not_ge hB)
    have hcast : ((0.27006127589021 : ℚ) : ℝ) = 0.27006127589021 := by norm_num only
    rw [← hcast] at hw ⊢
    exact hw.exists_strict_rat hn (by norm_num only)
  obtain ⟨p, hp, hb, hf⟩ := quarter_nonuniform_log8 hn ho hc hu hGRH hL
  have hpos := (by norm_num only : (0 : ℝ) < 8).trans_le hL
  exact ⟨p, hp, hb.trans_lt (mul_lt_mul_of_pos_right (by norm_num only) (sq_pos_of_pos hpos)), hf⟩

/-- Under GRH, monotonicity of the quadratic cutoff gives a strict witness
at coefficient 0.270061275890734 from the sharper global result. -/
public theorem refined_global_witness_270061275890734 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890734 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hb, hf⟩ := refined_global_witness_27006127589021 hGRH hn ho hc hL
  exact ⟨p, hp, hb.trans_le (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)), hf⟩

/-- Under GRH, monotonicity of the quadratic cutoff gives a strict witness
at coefficient 0.27006127589074 from the sharper global result. -/
public theorem refined_global_witness_27006127589074 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127589074 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hb, hf⟩ := refined_global_witness_27006127589021 hGRH hn ho hc hL
  exact ⟨p, hp, hb.trans_le (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)), hf⟩

/-- Any coefficient from the sharpened global value through one gives a
primality criterion. The small-input quarter-square estimate supplies the
composite direction before log eight. -/
private theorem refined_criterion_of_le {c : ℝ} {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hlo : 0.27006127589021 ≤ c) (hhi : c ≤ 1) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (c * Real.log n ^ 2) → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun hpass ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hprime hb ↦ ?_⟩
  · by_cases hL : 8 ≤ Real.log n
    · obtain ⟨p, hp, hb, hf⟩ := refined_global_witness_27006127589021 hGRH hn ho hc hL
      exact
        hf
          (hpass p hp
            (hb.le.trans ((mul_le_mul_of_nonneg_right hlo (sq_nonneg _)).trans (le_max_right _ _))))
    · have hq : (1 / 4 : ℝ) ≤ c := (by norm_num only : (1 / 4 : ℝ) ≤ 0.27006127589021).trans hlo
      obtain ⟨p, hp, hb, hf⟩ := quarter_witness_log_le_eight hn ho hc (le_of_not_ge hL)
      exact
        hf (hpass p hp (hb.trans (max_le_max_left _ (mul_le_mul_of_nonneg_right hq (sq_nonneg _)))))
  · exact
      prime_pass_of_log_sq ho hp hprime
        (hb.trans (max_le_max_left _ (mul_le_of_le_one_left (sq_nonneg _) hhi)))

/-- Under GRH an odd integer greater than one is prime exactly when
it passes strong Miller–Rabin at every prime base through the sharpened
global cutoff or two. -/
public theorem refined_prime_criterion_27006127589021 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.27006127589021 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  refined_criterion_of_le hGRH hn ho le_rfl (by norm_num only)

/-- Under GRH an odd integer greater than one is prime exactly when it
passes strong Miller–Rabin up to coefficient 0.270061275890734 times
the squared logarithm, with a cutoff of at least two. -/
public theorem refined_prime_criterion_270061275890734 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.270061275890734 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  refined_criterion_of_le hGRH hn ho (by norm_num only) (by norm_num only)

/-- Under GRH an odd integer greater than one is prime exactly when it
passes strong Miller–Rabin up to coefficient 0.27006127589074 times
the squared logarithm, with a cutoff of at least two. -/
public theorem refined_prime_criterion_27006127589074 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.27006127589074 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  refined_criterion_of_le hGRH hn ho (by norm_num only) (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
