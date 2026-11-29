/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GaussianSignedResolventWeight
public import PseudoPrime.Analysis.GammaSignedResolventWeight
public import PseudoPrime.Analysis.SignedExponentialMoments
import Mathlib.Tactic.Ring

/-! # Gaussian and Gamma Euler-weight comparison -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The leading node of the Gaussian-minus-17/20-Gamma resolvent combination.
Combining the shared node avoids duplicating its coefficient in the moment certificate. -/
private def gaussianGammaDifferenceHead : ℚ × ℚ :=
  (11 / 20, 284090057 / 2000000000)

/-- The remaining nodes of the Gaussian-minus-17/20-Gamma resolvent combination.
Derive both tails from their source coefficient lists so later edits stay synchronized. -/
private def gaussianGammaDifferenceTail : List (ℚ × ℚ) :=
  gaussianResolventCoefficients.tail ++
    AnalyticNumberTheory.Gamma.gammaResolventCoefficients.tail.map
      (fun ab ↦ (ab.1, -(17 / 20) * ab.2))

/-- All nodes of the Gaussian-minus-17/20-Gamma resolvent combination. -/
private def gaussianGammaDifferenceCoefficients : List (ℚ × ℚ) :=
  gaussianGammaDifferenceHead :: gaussianGammaDifferenceTail

/-- The exact rational reflected moment of the combined Gaussian and Gamma coefficients. -/
private def gaussianGammaDifferenceMoment (n : ℕ) : ℚ :=
  (gaussianGammaDifferenceCoefficients.map (fun ab ↦ ab.2 * ((7 : ℚ) - ab.1) ^ n)).sum

/-- Casting a list of rational node terms to reals commutes with its finite sum.
Input: a finite list of Gaussian/Gamma resolvent nodes and a moment order.
Claim: the real reflected moment is the cast of its exact rational counterpart.
Proof: induct on the list and cast each term with exact ring-hom identities.
Role: transfer the finite rational moment checks to the real exponential certificate. -/
theorem list_real_sum_eq_cast_rat_sum (l : List (ℚ × ℚ)) (n : ℕ) :
    (l.map (fun ab ↦ (ab.2 : ℝ) * (7 - (ab.1 : ℝ)) ^ n)).sum =
      ((l.map (fun ab ↦ ab.2 * ((7 : ℚ) - ab.1) ^ n)).sum : ℝ) := by
  induction l with
  | nil => norm_num only [List.map_nil, List.sum_nil, Rat.cast_zero]
  | cons ab l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    have hterm : (ab.2 : ℝ) * (7 - (ab.1 : ℝ)) ^ n = ((ab.2 * ((7 : ℚ) - ab.1) ^ n : ℚ) : ℝ) := by
      norm_num only [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat]
    rw [hterm, ih]

/-- Integer node and coefficient numerators over 200 and 2000000000. -/
private def differenceTicks : List (ℤ × ℤ) :=
  [(110, 284090057), (139, 476978020), (175, -3420470740), (220, 17989882600), (277, -41517919060),
    (350, 81475155060), (441, -116052806080), (555, 97714836900), (700, -48772917900),
    (882, 14907570580), (1111, -2644728480), (1400, 214900900), (130, 0), (160, -286385043),
    (200, -889609864), (260, 0), (340, -2457328716), (460, 3515093349), (640, 179551790),
    (900, -850483446), (1400, 141294225)]

/-- The tick representation agrees with the combined analytic coefficients. -/
private theorem difference_ticks_eq :
    differenceTicks.map (fun r ↦ ((r.1 : ℚ) / 200, (r.2 : ℚ) / 2000000000)) =
      gaussianGammaDifferenceCoefficients := by
  decide +kernel

/-- Decode the integer moment by the common scale, without per-term rational reduction. -/
private theorem difference_moment_decode (rows : List (ℤ × ℤ)) (n : ℕ) :
    ((rows.map fun r ↦ (r.2 : ℚ) / 2000000000 * (7 - (r.1 : ℚ) / 200) ^ n).sum) =
      (((rows.map fun r ↦ r.2 * (1400 - r.1) ^ n).sum : ℤ) : ℚ) / (2000000000 * 200 ^ n) := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_div]
  | cons r rs
    ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub,
      Int.cast_ofNat, add_div, ih]
    congr 1
    rw [show (7 : ℚ) - (r.1 : ℚ) / 200 = (1400 - (r.1 : ℚ)) / 200 by ring, div_pow,
      div_mul_div_comm]

/-- Integer sign checks for the first 64 reflected moments. -/
private theorem difference_ticks_nonneg :
    ∀ n ∈ Finset.range 64, 0 ≤ (differenceTicks.map fun r ↦ r.2 * (1400 - r.1) ^ n).sum := by
  decide +kernel

/-- The first 64 reflected moments are nonnegative by the checked integer signs. -/
private theorem gaussianGammaDifference_small_moments :
    ∀ n ∈ Finset.range 64, 0 ≤ gaussianGammaDifferenceMoment n := by
  intro n hn
  rw [gaussianGammaDifferenceMoment, ← difference_ticks_eq, List.map_map]
  change 0 ≤ ((differenceTicks.map fun r ↦ (r.2 : ℚ) / 2000000000 * (7 - (r.1 : ℚ) / 200) ^ n).sum)
  rw [difference_moment_decode]
  exact
    div_nonneg ((Int.cast_nonneg_iff (R := ℚ)).mpr (difference_ticks_nonneg n hn))
      (mul_nonneg (by norm_num only) (pow_nonneg (by norm_num only) _))

/-- Every reflected tail scale lies between zero and the leading reflected scale. -/
private theorem gaussianGammaDifference_tail_range :
    gaussianGammaDifferenceTail.Forall
      (fun ab ↦ (0 : ℚ) ≤ 7 - ab.1 ∧ 7 - ab.1 ≤ 7 - gaussianGammaDifferenceHead.1) := by
  decide +kernel

/-- At degree 64 the positive leading coefficient dominates all negative tail terms. -/
private theorem gaussianGammaDifference_anchor_dominates :
    (gaussianGammaDifferenceTail.map (fun ab ↦ max 0 (-(ab.2 : ℝ)) * (7 - (ab.1 : ℝ)) ^ 64)).sum ≤
      (gaussianGammaDifferenceHead.2 : ℝ) * (7 - (gaussianGammaDifferenceHead.1 : ℝ)) ^ 64 := by
  simp only [gaussianGammaDifferenceTail, gaussianResolventCoefficients,
    AnalyticNumberTheory.Gamma.gammaResolventCoefficients, List.tail_cons]
  norm_num only [gaussianGammaDifferenceHead, List.map_cons, List.map_nil, List.map_append,
    List.sum_cons, List.sum_nil, List.sum_append, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg,
    Rat.cast_mul, Rat.cast_sub, max_def, ite_true, ite_false]

/-- The rational moment casts to the corresponding real sum.
Input: a natural moment order.
Claim: the combined real moment equals the cast rational moment.
Proof: cast the leading term and use the list-sum cast lemma on the derived tail.
Role: supply the finite-prefix hypotheses for the all-orders positivity theorem. -/
private theorem gaussianGammaDifference_moment_cast (n : ℕ) :
    ((gaussianGammaDifferenceHead :: gaussianGammaDifferenceTail).map
          (fun ab ↦ (ab.2 : ℝ) * (7 - (ab.1 : ℝ)) ^ n)).sum =
      (gaussianGammaDifferenceMoment n : ℝ) := by
  simp only [List.map_cons, List.sum_cons]
  have hhead :
    (gaussianGammaDifferenceHead.2 : ℝ) * (7 - (gaussianGammaDifferenceHead.1 : ℝ)) ^ n =
      ((gaussianGammaDifferenceHead.2 * ((7 : ℚ) - gaussianGammaDifferenceHead.1) ^ n : ℚ) :
        ℝ) := by
    norm_num only [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_ofNat]
  have htail := list_real_sum_eq_cast_rat_sum gaussianGammaDifferenceTail n
  rw [hhead, htail]
  norm_num only [gaussianGammaDifferenceMoment, gaussianGammaDifferenceCoefficients, List.map_cons,
    List.sum_cons, Rat.cast_add]

/-- Every real reflected moment of the combined coefficients is nonnegative.
Proof: the first 64 moments are exact, then the degree-64 anchor controls the tail.
Role: imply positivity of the Gaussian Euler weight minus 17/20 of the Gamma weight. -/
private theorem gaussianGammaDifference_all_moments_nonneg :
    ∀ n : ℕ,
      0 ≤
        (gaussianGammaDifferenceCoefficients.map
            (fun ab ↦ (ab.2 : ℝ) * (7 - (ab.1 : ℝ)) ^ n)).sum := by
  apply
    list_moments_nonneg_of_finite_certificate (N := 64) (a := gaussianGammaDifferenceHead) (l :=
      gaussianGammaDifferenceTail)
  · norm_num only [gaussianGammaDifferenceHead]
  · intro ab hab
    have hq := List.forall_iff_forall_mem.mp gaussianGammaDifference_tail_range ab hab
    exact_mod_cast hq
  · intro n hn
    rw [gaussianGammaDifference_moment_cast]
    exact Rat.cast_nonneg.mpr (gaussianGammaDifference_small_moments n (Finset.mem_range.mpr hn))
  · simpa only [gaussianGammaDifferenceHead] using gaussianGammaDifference_anchor_dominates

/-- The exponential combination of the derived coefficients is the Gaussian sum
minus seventeen twentieths of the Gamma sum. -/
private theorem gaussianGammaDifferenceExpSum_eq_sub (t : ℝ) :
    (gaussianGammaDifferenceCoefficients.map
          (fun ab ↦ (ab.2 : ℝ) * Real.exp ((7 - (ab.1 : ℝ)) * t))).sum =
      (gaussianResolventCoefficients.map
            (fun ab ↦ (ab.2 : ℝ) * Real.exp ((7 - (ab.1 : ℝ)) * t))).sum -
        (17 / 20 : ℝ) *
          (AnalyticNumberTheory.Gamma.gammaResolventCoefficients.map
              (fun ab ↦ (ab.2 : ℝ) * Real.exp ((7 - (ab.1 : ℝ)) * t))).sum := by
  simp only [gaussianGammaDifferenceCoefficients, gaussianGammaDifferenceHead,
    gaussianGammaDifferenceTail, gaussianResolventCoefficients,
    AnalyticNumberTheory.Gamma.gammaResolventCoefficients]
  simp only [List.tail_cons]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_nil,
    List.sum_nil, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_mul]
  ring_nf

/-- The Gamma Euler weight factors into a positive exponential and its reflected
exponential sum, matching the Gaussian factorization. -/
theorem gammaResolventEulerWeight_eq_exp_moments {m : ℝ} (hm : 0 < m) :
    gammaResolventEulerWeight m =
      Real.exp (-(15 / 2 : ℝ) * Real.log m) *
        (AnalyticNumberTheory.Gamma.gammaResolventCoefficients.map
            (fun ab ↦ (ab.2 : ℝ) * Real.exp ((7 - (ab.1 : ℝ)) * Real.log m))).sum := by
  unfold gammaResolventEulerWeight
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ab _
  rw [Real.rpow_def_of_pos hm]
  have he :
    Real.log m * (-(1 / 2 + (ab.1 : ℝ))) =
      -(15 / 2 : ℝ) * Real.log m + (7 - (ab.1 : ℝ)) * Real.log m := by
    ring
  rw [he, Real.exp_add]
  ring

/-- At every real base at least one, the Gaussian Euler weight dominates
seventeen twentieths of the Gamma Euler weight. -/
theorem gaussianGamma_weight_difference_nonneg {m : ℝ} (hm : 1 ≤ m) :
    0 ≤ gaussianResolventEulerWeight m - (17 / 20 : ℝ) * gammaResolventEulerWeight m := by
  rw [gaussianResolventEulerWeight_eq_exp_moments (zero_lt_one.trans_le hm)]
  rw [gammaResolventEulerWeight_eq_exp_moments (zero_lt_one.trans_le hm)]
  let gaussianSum :=
    (gaussianResolventCoefficients.map
        (fun ab ↦ (ab.2 : ℝ) * Real.exp ((7 - (ab.1 : ℝ)) * Real.log m))).sum
  let gammaSum :=
    (AnalyticNumberTheory.Gamma.gammaResolventCoefficients.map
        (fun ab ↦ (ab.2 : ℝ) * Real.exp ((7 - (ab.1 : ℝ)) * Real.log m))).sum
  have hfactor :
    Real.exp (-(15 / 2 : ℝ) * Real.log m) * gaussianSum -
        (17 / 20 : ℝ) * (Real.exp (-(15 / 2 : ℝ) * Real.log m) * gammaSum) =
      Real.exp (-(15 / 2 : ℝ) * Real.log m) * (gaussianSum - (17 / 20 : ℝ) * gammaSum) := by
    ring
  rw [hfactor, ← gaussianGammaDifferenceExpSum_eq_sub]
  have hsum :=
    list_exp_nonneg_of_moments gaussianGammaDifferenceCoefficients (fun ab ↦ (ab.2 : ℝ))
      (fun ab ↦ 7 - (ab.1 : ℝ)) gaussianGammaDifference_all_moments_nonneg (Real.log_nonneg hm)
  exact mul_nonneg (Real.exp_pos _).le hsum

end PseudoPrime.Analysis
