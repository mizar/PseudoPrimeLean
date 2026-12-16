/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GaussianResolventCertificate
public import PseudoPrime.Analysis.GaussianGammaNormCurvature
public import PseudoPrime.Analysis.GaussianGammaTail

/-! # Gaussian resolvent domination outside the compact interval

An exact shifted polynomial with positive coefficients certifies the rational tail.
The existing Gamma decay bound also bounds the Gaussian-weighted norm.
-/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Product of the twelve shifted resolvent denominators at t²=256+v.
Every factor is positive for nonnegative v, so clearing the product preserves inequalities. -/
private noncomputable def gaussianResolventTailDenominator (v : ℝ) : ℝ :=
  (v + 102521 / 400) * (v + 10259321 / 40000) * (v + 16433 / 64) * (v + 25721 / 100) *
    (v + 10316729 / 40000) *
    (v + 4145 / 16) *
    (v + 10434481 / 40000) *
    (v + 421921 / 1600) *
    (v + 1073 / 4) *
    (v + 2754481 / 10000) *
    (v + 11474321 / 40000) *
    (v + 305 / 1)

/-- The exact degree-twelve numerator of D(v)((1+t²)g(t)-1/40000).
All thirteen coefficients are positive. This supplies a rational certificate for the tail. -/
private noncomputable def gaussianResolventTailPolynomial (v : ℝ) : ℝ :=
  (1998617669171507888874919180336867095990154524078044107764734244413 /
        134217728000000000000000000000000000000000 :
      ℝ) +
    (432186366581654434375454602737718421546978608713816869591846304963 /
          671088640000000000000000000000000000000000 :
        ℝ) *
      v ^ 1 +
    (4248756185499098801899622151782252793922205201114169770594686437 /
          335544320000000000000000000000000000000000 :
        ℝ) *
      v ^ 2 +
    (12557723054924054770437242944157895567609850884128385813868511 /
          83886080000000000000000000000000000000000 :
        ℝ) *
      v ^ 3 +
    (3109891796052139624765726392263563185277302079883424018729 /
          2621440000000000000000000000000000000000 :
        ℝ) *
      v ^ 4 +
    (435982960488347345000979301067937864937790188270665933 /
          65536000000000000000000000000000000000 :
        ℝ) *
      v ^ 5 +
    (1112997222155697512288267785424491457229991661121 / 40960000000000000000000000000000000 : ℝ) *
      v ^ 6 +
    (16790673621554651515496450417567568836044269 / 204800000000000000000000000000000 : ℝ) * v ^ 7 +
    (4688838751140660044950002774784015257 / 25600000000000000000000000000 : ℝ) * v ^ 8 +
    (95814932381095720479289323409 / 320000000000000000000000 : ℝ) * v ^ 9 +
    (2760370183523241460437 / 8000000000000000000 : ℝ) * v ^ 10 +
    (101852613980517 / 400000000000000 : ℝ) * v ^ 11 +
    (913349 / 10000000000 : ℝ) * v ^ 12

/-- For nonnegative v and t²=256+v, clearing denominators gives the stated
shifted polynomial. Rational normalization and a ring identity certify all coefficients. -/
private theorem gaussianResolvent_tail_identity (t v : ℝ) (ht : t ^ 2 = 256 + v) (hv : 0 ≤ v) :
    gaussianResolventTailDenominator v * ((1 + t ^ 2) * gaussianResolventMajorant t - 1 / 40000) =
      gaussianResolventTailPolynomial v := by
  have hD :
    gaussianResolventTailDenominator v =
      (gaussianResolventCoefficients.map (fun ab => (ab.1 : ℝ) ^ 2 + (256 + v))).prod := by
    simp only [gaussianResolventTailDenominator, gaussianResolventCoefficients, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]
    norm_num only
    ring
  rw [hD, ht, mul_sub, mul_left_comm _ (1 + (256 + v))]
  simp only [gaussianResolventMajorant, gaussianResolventCoefficients, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, ht]
  norm_num only
  have step (q : ℝ) (hq : 0 < q) (p a b s : ℝ) :
    ((q + (256 + v)) * p) * (a * (b / (q + (256 + v))) + s) =
      p * (a * b) + (q + (256 + v)) * (p * s) := by
    have hd := add_pos hq (add_pos_of_pos_of_nonneg (by norm_num only : (0 : ℝ) < 256) hv)
    rw [mul_add, mul_comm _ p, mul_assoc p, mul_left_comm _ a, mul_div_cancel₀ _ hd.ne',
      mul_comm p (q + _), mul_assoc]
  rw [step, step, step, step, step, step, step, step, step, step, step, step]
  · unfold gaussianResolventTailPolynomial
    ring
  all_goals norm_num only

/-- For nonnegative v, all twelve shifted factors are positive.
Their product therefore permits cancellation in the tail comparison. -/
private theorem gaussianResolvent_tail_denominator_pos {v : ℝ} (hv : 0 ≤ v) :
    0 < gaussianResolventTailDenominator v := by
  dsimp only [gaussianResolventTailDenominator]
  repeat' apply mul_pos
  all_goals exact add_pos_of_nonneg_of_pos hv (by norm_num only)

/-- For nonnegative v, the shifted polynomial is positive. Its constant term
is positive and each remaining coefficient-times-power term is nonnegative. -/
private theorem gaussianResolvent_tail_polynomial_pos {v : ℝ} (hv : 0 ≤ v) :
    0 < gaussianResolventTailPolynomial v := by
  dsimp only [gaussianResolventTailPolynomial]
  repeat' apply add_pos_of_pos_of_nonneg
  · norm_num only
  all_goals exact mul_nonneg (by norm_num only) (pow_nonneg hv _)

/-- For t²≥256, the scaled rational majorant exceeds 1/40000.
Use the exact shifted polynomial and positive denominator to supply the tail lower bound. -/
theorem gaussianResolvent_scaled_gt_of_sq_ge_256 {t : ℝ} (ht : 256 ≤ t ^ 2) :
    (1 / 40000 : ℝ) < (1 + t ^ 2) * gaussianResolventMajorant t := by
  have hv : 0 ≤ t ^ 2 - 256 := sub_nonneg.mpr ht
  have he := gaussianResolvent_tail_identity t (t ^ 2 - 256) (by ring) hv
  have hd := gaussianResolvent_tail_denominator_pos hv
  have hp := gaussianResolvent_tail_polynomial_pos hv
  have hm : 0 < (1 + t ^ 2) * gaussianResolventMajorant t - 1 / 40000 :=
    (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hp)
  exact sub_pos.mp hm

/-- For |t|≥16, the rational majorant strictly dominates the actual Gaussian
kernel norm. Compare their scaled bounds and cancel the positive factor 1+t². -/
theorem norm_gaussianGamma_lt_resolvent_of_abs_ge_16 {t : ℝ} (ht : 16 ≤ |t|) :
    ‖gaussianGammaFunction (Complex.I * (t : ℂ))‖ < gaussianResolventMajorant t := by
  have hs : (256 : ℝ) ≤ t ^ 2 := by nlinarith only [ht, sq_abs t]
  have h :=
    (scaled_gaussianGamma_lt_of_abs_ge_16 ht).trans (gaussianResolvent_scaled_gt_of_sq_ge_256 hs)
  exact (mul_lt_mul_iff_right₀ (by nlinarith only [sq_nonneg t] : 0 < 1 + t ^ 2)).mp h

/-- A domination certificate on |t|≤16 extends to every real height.
The proved rational and analytic tail covers the complementary interval.
This transfers the remaining compact certificate to the global zero-mass input. -/
theorem norm_gaussianGamma_le_resolvent_of_compact
    (h :
      ∀ t : ℝ,
        |t| ≤ 16 → ‖gaussianGammaFunction (Complex.I * (t : ℂ))‖ ≤ gaussianResolventMajorant t)
    (t : ℝ) : ‖gaussianGammaFunction (Complex.I * (t : ℂ))‖ ≤ gaussianResolventMajorant t := by
  by_cases ht : |t| ≤ 16
  · exact h t ht
  · exact (norm_gaussianGamma_lt_resolvent_of_abs_ge_16 (le_of_not_ge ht)).le

end PseudoPrime.Analysis
