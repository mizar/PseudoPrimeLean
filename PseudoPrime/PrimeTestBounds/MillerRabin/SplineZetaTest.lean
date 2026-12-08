/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineJump
public import PseudoPrime.AnalyticNumberTheory.General.FourierExplicitWeights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The even test function for the spline zeta comparison -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Reflect the translated continuous spline part to obtain the even
real-space test function at logarithmic cutoff `S`. -/
noncomputable def splineZetaTest (S y : ℝ) : ℝ :=
  fixedSplineContinuousPart (S - |y|)

/-- The zeta test is continuous, including at the reflection point and at
the two arguments corresponding to the removed jump. -/
theorem continuous_spline_zeta_test (S : ℝ) : Continuous (splineZetaTest S) :=
  continuous_fixed_spline_part.comp (continuous_const.sub continuous_abs)

/-- The zeta test is even by construction. -/
theorem spline_zeta_test_even (S : ℝ) : Function.Even (splineZetaTest S) := by
  intro y
  rw [splineZetaTest, splineZetaTest, abs_neg]

/-- The support of the zeta test is bounded by the translation of the
left support endpoint of the continuous spline part. -/
theorem compact_support_spline_zeta_test (S : ℝ) : HasCompactSupport (splineZetaTest S) := by
  apply HasCompactSupport.intro (K := Set.Icc (-(S + 7)) (S + 7)) isCompact_Icc
  intro y hy
  have h : S + 7 < |y| := lt_of_not_ge fun h ↦ hy (abs_le.mp h)
  exact fixed_spline_part_zero_left (by linarith only [h])

/-- At a positive integer the even reflection leaves the logarithmic
prime-sum argument unchanged. -/
theorem spline_zeta_test_nat_log (S : ℝ) {m : ℕ} (hm : 0 < m) :
    splineZetaTest S (Real.log m) = fixedSplineContinuousPart (S - Real.log m) := by
  rw [splineZetaTest, abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hm))]

/-- The prime-power sum of the reflected test is finite, with an explicit
upper endpoint obtained from the support. The zero index has zero Mangoldt weight. -/
theorem spline_zeta_tsum_eq_sum (S : ℝ) :
    (∑' m : ℕ, (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * splineZetaTest S (Real.log m)) =
      ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (S + 7)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * splineZetaTest S (Real.log m) := by
  apply tsum_eq_sum
  intro m hm
  by_cases hz : m = 0
  · subst m
    rw [ArithmeticFunction.map_zero, zero_div, zero_mul]
  · have hpos := Nat.pos_of_ne_zero hz
    have hgt : ⌊Real.exp (S + 7)⌋₊ < m :=
      lt_of_not_ge (fun hle ↦ hm (Finset.mem_Ioc.mpr ⟨hpos, hle⟩))
    have hx : Real.exp (S + 7) < (m : ℝ) := (Nat.floor_lt' hz).mp hgt
    have hlog := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hpos)).mpr hx
    rw [spline_zeta_test_nat_log S hpos, fixed_spline_part_zero_left (by linarith only [hlog]),
      mul_zero]

/-- A larger positive-index set gives the same arithmetic sum once it
contains the support cutoff. This permits sharing a cutoff with the trace sum. -/
theorem spline_zeta_tsum_of_cover (S : ℝ) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (hcover : Finset.Ioc 0 ⌊Real.exp (S + 7)⌋₊ ⊆ M) :
    (∑' m : ℕ, (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * splineZetaTest S (Real.log m)) =
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * splineZetaTest S (Real.log m) := by
  rw [spline_zeta_tsum_eq_sum]
  apply Finset.sum_subset hcover
  intro m hm hn
  have hpos := hM m hm
  have hx : Real.exp (S + 7) < (m : ℝ) :=
    (Nat.floor_lt' hpos.ne').mp (lt_of_not_ge (fun hle ↦ hn (Finset.mem_Ioc.mpr ⟨hpos, hle⟩)))
  have hlog := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hpos)).mpr hx
  rw [spline_zeta_test_nat_log S hpos, fixed_spline_part_zero_left (by linarith only [hlog]),
    mul_zero]

/-- A lower bound for the continuous zeta test gives a lower bound for
the envelope sum. Restoring the removed jump isolates the Chebyshev
error at the cutoff. The same identity applies at finite and tail cutoffs. -/
theorem spline_envelope_sum_lower_of_zeta {X E : ℝ} (hX : 0 < X) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 0 < m) (hcover : Finset.Ioc 0 ⌊Real.exp (Real.log X + 7)⌋₊ ⊆ M)
    (hZ :
      (fixedSplineMass - fixedSplineJump) * Real.sqrt X - E ≤
        ∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            splineZetaTest (Real.log X) (Real.log m)) :
    fixedSplineMass * Real.sqrt X + fixedSplineJump * ((Chebyshev.psi X - X) / Real.sqrt X) - E ≤
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          fixedSplineEnvelope (Real.log X - Real.log m) := by
  have hcut : X ≤ Real.exp (Real.log X + 7) :=
    (Real.exp_log hX).symm.le.trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num only : (0 : ℝ) ≤ 7)))
  have hcover' := (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hcut)).trans hcover
  have hroot : X / Real.sqrt X = Real.sqrt X :=
    (div_eq_iff (Real.sqrt_pos.2 hX).ne').2 (Real.mul_self_sqrt hX.le).symm
  rw [spline_zeta_tsum_of_cover (Real.log X) M hM hcover] at hZ
  have htest :
    (∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          splineZetaTest (Real.log X) (Real.log m)) =
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          fixedSplineContinuousPart (Real.log X - Real.log m) :=
    Finset.sum_congr rfl (fun m hm ↦ by rw [spline_zeta_test_nat_log _ (hM m hm)])
  rw [htest] at hZ
  rw [fixed_spline_prime_sum_split hX M hM hcover', sub_div, hroot]
  calc
    _ =
        ((fixedSplineMass - fixedSplineJump) * Real.sqrt X - E) +
          fixedSplineJump * (Chebyshev.psi X / Real.sqrt X) :=
      by ring
    _ ≤ _ := add_le_add hZ le_rfl

/-- Reflection and translation identify the integral on the positive
half-line with the integral below the translation parameter. -/
private theorem spline_reflect_Ioi (S : ℝ) (f : ℝ → ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), f (S - y)) = ∫ u in Set.Iio S, f u := by
  have he : (fun y : ℝ ↦ S - y) ⁻¹' Set.Iio S = Set.Ioi 0 := by
    ext y
    change S - y < S ↔ 0 < y
    exact sub_lt_self_iff S
  have hpres := MeasureTheory.volume.measurePreserving_sub_left S
  have hemb : MeasurableEmbedding (fun y : ℝ ↦ S - y) := (Homeomorph.subLeft S).measurableEmbedding
  have h := hpres.setIntegral_preimage_emb hemb f (Set.Iio S)
  rwa [he] at h

/-- The surviving Laplace mass above `S ≥ 51` consists entirely of the
removed exponential, so the truncation error is exact. -/
theorem spline_continuous_mass_tail {S : ℝ} (hS : 51 ≤ S) :
    (∫ u in Set.Ioi S, Real.exp (-u / 2) * fixedSplineContinuousPart u) =
      -fixedSplineJump * Real.exp (-S) := by
  have he :
    (∫ u in Set.Ioi S, Real.exp (-u / 2) * fixedSplineContinuousPart u) =
      ∫ u in Set.Ioi S, -fixedSplineJump * Real.exp (-u) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change Real.exp (-u / 2) * fixedSplineContinuousPart u = -fixedSplineJump * Real.exp (-u)
    rw [fixed_spline_part_exp_right (hS.trans_lt hu), mul_neg, mul_left_comm, ← Real.exp_add,
      show -u / 2 + -u / 2 = -u by ring, neg_mul]
  rw [he, MeasureTheory.integral_const_mul, integral_exp_neg_Ioi]

/-- For any cutoff, the positive exponential pole integral equals the
weighted mass below that cutoff, multiplied by the cutoff square root.
The upper-tail integral therefore measures the discarded mass. -/
theorem spline_zeta_positive_pole_truncated (S : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), splineZetaTest S y * Real.exp (y / 2)) =
      Real.exp (S / 2) *
        (fixedSplineMass - fixedSplineJump -
          ∫ u in Set.Ioi S, Real.exp (-u / 2) * fixedSplineContinuousPart u) := by
  let f (u : ℝ) := Real.exp (-u / 2) * fixedSplineContinuousPart u
  have he :
    (∫ y in Set.Ioi (0 : ℝ), splineZetaTest S y * Real.exp (y / 2)) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (S / 2) * f (S - y) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change splineZetaTest S y * Real.exp (y / 2) = Real.exp (S / 2) * f (S - y)
    rw [splineZetaTest, abs_of_pos hy]
    dsimp only [f]
    rw [← mul_assoc, ← Real.exp_add, show S / 2 + -(S - y) / 2 = y / 2 by ring, mul_comm]
  rw [he, MeasureTheory.integral_const_mul, spline_reflect_Ioi]
  have hsplit :=
    MeasureTheory.integral_add_compl (s := Set.Iio S) measurableSet_Iio
      weighted_fixed_spline_part_integrable
  rw [Set.compl_Iio, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici,
    fixed_spline_continuous_mass] at hsplit
  rw [eq_sub_of_add_eq hsplit]

/-- The positive exponential pole integral on the positive half-line
equals the full weighted mass times the cutoff square root, plus the
explicit correction for the truncated negative exponential. -/
theorem spline_zeta_positive_pole {S : ℝ} (hS : 51 ≤ S) :
    (∫ y in Set.Ioi (0 : ℝ), splineZetaTest S y * Real.exp (y / 2)) =
      Real.exp (S / 2) * (fixedSplineMass - fixedSplineJump) +
        fixedSplineJump * Real.exp (-S / 2) := by
  rw [spline_zeta_positive_pole_truncated, spline_continuous_mass_tail hS, neg_mul, sub_neg_eq_add,
    mul_add, mul_left_comm (Real.exp (S / 2)), ← Real.exp_add, show S / 2 + -S = -S / 2 by ring]

/-- At the zeta pole frequency, an even continuous test of compact support
has Fourier–Laplace value given by its two half-line exponential integrals. -/
theorem even_compact_fourier_pole (G : ℝ → ℝ) (hG : Continuous G) (hcompact : HasCompactSupport G)
    (heven : Function.Even G) :
    AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (G y : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      (((∫ y in Set.Ioi (0 : ℝ), G y * Real.exp (y / 2)) +
            ∫ y in Set.Ioi (0 : ℝ), G y * Real.exp (-y / 2) :
          ℝ) :
        ℂ) := by
  let f (y : ℝ) := G y * Real.exp (y / 2)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he :
    AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (G y : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      ((∫ y : ℝ, f y : ℝ) : ℂ) := by
    rw [AnalyticNumberTheory.General.fourierLaplace, ← integral_complex_ofReal]
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    have hexp :
      -(2 * Real.pi : ℂ) * Complex.I * (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) * y =
        ((y / 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
      have h₁ : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num only) hpi
      apply (eq_div_iff (show (2 : ℂ) ≠ 0 by norm_num only)).2
      rw [div_eq_mul_inv, one_mul]
      calc
        _ = -(Complex.I * Complex.I) * (4 * (Real.pi : ℂ) * (4 * (Real.pi : ℂ))⁻¹) * y := by ring
        _ = _ := by rw [Complex.I_mul_I, neg_neg, mul_inv_cancel₀ h₁, one_mul, one_mul]
    change
      Complex.exp
            (-(2 * Real.pi : ℂ) * Complex.I * (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) * y) *
          _ =
        (f y : ℂ)
    rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm (Real.exp (y / 2))]
  rw [he]
  congr 1
  have hf : MeasureTheory.Integrable f :=
    ((hG).mul
          (Real.continuous_exp.comp (continuous_id.div_const 2))).integrable_of_hasCompactSupport
      (hcompact).mul_right
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
  have hneg := integral_comp_neg_Ioi 0 f
  rw [neg_zero] at hneg
  rw [Set.compl_Ioi, ← hneg] at hsplit
  have hreflect : (fun y : ℝ ↦ f (-y)) = (fun y ↦ G y * Real.exp (-y / 2)) := by
    funext y
    dsimp only [f]
    rw [heven]
  rw [hreflect] at hsplit
  exact hsplit.symm

/-- At any cutoff the pole transform is the truncated weighted mass
times the cutoff square root, together with the negative exponential
integral used in the signed zeta comparison. -/
theorem spline_zeta_fourier_pole_truncated (S : ℝ) :
    AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (splineZetaTest S y : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      ((Real.exp (S / 2) *
              (fixedSplineMass - fixedSplineJump -
                ∫ u in Set.Ioi S, Real.exp (-u / 2) * fixedSplineContinuousPart u) +
            ∫ y in Set.Ioi (0 : ℝ), splineZetaTest S y * Real.exp (-y / 2) :
          ℝ) :
        ℂ) := by
  rw [even_compact_fourier_pole _ (continuous_spline_zeta_test S)
      (compact_support_spline_zeta_test S) (spline_zeta_test_even S),
    spline_zeta_positive_pole_truncated]

/-- At the imaginary pole frequency the Fourier-Laplace transform is real.
The positive exponential contributes the full weighted mass and its exact
truncation correction, while the negative exponential is a half-line integral. -/
theorem spline_zeta_fourier_pole {S : ℝ} (hS : 51 ≤ S) :
    AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (splineZetaTest S y : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      ((Real.exp (S / 2) * (fixedSplineMass - fixedSplineJump) +
            fixedSplineJump * Real.exp (-S / 2) +
            ∫ y in Set.Ioi (0 : ℝ), splineZetaTest S y * Real.exp (-y / 2) :
          ℝ) :
        ℂ) := by
  rw [even_compact_fourier_pole _ (continuous_spline_zeta_test S)
      (compact_support_spline_zeta_test S) (spline_zeta_test_even S),
    spline_zeta_positive_pole hS]

end PseudoPrime.PrimeTestBounds.MillerRabin
