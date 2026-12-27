/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevCovariance
public import PseudoPrime.Analysis.ExponentialRayPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Chebyshev profile and its square on exponential rays -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For b > 1 the real profile is integrable on the full line.
Take real parts of the integrable complex signal to obtain an
integrable majorant for each exponentially weighted translate. -/
theorem psiProfile_integrable_one_lt {b : ℝ} (hb : 1 < b) :
    MeasureTheory.Integrable (psiProfile b) := by
  simpa only [psiSignal, RCLike.re_to_complex, Complex.ofReal_re] using
    (psiSignal_integrable_one_lt hb).re

/-- For b > 1 the square of the real profile is integrable. Use
the L² bound for the complex signal. This is the input for the
second moment and the construction of the covariance transform. -/
theorem psiProfile_sq_integrable {b : ℝ} (hb : 1 < b) :
    MeasureTheory.Integrable (fun y => psiProfile b y ^ 2) := by
  have hm := (psiSignal_integrable_one_lt hb).aestronglyMeasurable
  simpa only [psiSignal, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hm).mp (psiSignal_l2_one_lt hb).1

/-- The absolute value of the profile never exceeds one on b > 1.
On the positive side use exponential decay, and on the negative
side the profile vanishes. This avoids a fourth moment estimate. -/
theorem abs_psiProfile_le_one {b : ℝ} (hb : 1 < b) (y : ℝ) : |psiProfile b y| ≤ 1 := by
  by_cases hy : 0 ≤ y
  · rw [psiProfile, Set.indicator_of_mem hy]
    exact
      (abs_psiDamped_le_exp b y).trans
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le) hy))
  · rw [psiProfile, Set.indicator_of_notMem hy, abs_zero]
    exact zero_le_one

/-- For b > 1 the square of the profile, embedded in ℂ, is in L².
Its norm is bounded by that of the original signal. This permits
a second use of Plancherel without any zero hypothesis. -/
theorem psiProfile_sq_memLp {b : ℝ} (hb : 1 < b) :
    MeasureTheory.MemLp (fun y => ((psiProfile b y ^ 2 : ℝ) : ℂ)) 2 := by
  apply (psiSignal_l2_one_lt hb).1.mono (psiProfile_sq_integrable hb).ofReal.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [psiSignal, Complex.norm_real, Real.norm_eq_abs, sq, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_psiProfile_le_one hb y)

/-- The covariance at any frequency h equals the Fourier transform
of the real square viewed in ℂ. Replace the squared norm by the
real square before computing one-sided moments. -/
theorem angular_psiProfile_sq {b : ℝ} (hb : 1 < b) (h : ℝ) :
    Analysis.angularFourier (fun y => ((psiProfile b y ^ 2 : ℝ) : ℂ)) h = psiCovariance b h := by
  rw [psiCovariance_eq_fourier hb]
  simp only [psiSignal, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For b > 1, a sign d and r > 0 both frequency integrals converge
absolutely at every center L. Apply the ray pairing to the signal
and to its square with the same kernel. -/
theorem psi_ray_integrable {b r d : ℝ} (hb : 1 < b) (hr : 0 < r) (hd : d = 1 ∨ d = -1) (L : ℝ) :
    MeasureTheory.Integrable
        (fun t => psiZetaLine b t * starRingEnd ℂ (Analysis.expRayFactor r d L t)) ∧
      MeasureTheory.Integrable
        (fun t => psiCovariance b t * starRingEnd ℂ (Analysis.expRayFactor r d L t)) := by
  exact
    ⟨Analysis.integrable_ray_pair (psiSignal_integrable_one_lt hb) (psiSignal_l2_one_lt hb).1
        (angular_psiSignal_one_lt hb) hr hd L,
      Analysis.integrable_ray_pair (psiProfile_sq_integrable hb).ofReal (psiProfile_sq_memLp hb)
        (angular_psiProfile_sq hb) hr hd L⟩

/-- On b > 1 the rational integral of the zeta expression equals
the first moment of the shifted profile, for all positive decay
rates and both ray directions. Apply the real ray identity. -/
theorem rayValue_psiZetaLine {b r d : ℝ} (hb : 1 < b) (hr : 0 < r) (hd : d = 1 ∨ d = -1) (L : ℝ) :
    Analysis.rayValue r d L (psiZetaLine b) =
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (-r * v) * psiProfile b (L + d * v) := by
  exact
    Analysis.rayValue_eq (f := psiProfile b) (psiSignal_integrable_one_lt hb)
      (psiSignal_l2_one_lt hb).1 (angular_psiSignal_one_lt hb) hr hd L

/-- On b > 1 the rational integral of the fixed-line covariance equals
the second moment of the shifted profile for r > 0 and d = ±1. Apply
the real ray identity to the square with its L² bound. -/
theorem rayValue_psiCovariance {b r d : ℝ} (hb : 1 < b) (hr : 0 < r) (hd : d = 1 ∨ d = -1) (L : ℝ) :
    Analysis.rayValue r d L (psiCovariance b) =
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (-r * v) * psiProfile b (L + d * v) ^ 2 := by
  exact
    Analysis.rayValue_eq (f := fun y => psiProfile b y ^ 2) (psiProfile_sq_integrable hb).ofReal
      (psiProfile_sq_memLp hb) (angular_psiProfile_sq hb) hr hd L

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
