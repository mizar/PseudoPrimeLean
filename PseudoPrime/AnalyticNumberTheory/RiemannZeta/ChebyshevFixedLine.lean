/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSmooth
public import PseudoPrime.Analysis.AngularFourier
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevLinearBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Chebyshev signal to the right of one -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At any real b above one, the damped Chebyshev signal is integrable
without RH. At zero Fourier frequency the exponential factor is one.
Take real parts on the positive half-line and restore the endpoint. -/
theorem psiSignal_integrable_one_lt {b : ℝ} (hb : 1 < b) :
    MeasureTheory.Integrable (psiSignal b) := by
  have h : MeasureTheory.IntegrableOn (psiDamped b) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      RCLike.re_to_complex, Complex.ofReal_re] using (psi_damped_fourier_one_lt hb 0).1.re
  exact (h.integrable_indicator measurableSet_Ici).ofReal

/-- The angular transform of the Chebyshev signal on b > 1 equals the
pole-subtracted zeta expression at every real t. Move the cutoff to
the integration domain and use the half-line formula. -/
theorem angular_psiSignal_one_lt {b : ℝ} (hb : 1 < b) (t : ℝ) :
    Analysis.angularFourier (psiSignal b) t = psiZetaLine b t := by
  have he :
    (fun y => psiSignal b y * Analysis.angularPhase y t) =
      (Set.Ici (0 : ℝ)).indicator
        (fun y => (psiDamped b y : ℂ) * Complex.exp ((-(t * y) : ℝ) * Complex.I)) := by
    funext y
    by_cases hy : 0 ≤ y
    · rw [psiSignal, psiProfile, Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        Analysis.angularPhase_comm, Analysis.angularPhase]
    · rw [psiSignal, psiProfile, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
        Complex.ofReal_zero, zero_mul]
  rw [Analysis.angularFourier, he, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact (psi_damped_fourier_one_lt hb t).2

/-- For any real b and y, the damped Chebyshev error has absolute value
at most exp((1−b)y). Combine nonnegativity of psi with its unconditional
linear bound, then multiply by the real exponential. -/
theorem abs_psiDamped_le_exp (b y : ℝ) : |psiDamped b y| ≤ Real.exp ((1 - b) * y) := by
  have hp := Real.exp_pos y
  have he : |Chebyshev.psi (Real.exp y) - Real.exp y| ≤ Real.exp y :=
    abs_le.mpr
      ⟨by linarith only [Chebyshev.psi_nonneg (Real.exp y)], by
        linarith only [Arithmetic.psi_le_111 hp.le, hp]⟩
  rw [psiDamped, abs_mul, abs_of_pos (Real.exp_pos _), show (1 - b) * y = y + -(b * y) by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

/-- The squared norm of the Chebyshev signal is bounded by the
exponential of 2(1−b)y cut off below zero. The indicator includes
the endpoint and is the same one as in the signal definition. -/
theorem psiSignal_sq_majorant (b y : ℝ) :
    ‖psiSignal b y‖ ^ 2 ≤ (Set.Ici (0 : ℝ)).indicator (fun v => Real.exp (2 * (1 - b) * v)) y := by
  by_cases hy : 0 ≤ y
  · rw [psiSignal, psiProfile, Set.indicator_of_mem hy, Set.indicator_of_mem hy, Complex.norm_real,
      Real.norm_eq_abs, show 2 * (1 - b) * y = (1 - b) * y + (1 - b) * y by ring, Real.exp_add, ←
      sq]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_psiDamped_le_exp b y) 2
  · rw [psiSignal, psiProfile, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
      Complex.ofReal_zero, norm_zero, sq, zero_mul]

/-- For b > 1 the Chebyshev signal belongs to L² and has squared norm
at most 1/(2(b−1)). Integrate the exponential majorant on the positive
half-line. This controls the fixed-line correlation at every shift. -/
theorem psiSignal_l2_one_lt {b : ℝ} (hb : 1 < b) :
    MeasureTheory.MemLp (psiSignal b) 2 ∧ (∫ y, ‖psiSignal b y‖ ^ 2) ≤ 1 / (2 * (b - 1)) := by
  have hneg : 2 * (1 - b) < 0 := by linarith only [hb]
  have hi : MeasureTheory.IntegrableOn (fun y => Real.exp (2 * (1 - b) * y)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi hneg 0
  have hd := hi.integrable_indicator measurableSet_Ici
  have hm := (psiSignal_integrable_one_lt hb).aestronglyMeasurable
  have hs : MeasureTheory.Integrable (fun y => ‖psiSignal b y‖ ^ 2) :=
    hd.mono' (hm.norm.pow 2)
      (Filter.Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖psiSignal b y‖)] using
          psiSignal_sq_majorant b y)
  refine
    ⟨(MeasureTheory.memLp_two_iff_integrable_sq_norm hm).mpr hs,
      (MeasureTheory.integral_mono hs hd (psiSignal_sq_majorant b)).trans ?_⟩
  rw [MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero,
    show 2 * (1 - b) = -(2 * (b - 1)) by ring, neg_div_neg_eq]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
