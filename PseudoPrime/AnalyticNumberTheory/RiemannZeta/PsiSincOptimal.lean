/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiOptimalMargin
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiOptimalMargin
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The optimal additive constant in the sinc bound for psi -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The least admissible additive constant in the second psi bound above 101.
At log 223 the two bounds coincide with the left limit of the normalized deficit. -/
@[expose]
noncomputable def psiSincOptimal : ℝ :=
  3 * Real.log (Real.log 223) - 8 * Real.pi * psiOptimalMargin / Real.log 223

/-- At log 223, the sinc bound covers the left limit exactly when its
constant is at least the optimal constant. Clear the positive denominators. -/
theorem psiSincOptimal_le_iff {b : ℝ} :
    psiSincOptimal ≤ b ↔
      (223 - Chebyshev.psi 222) / Real.sqrt 223 ≤ sincLogBound b (Real.log 223) := by
  have ht : 0 < Real.log 223 := Real.log_pos (by norm_num only)
  have hp : 0 < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  unfold psiSincOptimal sincLogBound
  rw [sub_le_comm, le_div_iff₀ ht, le_div_iff₀ hp]
  have he :
    8 * Real.pi * psiOptimalMargin =
      Real.log 223 * (Real.log 223 - Real.log (Real.log 223)) -
        8 * Real.pi * ((223 - Chebyshev.psi 222) / Real.sqrt 223) := by
    unfold psiOptimalMargin leeNosalPsiLog
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  rw [he]
  constructor <;> intro h <;> linarith only [h]

/-- A continuous bound on the final cell before 223 also bounds the left
limit there. On that cell the prime-power sum is constant. -/
private theorem deficit_le_at223 {f : ℝ → ℝ} (hf : ContinuousAt f 223)
    (h : ∀ x : ℝ, 101 ≤ x → |Chebyshev.psi x - x| / Real.sqrt x ≤ f x) :
    (223 - Chebyshev.psi 222) / Real.sqrt 223 ≤ f 223 := by
  have hd : ContinuousAt (fun x : ℝ ↦ (x - Chebyshev.psi 222) / Real.sqrt x) 223 :=
    (continuousAt_id.sub continuousAt_const).div Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.mpr (by norm_num only : (0 : ℝ) < 223)).ne'
  have hl := nhdsWithin_le_nhds (a := (223 : ℝ)) (s := Set.Iio 223)
  apply le_of_tendsto_of_tendsto (hd.tendsto.mono_left hl) (hf.tendsto.mono_left hl)
  apply Filter.Eventually.mono (Ioo_mem_nhdsLT (show (221 : ℝ) < 223 by norm_num only))
  intro x hx
  have he := h x (by linarith only [hx.1])
  rw [psi_flat_223 hx.1.le hx.2, abs_sub_comm,
    abs_of_nonneg (show 0 ≤ x - Chebyshev.psi 222 by linarith only [hx.1, psi222_bounds.2])] at he
  exact he

/-- Every sinc bound on all real x ≥ 101 needs at least this constant,
unconditionally. Apply continuity to the left limit at the jump at 223. -/
theorem psiSincOptimal_le {b : ℝ}
    (h : ∀ x : ℝ, 101 ≤ x → |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound b (Real.log x)) :
    psiSincOptimal ≤ b := by
  have hl := Real.continuousAt_log (show (223 : ℝ) ≠ 0 by norm_num only)
  have ht := hl.log (Real.log_pos (by norm_num only : (1 : ℝ) < 223)).ne'
  apply psiSincOptimal_le_iff.mpr
  exact
    deficit_le_at223
      ((hl.mul ((hl.sub (continuousAt_const.mul ht)).add continuousAt_const)).div_const _) h

/-- Enclose the optimal constant using the existing margin and log bounds.
The lower endpoint suffices for all comparisons to the right of 223. -/
theorem psiSincOptimal_bounds : 4.9238 < psiSincOptimal ∧ psiSincOptimal < 4.924 := by
  have ht : 0 < Real.log 223 := Real.log_pos (by norm_num only)
  have hm : 0 < psiOptimalMargin := by linarith only [psiOptimalMargin_bounds.1]
  have ha := mul_lt_mul_of_pos_right Real.pi_gt_d6 hm
  have hb := mul_lt_mul_of_pos_right Real.pi_lt_d6 hm
  have hq :
    0.13919 < 8 * Real.pi * psiOptimalMargin / Real.log 223 ∧
      8 * Real.pi * psiOptimalMargin / Real.log 223 < 0.1393 := by
    rw [lt_div_iff₀ ht, div_lt_iff₀ ht]
    constructor <;>
      linarith only [ha, hb, psiOptimalMargin_bounds.1, psiOptimalMargin_bounds.2, log223_bounds.1,
        log223_bounds.2]
  unfold psiSincOptimal
  constructor <;> linarith only [hq.1, hq.2, loglog223_bounds.1, loglog223_bounds.2]

/-- Up to 223 the Lee–Nosal term controls the optimal sinc term.
Bound the log difference first, then multiply by the positive log height. -/
theorem lee_margin_le_optimal_sinc {x : ℝ} (hx : 101 ≤ x) (hu : x ≤ 223) :
    leeNosalPsiLog (Real.log x) - psiOptimalMargin ≤ sincLogBound psiSincOptimal (Real.log x) := by
  have hl := Real.log_pos (show 1 < x by linarith only [hx])
  have ht := Real.log_le_log (by linarith only [hx]) hu
  have hp : 0 < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  have hm : 0 < psiOptimalMargin := by linarith only [psiOptimalMargin_bounds.1]
  have h := div_le_div_of_nonneg_left (mul_pos hp hm).le hl ht
  have hc :
    3 * Real.log (Real.log x) - psiSincOptimal ≤ 8 * Real.pi * psiOptimalMargin / Real.log x := by
    unfold psiSincOptimal
    linarith only [Real.log_le_log hl ht, h]
  unfold leeNosalPsiLog sincLogBound
  rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [(le_div_iff₀ hl).mp hc]

/-- The optimal sinc bound holds unconditionally from 101 to 223
by the finite Lee–Nosal estimate and the comparison at the jump. -/
theorem psi_sinc_optimal_to223 {x : ℝ} (hx : 101 ≤ x) (hu : x ≤ 223) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound psiSincOptimal (Real.log x) := by
  exact (psi_optimal_million hx (by linarith only [hu])).trans (lee_margin_le_optimal_sinc hx hu)

/-- Given the simultaneous sinc bound at `x`, the normalized ψ error satisfies the
Lee–Nosal bound at the same point. Take the first estimate and drop its positive saving.
The implication itself requires no Riemann hypothesis or bound on `x`. -/
theorem psi_lee_nosal_of_sinc {x : ℝ}
    (h :
      |Chebyshev.psi x - x| / Real.sqrt x ≤
        min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
          (sincLogBound psiSincOptimal (Real.log x))) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) := by
  have hm : 0 ≤ psiOptimalMargin := by linarith only [psiOptimalMargin_bounds.1]
  exact (le_min_iff.mp h).1.trans (sub_le_self _ hm)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
