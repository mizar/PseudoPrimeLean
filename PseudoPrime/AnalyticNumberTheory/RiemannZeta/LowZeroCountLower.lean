/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZeroCountCurve
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCount100RH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroEnumerationCount
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A lower bound between consecutive certified zeros -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each upper bracket for the first 29 positive ordinates
passes the degree-six rational check at its zero-based index.
Thus the logarithmic count curve is bounded up to each bracket,
including the intervals between certified zeros. -/
private theorem count_log_brackets (i : Fin 29) {t : ℝ} (ht : 0 < t)
    (hu : t ≤ (lowZero100Lower i : ℝ) + 1 / 100) :
    Real.log t - Real.log (2 * Real.pi) - 1 ≤ 2 * Real.pi * (i.val : ℝ) / t := by
  have hc : ∀ j : Fin 29, countCurveCheck j.val (lowZero100Lower j + 1 / 100) := by decide +kernel
  apply countCurveCheck_sound (hc i) ht
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hu

/-- On RH, for an increasing list of 29 positive critical zeros
through 100, any height t reaching entry i counts at least i+1
positive zeros. Sum the multiplicities on the image of the initial
segment, using the proved simplicity of the certified ledger. -/
private theorem count_reaches_index (hRH : RiemannHypothesis) {g : Fin 29 → ℝ} (hm : StrictMono g)
    (hp : ∀ i, 0 < g i) (hu : ∀ i, g i ≤ 100)
    (hz : ∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) {t : ℝ} {i : Fin 29}
    (hi : g i ≤ t) : (i.val : ℝ) + 1 ≤ positiveZeroCount t := by
  classical
  let z := fun j => ((1 / 2 : ℝ) : ℂ) + (g j : ℂ) * Complex.I
  have ht := (hp i).le.trans hi
  have hs : (Finset.Iic i).image z ⊆ positiveZeros t := by
    intro ρ hρ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hρ
    apply (mem_positiveZeros ht).mpr
    refine ⟨hz j, ?_⟩
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
      sub_zero, add_zero]
    exact ⟨by norm_num only, hp j, (hm.monotone (Finset.mem_Iic.mp hj)).trans hi⟩
  have hc := (critical_zeros_complete_simple hRH (reciprocal_anchor_of_RH hRH).1.le g hm hp hu hz).2
  rw [← sum_positiveZeros_eq_count hRH ht]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
  rw [Finset.sum_image (critical_points_injective g hm.injective).injOn]
  simp only [hc, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Iic, Nat.cast_add,
    le_refl]

/-- Under RH for 0 < t ≤ 100 the first uncounted certified
zero, when one exists, bounds log t − log(2π) − 1 by the positive
count times 2π/t. Use the independent endpoint check when t
already reaches all 29 entries. The floor only selects an index. -/
private theorem count_log_lower (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t) (hu : t ≤ 100) :
    Real.log t - Real.log (2 * Real.pi) - 1 ≤ 2 * Real.pi * positiveZeroCount t / t := by
  have hn := (abs_nonneg _).trans (abs_positivePhaseSum_le_count hRH zero_lt_one ht.le)
  have hf := Nat.floor_le hn
  have hp := mul_nonneg zero_le_two Real.pi_pos.le
  rcases lt_or_ge ⌊positiveZeroCount t⌋₊ 29 with hi | hi
  · obtain ⟨g, hm, hp', hu', hz, _, hb⟩ := low_zero_100_exists
    let i : Fin 29 := ⟨_, hi⟩
    have h : t < g i :=
      lt_of_not_ge
        (fun h' => (Nat.lt_floor_add_one _).not_ge (count_reaches_index hRH hm hp' hu' hz h'))
    exact
      (count_log_brackets i ht (h.le.trans (hb i))).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hp) ht.le)
  · exact
      (count_log_100 ht hu).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans hf) hp)
          ht.le)

/-- On RH, for every real height 0 < t ≤ 100, the two-sided
count dominates t(log t−log(2π)−1)/π. Clear positive factors
in the logarithmic estimate and use conjugate symmetry. This
allows backward integration of the count with no discrepancy loss. -/
theorem zeroCount_lower_100 (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t) (hu : t ≤ 100) :
    1 / Real.pi * t * (Real.log t - Real.log (2 * Real.pi) - 1) ≤ zeroCount t := by
  have h := (le_div_iff₀ ht).mp (count_log_lower hRH ht hu)
  rw [zeroCount_eq_two_positive hRH ht.le, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ Real.pi_pos]
  linarith only [h]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
