/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidChain

/-! # Uniform integral costs for partial affine segments -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem arc_abs_max {a b t p d : ℝ} (ht : t ∈ Set.Icc a b) :
    |2 * p - (p * t + d)| ≤ max |2 * p - (p * a + d)| |2 * p - (p * b + d)| := by
  have ha := abs_le.mp (le_max_left |2 * p - (p * a + d)| |2 * p - (p * b + d)|)
  have hb := abs_le.mp (le_max_right |2 * p - (p * a + d)| |2 * p - (p * b + d)|)
  rcases le_total 0 p with h | h
  · exact
      abs_le.mpr
        ⟨by linarith only [hb.1, mul_le_mul_of_nonneg_left ht.2 h], by
          linarith only [ha.2, mul_le_mul_of_nonneg_left ht.1 h]⟩
  exact
    abs_le.mpr
      ⟨by linarith only [ha.1, mul_le_mul_of_nonpos_left ht.1 h], by
        linarith only [hb.2, mul_le_mul_of_nonpos_left ht.2 h]⟩

/-- The entire parent cell pays for either subinterval, including a
degenerate one. The affine endpoint maximum controls the cost throughout. -/
theorem logCellLower_partial {a b x y p d : ℝ} {f : ℝ → ℝ} (hrh : RiemannHypothesis) (ha : 12.1 ≤ a)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) (hf : Set.EqOn f (fun t ↦ p * t + d) (Set.Icc a b)) :
    LogCellLower f (Real.log (2 * Real.pi)) x y p p
      (cellMain p y (f y) - cellMain p x (f x) - 0.049 * cellRate p (f a) (f b) * (b - a)) := by
  have hab := hax.trans (hxy.trans hyb)
  have hsub := Set.Icc_subset_Icc hax hyb
  have h :=
    logCellLower_affine hxy (M := 0.049)
      (fun t ht ↦ (integratedPsiError_corrected hrh ((ha.trans hax).trans ht.1)).le) p d
      (hf.mono hsub)
  have he : cellRate p (f x) (f y) ≤ cellRate p (f a) (f b) := by
    rw [hf (Set.left_mem_Icc.mpr hab), hf (Set.right_mem_Icc.mpr hab),
      hf (hsub (Set.left_mem_Icc.mpr hxy)), hf (hsub (Set.right_mem_Icc.mpr hxy))]
    exact
      add_le_add le_rfl
        (div_le_div_of_nonneg_right
          (max_le (arc_abs_max ⟨hax, hxy.trans hyb⟩) (arc_abs_max ⟨hax.trans hxy, hyb⟩))
          zero_le_two)
  have hp : 0 ≤ cellRate p (f a) (f b) :=
    add_nonneg (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) zero_le_two)
  unfold LogCellLower at h ⊢
  have hh : (0 : ℝ) ≤ 0.049 := by norm_num only
  exact
    le_trans
      (add_le_add_left
        (sub_le_sub_left
          (mul_le_mul (mul_le_mul_of_nonneg_left he hh) (sub_le_sub hyb hax) (sub_nonneg.mpr hxy)
            (mul_nonneg hh hp))
          _)
        _)
      h

end PseudoPrime.PrimeTestBounds.MillerRabin
