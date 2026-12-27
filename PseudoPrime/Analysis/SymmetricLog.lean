/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Symmetric real logarithmic differences -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The difference of two real logarithms at 1 ± z. Its slope
at z = 0 is two and its symmetric error has no quadratic term. -/
noncomputable def symmetricLog (z : ℝ) : ℝ :=
  Real.log (1 + z) - Real.log (1 - z)

/-- On [0,1) the derivative is 2/(1-z²). Differentiate each real
logarithm and combine the two rational functions. -/
private theorem symmetricLog_deriv {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    HasDerivAt symmetricLog (2 / (1 - z ^ 2)) z := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one hz
  have hm := sub_pos.mpr hu
  have he :=
    (((hasDerivAt_id' z).const_add 1).log hp.ne').sub (((hasDerivAt_id' z).const_sub 1).log hm.ne')
  rw [div_sub_div _ _ hp.ne' hm.ne', show 1 * (1 - z) - (1 + z) * -1 = 2 from by ring,
    show (1 + z) * (1 - z) = 1 - z ^ 2 from by ring] at he
  exact he

/-- For 0 < z < 1 the mean value theorem evaluates the logarithmic
difference at an intermediate slope. The zero endpoint contributes
nothing. -/
private theorem symmetricLog_slope {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    ∃ c ∈ Set.Ioo 0 z, symmetricLog z = 2 / (1 - c ^ 2) * z := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 z) := symmetricLog_deriv hx.1 (hx.2.trans_lt hu)
  obtain ⟨c, hc, he⟩ :=
    exists_hasDerivAt_eq_slope symmetricLog (fun x => 2 / (1 - x ^ 2)) hz
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have h0 : symmetricLog 0 = 0 := by rw [symmetricLog, add_zero, sub_zero, sub_self]
  rw [h0, sub_zero, sub_zero] at he
  exact ⟨c, hc, ((eq_div_iff hz.ne').mp he).symm⟩

/-- For 0 ≤ z ≤ r < 1 the symmetric logarithmic difference lies
between 2z and 2z/(1-r²). Compare the intermediate derivative with
its two extreme values. This uniform bound can be summed at z = rp
over every parameter p between zero and one. -/
theorem symmetricLog_bounds {z r : ℝ} (hz : 0 ≤ z) (hr : z ≤ r) (hu : r < 1) :
    2 * z ≤ symmetricLog z ∧ (1 - r ^ 2) * symmetricLog z ≤ 2 * z := by
  rcases hz.eq_or_lt with h | h
  · rw [← h, symmetricLog, add_zero, sub_zero, sub_self, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨c, hc, he⟩ := symmetricLog_slope h (hr.trans_lt hu)
  have ht : 0 < 1 - r ^ 2 :=
    sub_pos.mpr
      ((sq_lt_one_iff_abs_lt_one _).mpr
        (by
          rw [abs_of_nonneg (h.le.trans hr)]; exact hu))
  have hs := sub_le_sub_left (pow_le_pow_left₀ hc.1.le (hc.2.le.trans hr) 2) (1 : ℝ)
  have hl : 2 ≤ 2 / (1 - c ^ 2) :=
    (le_div_iff₀ (ht.trans_le hs)).mpr (by linarith only [sq_nonneg c])
  rw [he, ← mul_assoc]
  exact
    ⟨mul_le_mul_of_nonneg_right hl h.le,
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hs (div_nonneg zero_le_two (ht.le.trans hs))).trans_eq
          (mul_div_cancel₀ _ (ht.trans_le hs).ne'))
        h.le⟩

end PseudoPrime.Analysis
