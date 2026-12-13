/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Derivatives and absolute bounds for list sums -/

public section

namespace PseudoPrime.Analysis

/-- Differentiate a finite list sum termwise. List induction preserves repeated
indices and supplies the derivative sums used by the fixed rational certificate. -/
theorem hasDerivAt_list_sum {ι : Type} (l : List ι) (f f' : ι → ℝ → ℝ) (t : ℝ)
    (h : ∀ i ∈ l, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun x ↦ (l.map (fun i ↦ f i x)).sum) (l.map (fun i ↦ f' i t)).sum t := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using hasDerivAt_const t (0 : ℝ)
  | cons i l ih =>
    have hi := h i (List.mem_cons_self)
    have hl := ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj))
    simpa only [List.map_cons, List.sum_cons] using hi.fun_add hl

/-- The absolute value of a list sum is at most the sum of absolute values.
List induction lets signed resolvent weights contribute only through their magnitudes. -/
theorem abs_list_sum_le {ι : Type} (l : List ι) (f : ι → ℝ) :
    |(l.map f).sum| ≤ (l.map (fun i ↦ |f i|)).sum := by
  induction l with
  | nil => norm_num only [List.map_nil, List.sum_nil, abs_zero, le_refl]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le (f i) (l.map f).sum).trans (add_le_add_right ih |f i|)

end PseudoPrime.Analysis
