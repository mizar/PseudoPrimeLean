/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellDeriv
public import PseudoPrime.AnalyticNumberTheory.General.CosinePartition
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds

/-! # Cosine integration across the negative Appendix A grid -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Name the nodes of a parent cell in increasing reflected order. -/
noncomputable def refinedNegRefNode (S : ℝ) (j k : ℕ) : ℝ :=
  S - refinedNegNode j (refinedAppendixDivisions j - k)

private theorem refined_divisions_ne (j : ℕ) : (refinedAppendixDivisions j : ℝ) ≠ 0 := by
  have hn : 0 < refinedAppendixDivisions j := by
    unfold refinedAppendixDivisions
    split <;> decide
  exact Nat.cast_ne_zero.mpr hn.ne'

/-- Reflection and reversal together preserve the ordering of subcell nodes. -/
theorem refined_neg_ref_node_mono (S : ℝ) (j : ℕ) : Monotone (refinedNegRefNode S j) := by
  intro i k hik
  have h : (refinedAppendixDivisions j - k : ℕ) ≤ refinedAppendixDivisions j - i :=
    Nat.sub_le_sub_left hik _
  have hR :
    ((refinedAppendixDivisions j - k : ℕ) : ℝ) ≤ ((refinedAppendixDivisions j - i : ℕ) : ℝ) := by
    exact_mod_cast h
  unfold refinedNegRefNode refinedNegNode
  gcongr

/-- The reflected subcell at position k ends at the unreflected grid
node with index n - k-1 and begins one physical width earlier. -/
theorem refined_neg_ref_node_step (S : ℝ) {j k : ℕ} (hk : k < refinedAppendixDivisions j) :
    let i := refinedAppendixDivisions j - k - 1
    refinedNegRefNode S j k = S - (refinedNegNode j i + refinedNegWidth j) ∧
      refinedNegRefNode S j (k + 1) = S - refinedNegNode j i := by
  let i := refinedAppendixDivisions j - k - 1
  have h₀ : refinedAppendixDivisions j - k = i + 1 := by
    dsimp only [i]; omega
  have h₁ : refinedAppendixDivisions j - (k + 1) = i := by
    dsimp only [i]; omega
  change _ = S - (refinedNegNode j i + refinedNegWidth j) ∧ _ = S - refinedNegNode j i
  unfold refinedNegRefNode
  rw [h₀, h₁]
  refine ⟨?_, rfl⟩
  simp only [refinedNegNode, refinedNegWidth, Nat.cast_add, Nat.cast_one]
  field_simp [refined_divisions_ne j]; ring

/-- Consecutive reflected parents join, with the smaller original
parent following the larger original parent. -/
theorem refined_neg_ref_parent_join (S : ℝ) (j : ℕ) :
    refinedNegRefNode S (j + 1) (refinedAppendixDivisions (j + 1)) = refinedNegRefNode S j 0 := by
  unfold refinedNegRefNode
  rw [Nat.sub_self, Nat.sub_zero]
  simp only [refinedNegNode, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, add_zero,
    div_self (refined_divisions_ne j)]

/-- The twice-integrated cosine identity over a negative parent cell.
The explicit interior terms record the slope jumps of its subcells. -/
theorem refined_neg_parent_cosine_parts (S t : ℝ) {j n : ℕ} (hj : j < 66559)
    (hn : n + 1 = refinedAppendixDivisions j) (hf : Continuous refinedAppendixRemainder) :
    let a := refinedNegRefNode S j
    let f (x : ℝ) := refinedAppendixRemainder (S - x)
    let d (k : ℕ) := refinedNegRefSlope S j (n - k)
    let q (k : ℕ) := refinedNegRefCurvature S j (n - k)
    t ^ 2 * (∫ x in a 0..a (n + 1), f x * Real.cos (x * t)) =
      t * (f (a (n + 1)) * Real.sin (a (n + 1) * t) - f (a 0) * Real.sin (a 0 * t)) +
              d n (a (n + 1)) * Real.cos (a (n + 1) * t) -
            d 0 (a 0) * Real.cos (a 0 * t) +
          (∑ k ∈ Finset.range n,
            (d k (a (k + 1)) - d (k + 1) (a (k + 1))) * Real.cos (a (k + 1) * t)) -
        ∑ k ∈ Finset.range (n + 1), ∫ x in a k..a (k + 1), q k x * Real.cos (x * t) := by
  let a := refinedNegRefNode S j
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  let d (k : ℕ) := refinedNegRefSlope S j (n - k)
  let q (k : ℕ) := refinedNegRefCurvature S j (n - k)
  have hff : Continuous f := hf.comp' (continuous_const.sub continuous_id')
  apply
    AnalyticNumberTheory.General.cosine_integral_partition (a := a) (f := f) (d := d) (q := q) (t :=
      t) hff
  · intro k _
    exact (refined_neg_ref_models S j (n - k)).1.continuousOn
  · intro k hk x hx
    have hk' : k < refinedAppendixDivisions j := hn ▸ hk
    have hle := refined_neg_ref_node_mono S j (Nat.le_succ k)
    change x ∈ Set.Ioo (min (a k) (a (k + 1))) (max (a k) (a (k + 1))) at hx
    rw [min_eq_left hle, max_eq_right hle] at hx
    obtain ⟨h₀, h₁⟩ := refined_neg_ref_node_step S hk'
    have hi : refinedAppendixDivisions j - k - 1 = n - k := by omega
    rw [hi] at h₀ h₁
    rw [h₀, h₁] at hx
    exact hasDerivAt_refined_neg_full_model hj (by omega) S hx
  · intro k _ x _
    exact (refined_neg_ref_models S j (n - k)).2.2 x
  · intro k _
    exact (refined_neg_ref_models S j (n - k)).2.1.intervalIntegrable _ _

/-- Interior slope terms minus curvature integrals for one negative parent. -/
noncomputable def refinedNegParentError (S t : ℝ) (j : ℕ) : ℝ :=
  let n := refinedAppendixDivisions j - 1
  let a := refinedNegRefNode S j
  let d (k : ℕ) := refinedNegRefSlope S j (n - k)
  let q (k : ℕ) := refinedNegRefCurvature S j (n - k)
  (∑ k ∈ Finset.range n, (d k (a (k + 1)) - d (k + 1) (a (k + 1))) * Real.cos (a (k + 1) * t)) -
    ∑ k ∈ Finset.range (n + 1), ∫ x in a k..a (k + 1), q k x * Real.cos (x * t)

private theorem divisions_pred_succ (j : ℕ) :
    refinedAppendixDivisions j - 1 + 1 = refinedAppendixDivisions j := by
  unfold refinedAppendixDivisions
  split <;> decide

/-- The negative parents are summed in reflected order. Interior values
telescope, leaving only slopes from consecutive parent endpoints. -/
theorem refined_neg_grid_cosine_parts (S t : ℝ) (hf : Continuous refinedAppendixRemainder) :
    let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
    let f (x : ℝ) := refinedAppendixRemainder (S - x)
    let L (k : ℕ) :=
      refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
    let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
    t ^ 2 * (∫ x in a 0..a 66559, f x * Real.cos (x * t)) =
      t * (f (a 66559) * Real.sin (a 66559 * t) - f (a 0) * Real.sin (a 0 * t)) +
            R 66558 * Real.cos (a 66559 * t) -
          L 0 * Real.cos (a 0 * t) +
        (∑ k ∈ Finset.range 66558, (R k - L (k + 1)) * Real.cos (a (k + 1) * t)) +
        ∑ k ∈ Finset.range 66559, refinedNegParentError S t (66558 - k) := by
  let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  let L (k : ℕ) := refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
  let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
  let F (k : ℕ) := f (a k) * Real.sin (a k * t)
  let U (k : ℕ) := R k * Real.cos (a (k + 1) * t)
  let V (k : ℕ) := L k * Real.cos (a k * t)
  let E (k : ℕ) := refinedNegParentError S t (66558 - k)
  have hc : Continuous (fun x ↦ f x * Real.cos (x * t)) :=
    (hf.comp' (continuous_const.sub continuous_id')).mul
      (Real.continuous_cos.comp' (continuous_id'.mul_const t))
  have hi (k : ℕ) (hk : k ∈ Finset.range 66559) :
    t ^ 2 * (∫ x in a k..a (k + 1), f x * Real.cos (x * t)) =
      t * (F (k + 1) - F k) + U k - V k + E k := by
    have hk' := Finset.mem_range.mp hk
    let j := 66558 - k
    let n := refinedAppendixDivisions j - 1
    have hj : j < 66559 := by
      dsimp only [j]; omega
    have hn : n + 1 = refinedAppendixDivisions j := divisions_pred_succ j
    have hl : refinedNegRefNode S j 0 = a k := by
      rw [← refined_neg_ref_parent_join S j, refinedNegRefNode, Nat.sub_self]
      have he : j + 1 = 66559 - k := by
        dsimp only [j]; omega
      rw [he]
    have hr : refinedNegRefNode S j (n + 1) = a (k + 1) := by
      rw [hn, refinedNegRefNode, Nat.sub_self]
      have he : j = 66559 - (k + 1) := by
        dsimp only [j]; omega
      rw [he]
    have h := refined_neg_parent_cosine_parts S t hj hn hf
    dsimp only at h
    rw [hl, hr, Nat.sub_self, Nat.sub_zero] at h
    unfold F U V E L R refinedNegParentError
    dsimp only
    linarith only [h]
  change
    t ^ 2 * (∫ x in a 0..a 66559, f x * Real.cos (x * t)) =
      t * (F 66559 - F 0) + U 66558 - V 0 +
        (∑ k ∈ Finset.range 66558, (R k - L (k + 1)) * Real.cos (a (k + 1) * t)) +
        ∑ k ∈ Finset.range 66559, E k
  rw [←
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := a) (n :=
      66559) (fun k _ ↦ hc.intervalIntegrable _ _),
    Finset.mul_sum, Finset.sum_congr rfl hi]
  have htel : (∑ k ∈ Finset.range 66559, t * (F (k + 1) - F k)) = t * (F 66559 - F 0) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, htel,
    show (66559 : ℕ) = 66558 + 1 by decide, Finset.sum_range_succ U, Finset.sum_range_succ' V]
  have hJ :
    (∑ k ∈ Finset.range 66558, (R k - L (k + 1)) * Real.cos (a (k + 1) * t)) =
      (∑ k ∈ Finset.range 66558, U k) - ∑ k ∈ Finset.range 66558, V (k + 1) := by
    simp only [sub_mul, U, V, Finset.sum_sub_distrib]
  rw [hJ]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
