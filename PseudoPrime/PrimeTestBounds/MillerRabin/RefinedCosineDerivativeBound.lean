/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedReflectedCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCosine

/-! # Absolute slope and curvature bounds for the Appendix A cosine integral -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The derivative budget on a negative parent is the sum of its
internal jumps and absolute curvature integrals. -/
noncomputable def refinedNegParentBudget (S : ℝ) (j : ℕ) : ℝ :=
  let n := refinedAppendixDivisions j - 1
  let a := refinedNegRefNode S j
  let d (k : ℕ) := refinedNegRefSlope S j (n - k)
  let q (k : ℕ) := refinedNegRefCurvature S j (n - k)
  (∑ k ∈ Finset.range n, |d k (a (k + 1)) - d (k + 1) (a (k + 1))|) +
    ∑ k ∈ Finset.range (n + 1), ∫ x in a k..a (k + 1), |q k x|

/-- A cosine factor does not increase the size of a slope jump. -/
theorem refined_abs_cos_mul_le (a t : ℝ) : |a * Real.cos t| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The negative-parent error in the cosine identity is bounded by its
frequency-independent jump and curvature budget. -/
theorem refined_neg_parent_error_le (S t : ℝ) (j : ℕ) :
    |refinedNegParentError S t j| ≤ refinedNegParentBudget S j := by
  let n := refinedAppendixDivisions j - 1
  let a := refinedNegRefNode S j
  let d (k : ℕ) := refinedNegRefSlope S j (n - k)
  let q (k : ℕ) := refinedNegRefCurvature S j (n - k)
  let J (k : ℕ) := (d k (a (k + 1)) - d (k + 1) (a (k + 1))) * Real.cos (a (k + 1) * t)
  let Q (k : ℕ) := ∫ x in a k..a (k + 1), q k x * Real.cos (x * t)
  change |(∑ k ∈ Finset.range n, J k) - ∑ k ∈ Finset.range (n + 1), Q k| ≤ _
  have hJ :=
    (Finset.abs_sum_le_sum_abs J (Finset.range n)).trans
      (Finset.sum_le_sum (s := Finset.range n)
        (fun k _ ↦
          refined_abs_cos_mul_le (d k (a (k + 1)) - d (k + 1) (a (k + 1))) (a (k + 1) * t)))
  have hQ :=
    (Finset.abs_sum_le_sum_abs Q (Finset.range (n + 1))).trans
      (Finset.sum_le_sum (s := Finset.range (n + 1))
        (fun k _ ↦
          AnalyticNumberTheory.General.abs_cosine_integral_le (t := t)
            (refined_neg_ref_node_mono S j (Nat.le_succ k))
            ((refined_neg_ref_models S j (n - k)).2.1.intervalIntegrable _ _)))
  have h := abs_add_le (∑ k ∈ Finset.range n, J k) (-(∑ k ∈ Finset.range (n + 1), Q k))
  rw [← sub_eq_add_neg, abs_neg] at h
  exact h.trans (add_le_add hJ hQ)

/-- Summing negative parents preserves the same bound on their
total cosine error. -/
theorem refined_neg_parent_errors_le (S t : ℝ) :
    |∑ k ∈ Finset.range 66559, refinedNegParentError S t (66558 - k)| ≤
      ∑ k ∈ Finset.range 66559, refinedNegParentBudget S (66558 - k) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ refined_neg_parent_error_le S t (66558 - k))

/-- The endpoint, jump and curvature costs in the full reflected
cosine identity. -/
noncomputable def refinedRefDerivativeBudget (S : ℝ) : ℝ :=
  let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
  let b := refinedPosNode S
  let L (k : ℕ) := refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
  let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
  |R 66558| + |refinedTailRefSlope S 0| +
    |refinedPosRefSlope S 66559 S - refinedNegRefSlope S 66559 0 S| +
    |refinedNegRefSlope S 66559 0 (a 0) - L 0| +
    (∑ k ∈ Finset.range 66558, |R k - L (k + 1)|) +
    (∑ k ∈ Finset.range 66559, refinedNegParentBudget S (66558 - k)) +
    (∫ x in (0 : ℝ)..b 0, |refinedTailRefCurvature S x|) +
    (∑ k ∈ Finset.range 512000, ∫ x in b k..b (k + 1), |refinedPosRefCurvature S (578559 - k) x|) +
    (∫ x in b 512000..S, |refinedPosRefCurvature S 66559 x|) +
    ∫ x in S..a 0, |refinedNegRefCurvature S 66559 0 x|

private theorem sub_abs_bound {u v U V : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) : |u - v| ≤ U + V := by
  have h := abs_add_le u (-v)
  rw [← sub_eq_add_neg, abs_neg] at h
  exact h.trans (add_le_add hu hv)

private theorem add_abs_bound {u v U V : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) : |u + v| ≤ U + V :=
  (abs_add_le u v).trans (add_le_add hu hv)

/-- The full cosine integral times the squared frequency is bounded by
the frequency-independent derivative budget. -/
theorem refined_cosine_sq_le_support_budget {S : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S) (t : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    t ^ 2 *
        |(∫ x in (0 : ℝ)..S + 13 / 2 - 155 / 10 ^ 8,
            refinedAppendixRemainder (S - x) * Real.cos (x * t))| ≤
      refinedRefDerivativeBudget S := by
  let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
  let b := refinedPosNode S
  let L (k : ℕ) := refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
  let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
  have hend : a 66559 = S + 13 / 2 - 155 / 10 ^ 8 := by
    norm_num [a, refinedNegNode]
    ring
  rw [← hend, ← abs_of_nonneg (sq_nonneg t), ← abs_mul]
  have he := refined_reflected_cosine_parts hS t hcontrols
  dsimp only at he
  change
    |t ^ 2 * (∫ x in (0 : ℝ)..a 66559, refinedAppendixRemainder (S - x) * Real.cos (x * t))| ≤ _
  rw [he]
  have hb : 0 ≤ b 0 := by
    norm_num [b, refinedPosNode]; linarith only [hS]
  have hp : b 512000 ≤ S := by
    change refinedPosNode S 512000 ≤ S
    rw [refined_pos_node_origin S]
    exact sub_le_self _ (by positivity)
  have hn : S ≤ a 0 := by
    have h : refinedNegNode 66559 0 ≤ 0 := by norm_num [refinedNegNode]
    dsimp only [a]
    linarith only [h]
  have hJ :=
    (Finset.abs_sum_le_sum_abs (fun k ↦ (R k - L (k + 1)) * Real.cos (a (k + 1) * t))
          (Finset.range 66558)).trans
      (Finset.sum_le_sum (s := Finset.range 66558) fun k _ ↦
        refined_abs_cos_mul_le (R k - L (k + 1)) (a (k + 1) * t))
  have hPos :=
    (Finset.abs_sum_le_sum_abs
          (fun k ↦
            ∫ x in b k..b (k + 1), refinedPosRefCurvature S (578559 - k) x * Real.cos (x * t))
          (Finset.range 512000)).trans
      (Finset.sum_le_sum (s := Finset.range 512000) fun k _ ↦
        AnalyticNumberTheory.General.abs_cosine_integral_le (t := t)
          (refined_pos_node_mono S (Nat.le_succ k))
          ((refined_pos_ref_continuous S (578559 - k)).2.intervalIntegrable _ _))
  unfold refinedRefDerivativeBudget
  dsimp only
  apply sub_abs_bound
  · apply sub_abs_bound
    · apply sub_abs_bound
      · apply sub_abs_bound
        · apply add_abs_bound
          · apply add_abs_bound
            · apply add_abs_bound
              · apply add_abs_bound
                · exact sub_abs_bound (refined_abs_cos_mul_le _ _) le_rfl
                · exact refined_abs_cos_mul_le _ _
              · exact refined_abs_cos_mul_le _ _
            · exact hJ
          · exact refined_neg_parent_errors_le S t
        · exact
            AnalyticNumberTheory.General.abs_cosine_integral_le hb
              ((refined_tail_ref_models S).2.1.intervalIntegrable _ _)
      · exact hPos
    · exact
        AnalyticNumberTheory.General.abs_cosine_integral_le hp
          ((refined_pos_ref_continuous S 66559).2.intervalIntegrable _ _)
  · exact
      AnalyticNumberTheory.General.abs_cosine_integral_le hn
        ((refined_neg_ref_models S 66559 0).2.1.intervalIntegrable _ _)

/-- The large-tail cosine estimate follows from the right support endpoint bound. -/
theorem refined_cosine_sq_le_derivative_budget {S : ℝ} (hS : 53 ≤ S) (t : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    t ^ 2 *
        |(∫ x in (0 : ℝ)..S + 13 / 2 - 155 / 10 ^ 8,
            refinedAppendixRemainder (S - x) * Real.cos (x * t))| ≤
      refinedRefDerivativeBudget S :=
  refined_cosine_sq_le_support_budget ((by norm_num only : (50 + 155 / 10 ^ 8 : ℝ) ≤ 53).trans hS) t
    hcontrols

end PseudoPrime.PrimeTestBounds.MillerRabin
