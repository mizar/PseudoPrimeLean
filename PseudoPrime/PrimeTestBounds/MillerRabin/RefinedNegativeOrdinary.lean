/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks

/-! # Integer controls of an ordinary negative parent cell -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- With no subdivision the integer clip acts directly on the four controls. -/
theorem refined_neg_unsplit_controls (a b c d : ℤ) :
    refinedNegClipNumerators (a, b, c, d) 1 0 =
      (refinedIntLower a, refinedIntLower b, refinedIntLower c, refinedIntLower d) := by
  simp only [refinedNegClipNumerators, refinedIntBlossom, Nat.cast_zero, Nat.cast_one, zero_add,
    sub_zero, sub_self, one_mul, zero_mul, mul_zero, add_zero]

/-- The clipped control is the opposite of a nonnegative input. -/
theorem refined_int_lower_nonneg {x : ℤ} (h : 0 ≤ x) : refinedIntLower x = -x := by
  rw [refinedIntLower, min_eq_right]
  linarith only [h]

/-- The clipped control is three times a nonpositive input. -/
theorem refined_int_lower_nonpos {x : ℤ} (h : x ≤ 0) : refinedIntLower x = 3 * x := by
  rw [refinedIntLower, min_eq_left]
  linarith only [h]

/-- With a common linear clip factor the control costs scale by its magnitude. -/
theorem refined_neg_unsplit_numerators {a b c d q : ℤ} (ha : refinedIntLower a = q * a)
    (hb : refinedIntLower b = q * b) (hc : refinedIntLower c = q * c)
    (hd : refinedIntLower d = q * d) :
    refinedNegIntNumerators (a, b, c, d) 1 0 =
      (|q| * (|(c - b) - (b - a)| + |(d - c) - (c - b)|), (q * (a - b), q * (c - d)),
        |q| * (|a| + |b| + |c| + |d|)) := by
  simp only [refinedNegIntNumerators, refined_neg_unsplit_controls, ha, hb, hc, hd, ← mul_sub,
    ← mul_neg, neg_sub, abs_mul, ← mul_add]

/-- The ordinary-cell numerator denominators contribute fixed powers of 128. -/
theorem refined_neg_unsplit_common {j : ℕ} {a b c d q : ℤ} (hdiv : refinedAppendixDivisions j = 1)
    (ha : refinedIntLower a = q * a) (hb : refinedIntLower b = q * b)
    (hc : refinedIntLower c = q * c) (hd : refinedIntLower d = q * d) :
    refinedNegCommonNumerators (a, b, c, d) j 0 =
      (128 ^ 2 * (|q| * (|(c - b) - (b - a)| + |(d - c) - (c - b)|)),
        (128 ^ 2 * (q * (a - b)), 128 ^ 2 * (q * (c - d))),
        128 ^ 4 * (|q| * (|a| + |b| + |c| + |d|))) := by
  unfold refinedNegCommonNumerators
  rw [hdiv]
  dsimp only
  rw [refined_neg_unsplit_numerators ha hb hc hd]
  rfl

/-- Sign used to remove an absolute value once a whole window has one sign. -/
def refinedBudgetSign (nonneg : Bool) : ℤ :=
  if nonneg then 1 else -1

/-- The clipping multiplier for a window whose controls share one sign. -/
def refinedClipFactor (nonneg : Bool) : ℤ :=
  if nonneg then -1 else 3

/-- Four consecutive coefficients give the cubic Bernstein controls. -/
def refinedBudgetControls (f : ℕ → ℤ) (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let a := f j
  let b := f (j + 1)
  let c := f (j + 2)
  let d := f (j + 3)
  (a + 4 * b + c, 4 * b + 2 * c, 2 * b + 4 * c, b + 4 * c + d)

/-- Forward difference used at the endpoints of a window. -/
def refinedBudgetSlope (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  f (j + 1) - f j

/-- Second forward difference used in the curvature numerator. -/
def refinedBudgetDelta (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  f j - 2 * f (j + 1) + f (j + 2)

/-- Absolute mass for a sign-uniform cell comes from this linear combination. -/
def refinedBudgetWeight (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  f j + 11 * f (j + 1) + 11 * f (j + 2) + f (j + 3)

/-- A checked sign turns an absolute value into multiplication by a sign. -/
theorem refined_abs_of_sign (s : Bool) {x : ℤ} (h : 0 ≤ refinedBudgetSign s * x) :
    |x| = refinedBudgetSign s * x := by
  cases s
  · simp only [refinedBudgetSign, Bool.false_eq_true, ite_false, neg_one_mul] at h ⊢
    exact abs_of_nonpos (neg_nonneg.mp h)
  · simp only [refinedBudgetSign, ite_true, one_mul] at h ⊢
    exact abs_of_nonneg h

/-- A checked sign makes the unsplit clip linear. -/
theorem refined_clip_of_sign (s : Bool) {x : ℤ} (h : 0 ≤ refinedBudgetSign s * x) :
    refinedIntLower x = refinedClipFactor s * x := by
  cases s
  · simp only [refinedBudgetSign, refinedClipFactor, Bool.false_eq_true, ite_false,
      neg_one_mul] at h ⊢
    exact refined_int_lower_nonpos (neg_nonneg.mp h)
  · simp only [refinedBudgetSign, refinedClipFactor, ite_true, one_mul, neg_one_mul] at h ⊢
    exact refined_int_lower_nonneg h

/-- For ordinary cells, sign-uniform coefficients determine the clipped numerators. -/
theorem refined_common_of_signs (f : ℕ → ℤ) (j : ℕ) (s : Bool) (hn : refinedAppendixDivisions j = 1)
    (ha : 0 ≤ refinedBudgetSign s * f j) (hb : 0 ≤ refinedBudgetSign s * f (j + 1))
    (hc : 0 ≤ refinedBudgetSign s * f (j + 2)) (hd : 0 ≤ refinedBudgetSign s * f (j + 3)) :
    refinedNegCommonNumerators (refinedBudgetControls f j) j 0 =
      (128 ^ 2 *
          (|refinedClipFactor s| * (|refinedBudgetDelta f j| + |refinedBudgetDelta f (j + 1)|)),
        (128 ^ 2 * (refinedClipFactor s * (f j - f (j + 2))),
          128 ^ 2 * (refinedClipFactor s * (f (j + 1) - f (j + 3)))),
        128 ^ 4 * (|refinedClipFactor s| * (refinedBudgetSign s * refinedBudgetWeight f j))) := by
  let a := f j
  let b := f (j + 1)
  let c := f (j + 2)
  let d := f (j + 3)
  let w := refinedBudgetSign s
  have hu : 0 ≤ w * (a + 4 * b + c) := by
    dsimp only [w, a, b, c]; nlinarith only [ha, hb, hc]
  have hv : 0 ≤ w * (4 * b + 2 * c) := by
    dsimp only [w, b, c]; nlinarith only [hb, hc]
  have hw : 0 ≤ w * (2 * b + 4 * c) := by
    dsimp only [w, b, c]; nlinarith only [hb, hc]
  have hz : 0 ≤ w * (b + 4 * c + d) := by
    dsimp only [w, b, c, d]; nlinarith only [hb, hc, hd]
  unfold refinedBudgetControls
  rw [refined_neg_unsplit_common hn (refined_clip_of_sign s hu) (refined_clip_of_sign s hv)
      (refined_clip_of_sign s hw) (refined_clip_of_sign s hz)]
  simp only [refined_abs_of_sign s hu, refined_abs_of_sign s hv, refined_abs_of_sign s hw,
    refined_abs_of_sign s hz]
  have e₁ :
    (2 * b + 4 * c) - (4 * b + 2 * c) - ((4 * b + 2 * c) - (a + 4 * b + c)) =
      refinedBudgetDelta f j := by
    unfold refinedBudgetDelta
    dsimp only [a, b, c]
    ring
  have e₂ :
    (b + 4 * c + d) - (2 * b + 4 * c) - ((2 * b + 4 * c) - (4 * b + 2 * c)) =
      refinedBudgetDelta f (j + 1) := by
    unfold refinedBudgetDelta
    dsimp only [b, c, d]
    ring
  rw [e₁, e₂]
  unfold refinedBudgetWeight
  dsimp only [a, b, c, d]
  congr 3 <;> ring

/-- Signed curvature over a window reduces to the two changes in its endpoint slopes. -/
theorem refined_delta_sum (f : ℕ → ℤ) (start count : ℕ) :
    (∑ k ∈ Finset.range count,
        (refinedBudgetDelta f (start + k) + refinedBudgetDelta f (start + k + 1))) =
      refinedBudgetSlope f (start + count) - refinedBudgetSlope f start +
        (refinedBudgetSlope f (start + count + 1) - refinedBudgetSlope f (start + 1)) := by
  have h (j : ℕ) :
    refinedBudgetDelta f j = refinedBudgetSlope f (j + 1) - refinedBudgetSlope f j := by
    unfold refinedBudgetDelta refinedBudgetSlope
    ring
  simp only [h, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa only [Nat.add_assoc, Nat.add_zero] using
      Finset.sum_range_sub (fun i ↦ refinedBudgetSlope f (start + i)) count
  · simpa only [Nat.add_assoc, Nat.add_zero] using
      Finset.sum_range_sub (fun i ↦ refinedBudgetSlope f (start + i + 1)) count

/-- The interval numerators telescope when both relevant signs stay fixed. -/
theorem refined_neg_regular_nums (f : ℕ → ℤ) (start count : ℕ) (s t : Bool)
    (hGrid : ∀ k ≤ count, refinedAppendixDivisions (start + k) = 1)
    (hSign : ∀ k < count + 4, 0 ≤ refinedBudgetSign s * f (start + k))
    (hCurv : ∀ k < count + 1, 0 ≤ refinedBudgetSign t * refinedBudgetDelta f (start + k)) :
    refinedNegIntBlock start count (refinedBudgetControls f) =
      (128 ^ 2 * (|refinedClipFactor s| * refinedBudgetSign t) *
          (refinedBudgetSlope f (start + count) - refinedBudgetSlope f start +
            (refinedBudgetSlope f (start + count + 1) - refinedBudgetSlope f (start + 1))),
        0,
        128 ^ 4 * (|refinedClipFactor s| * refinedBudgetSign s) *
          ∑ k ∈ Finset.range count, refinedBudgetWeight f (start + k)) := by
  have hShift (k d : ℕ) (hk : k ≤ count) (hd : d < 4) :
    0 ≤ refinedBudgetSign s * f (start + k + d) := by
    rw [Nat.add_assoc]
    exact hSign (k + d) (Nat.add_lt_add_of_le_of_lt hk hd)
  have hu (k : ℕ) (hk : k ≤ count) :=
    refined_common_of_signs f (start + k) s (hGrid k hk)
      (hSign k (hk.trans_lt (Nat.lt_add_of_pos_right (by decide : 0 < 4))))
      (hShift k 1 hk (by decide)) (hShift k 2 hk (by decide)) (hShift k 3 hk (by decide))
  unfold refinedNegIntBlock
  dsimp only
  simp only [sum_neg_int_eq]
  refine congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk ?_ ?_)
  · rw [← refined_delta_sum f, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hk' := Finset.mem_range.mp hk
    rw [hGrid k hk'.le, Finset.sum_range_one, hu k hk'.le,
      refined_abs_of_sign t (hCurv k (hk'.trans (Nat.lt_succ_self count)))]
    rw [refined_abs_of_sign t
        (show 0 ≤ refinedBudgetSign t * refinedBudgetDelta f (start + k + 1) by
          simpa only [Nat.add_assoc] using hCurv (k + 1) (Nat.succ_lt_succ hk'))]
    ring
  · apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hnext : start + k + 1 = start + (k + 1) := Nat.add_assoc _ _ _
    rw [hGrid k hk'.le, Nat.sub_self, Finset.sum_range_zero, zero_add, hu k hk'.le, hnext,
      hu (k + 1) (Nat.succ_le_of_lt hk')]
    simp only [← Nat.add_assoc, Int.sub_self, abs_zero]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hk' := Finset.mem_range.mp hk
    rw [hGrid k hk'.le, Finset.sum_range_one, hu k hk'.le]
    ring

end PseudoPrime.PrimeTestBounds.MillerRabin
