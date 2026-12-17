/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortInitial

/-! # Recovering a single score from the triple and family scores -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem single_free (a : ShortRow) (i : ℕ) :
    a.meshFree 1 i = 3 * a.meshFree 3 i - 2 * a.meshFree 4 i := by
  have h1 := knot_gain 1 (a.meshLag i)
  have h3 := knot_gain 3 (a.meshLag i)
  have h4 := knot_gain 4 (a.meshLag i)
  unfold ShortRow.meshFree
  norm_num only at h1 h3 h4 ⊢
  linarith only [h1, h3, h4]

private theorem single_dot (a : ShortRow) :
    meshDot (a.meshFree 1) = 3 * meshDot (a.meshFree 3) - 2 * meshDot (a.meshFree 4) := by
  unfold meshDot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [single_free]
  ring

/-- At fixed cutoff the direct score is affine in the multiplier.
Use the already checked scores for three and four to obtain the score
for one without a third evaluation of the 38721 mesh weights. -/
theorem direct_score_single (a : ShortRow) (m : ℕ) :
    directScore a 1 m = 3 * directScore a 3 m - 2 * directScore a 4 m := by
  rw [direct_score_mesh, direct_score_mesh, direct_score_mesh, single_dot]
  push_cast
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
