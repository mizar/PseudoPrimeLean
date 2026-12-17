/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMeshDot
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortScore
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMesh

/-! # The complete direct rounding and interpolation budget -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem project_total (f : ℕ → ℕ → DirectSplit) :
    directPairs (fun p e ↦ (f p e).cost 0 38721) =
      (directPairs fun p e ↦ (f p e).summary 0).1 := by
  simp only [directPairs, ← direct_prime_sum, Prod.fst_add, Prod.fst_sum, DirectSplit.summary]

private theorem band_weight_total :
    directPairs (fun p e ↦ (directRecord p e).cost 0 38721) =
      169104319879509791709185 := by
  have he := direct_summary_eq
  unfold directSummary at he
  rw [project_total directRecord, he, mesh_totals.1]

/-- Each split pays seven error units and five millionths of its
total assigned weight. The cost field includes an overflow guard. -/
noncomputable def DirectSplit.bandLoss (b : DirectSplit) : ℝ :=
  7 * b.err + 0.000005 * (b.cost 0 38721 : ℝ)

/-- For valid direct splits both endpoints lie in the checked grid,
so the weight contribution is the sum of the two stored weights. -/
theorem DirectSplit.Valid.loss {b : DirectSplit} {S p e : ℕ} (h : b.Valid S p e) :
    b.bandLoss = 7 * b.err + 0.000005 * ((b.x : ℝ) + b.y) := by
  have hn : 0 ≤ b.i ∧ b.i + 1 < 0 + 38721 :=
    ⟨Nat.zero_le _, Nat.succ_lt_succ h.1⟩
  rw [bandLoss, cost, ite_eq_left hn, Int.cast_add, Int.cast_natCast, Int.cast_natCast]

/-- The complete mesh totals bound the error by 0.00846 after
division by the common scale. No estimate on individual logarithms
is needed beyond the certified split records. -/
theorem band_loss_total :
    directPairs (fun p e ↦ (directRecord p e).bandLoss) ≤ (10 : ℝ) ^ 20 * 0.00846 := by
  have he := congrArg (fun z : ℤ ↦ (z : ℝ)) direct_error_total
  have hw := congrArg (fun z : ℤ ↦ (z : ℝ)) band_weight_total
  simp only [direct_pairs_cast, Int.cast_natCast, Int.cast_ofNat] at he hw
  unfold DirectSplit.bandLoss
  rw [direct_pairs_add, direct_pairs_mul, direct_pairs_mul, he, hw]
  norm_num only

end PseudoPrime.PrimeTestBounds.MillerRabin
