/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMeshMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTrace
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassCover

/-! # The fully covered direct mesh in the middle range -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem base_le_limit {p e : ℕ} (hp : DirectPair p e) : p ≤ 179871 :=
  Nat.le_of_lt_succ (lt_of_le_of_lt (Nat.le_self_pow hp.2.1.ne' p) hp.2.2)

private theorem covered_record (a : ShortRow) (b : DirectSplit) {p : ℕ} (hp : p ≤ 179871) :
    b.score a 3 179871 p + (3 * (32 * a.W)) * b.err = 3 * b.dot a.meshLag := by
  simp only [DirectSplit.score, knotTrace, hp, ite_true, DirectSplit.dot, ShortRow.mesh_next]
  unfold ShortRow.meshLag
  push_cast
  ring

/-- At base cutoff 179871 every direct prime power is covered. Evaluate
one linear dot product on the row and charge all rounding errors once. -/
theorem covered_score (a : ShortRow) :
    directScore a 3 179871 = 3 * meshDot a.meshLag - 3 * (32 * a.W) * 16394915082 := by
  rw [eq_sub_iff_add_eq, directScore, ← direct_error_total, ← direct_pairs_mul, ← direct_pairs_add,
    ← direct_mesh_dot, ← direct_pairs_mul]
  exact
    le_antisymm (direct_pairs_mono fun _ _ hp ↦ (covered_record a _ (base_le_limit hp)).le)
      (direct_pairs_mono fun _ _ hp ↦ (covered_record a _ (base_le_limit hp)).ge)

/-- A single direct score controls the signed prefix at every real
cutoff at least m, including cutoffs inside the direct mesh. -/
theorem ShortRow.Valid.signed_prefix {a : ShortRow} (ha : a.Valid) (hn : 1210 ≤ a.s * a.n) {m : ℕ}
    {X : ℝ} (hx : (m : ℝ) ≤ X) :
    (directScore a 3 m : ℝ) / (32 * a.W * 10 ^ 20) ≤ signedPairMass a.test X 179872 := by
  have h := ha.score_le_mass hn (by decide : 1 ≤ 3) m
  rw [Nat.cast_ofNat, ← trace_prefix, trace_mass_three] at h
  exact h.trans (signedPairMass_mono a.test _ hx)

/-- The full linear dot product supplies the same lower bound for
every cutoff beyond the direct prefix, with no residual gain term. -/
theorem ShortRow.Valid.covered_prefix {a : ShortRow} (ha : a.Valid) (hn : 1210 ≤ a.s * a.n) {X : ℝ}
    (hx : 179871 ≤ X) {z : ℤ} (hz : meshDot a.meshLag = z) :
    ((3 * z - 3 * (32 * a.W) * 16394915082 : ℤ) : ℝ) / (32 * a.W * 10 ^ 20) ≤
      signedPairMass a.test X 179872 := by
  have h := ha.signed_prefix hn (m := 179871) (by simpa only [Nat.cast_ofNat] using hx)
  rw [covered_score, hz] at h
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
