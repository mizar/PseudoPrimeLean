/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcPoint

/-! # Composing the moving cell certificates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- Convert the integer expression for the covered prime sum into
the rational prefix appearing in the common arc test. -/
theorem arc_prefix {w : ShortRow} {z : ℤ}
    (h :
      ((3 * z - 3 * (32 * w.W) * 16394915082 : ℤ) : ℝ) / (32 * w.W * 10 ^ 20) ≤
        signedPairMass w.test 179871 179872) :
    (w.arcPrefix z : ℝ) ≤ signedPairMass w.test 179871 179872 := by
  unfold arcPrefix
  push_cast at h ⊢
  exact h

/-- The two point checks determine the entire height interval. The
row certificate supplies the prefix, the affine curvature bounds and
both endpoint inequalities in rational arithmetic. -/
theorem Valid.arc_of_points {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100)
    (hrh : RiemannHypothesis) {k : ℕ} {A B R S : ℚ} {z : ℤ}
    (hp : (w.arcPrefix z : ℝ) ≤ signedPairMass w.test 179871 179872) (ha : ArcPoint k A R)
    (hb : ArcPoint (k + 1) B S) (j i : ℕ) (U : ℚ) (hj : 1210 + j + 1 = k) (hi : k + 1 + i = 2099)
    (hc : k ≤ 1380 ∨ 1540 ≤ k) (hu : 0 ≤ U) (hlc : S * w.arcBend k k ≤ U)
    (hrc : S * w.arcBend k (k + 1) ≤ U)
    (hlm : 2 * A + U / 80000 < w.arcTotal k j i z (arcPrice k) true)
    (hrm : 2 * B + U / 80000 < w.arcTotal k j i z (arcPrice k) false) :
    MassSpan SignedMassAbove A B := by
  have hk : 1210 ≤ k := hj ▸ Nat.le_add_right 1210 (j + 1)
  obtain ⟨hB, he, hy⟩ := hb
  rw [Nat.cast_succ] at he hy
  exact
    hw.arc_rat hl hrh k j i z A B S U (arcPrice k) hj hi hp (fun _ ht ↦ arc_price_le hrh hk hc ht)
      ha.1 hB ha.2.2 hy he hu hlc hrc hlm hrm

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
