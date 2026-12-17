/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcEnds
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcEnds

/-! # Rational verification of complete moving mesh cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- At endpoint n the affine factor in the curvature bound is the
gap between the two nodes plus twice the difference of their slopes. -/
def arcBend (w : ShortRow) (k n : ℕ) : ℚ :=
  (w.midNode true n : ℚ) / w.W - (w.midNode false n : ℚ) / w.W +
    2 * ((w.midSlope true k : ℚ) / w.W - (w.midSlope false k : ℚ) / w.W)

private theorem bend_eq {w : ShortRow} {k n : ℕ} {t : ℝ} (hk : k < w.s * w.n)
    (hn : n < w.s * w.n) (ht : t = n / 100)
    (hm : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    (w.arcSlope true k - w.arcSlope false k) * t +
      (w.arcIntercept true k - w.arcIntercept false k) +
        2 * (w.arcSlope true k - w.arcSlope false k) = w.arcBend k n := by
  have hf := (arc_line true hk hm).symm.trans (edge_eq hn ht true)
  have hg := (arc_line false hk hm).symm.trans (edge_eq hn ht false)
  dsimp only [arcSlope] at hf hg
  unfold arcBend arcSlope
  push_cast
  linarith only [hf, hg]

/-- A full cell is certified by four rational comparisons. R bounds
the exponential at the right endpoint. U bounds curvature and the
remaining margin pays U divided by 80000 at each endpoint. -/
theorem Valid.arc_rat {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100)
    (hrh : RiemannHypothesis) (k j i : ℕ) (z : ℤ) (A B R U Z : ℚ)
    (hj : 1210 + j + 1 = k) (hi : k + 1 + i = 2099)
    (hp : (w.arcPrefix z : ℝ) ≤ signedPairMass w.test 179871 179872)
    (hz : ∀ t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100), (Z : ℝ) ≤ correctedPsiError t)
    (hA : 100 ≤ A) (hB : 100 ≤ B)
    (hx : Real.exp (k / 100) ≤ (A : ℝ) ^ 2 * fixedShortCoeff A)
    (hy : Real.exp (((k : ℝ) + 1) / 100) ≤ (B : ℝ) ^ 2 * fixedShortCoeff B)
    (he : Real.exp ((((k : ℝ) + 1) / 100) / 2) ≤ R)
    (hu : 0 ≤ U) (hlc : R * w.arcBend k k ≤ U) (hrc : R * w.arcBend k (k + 1) ≤ U)
    (hlm : 2 * A + U / 80000 < w.arcTotal k j i z Z true)
    (hrm : 2 * B + U / 80000 < w.arcTotal k j i z Z false) :
    MassSpan SignedMassAbove A B := by
  have hab : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  have hh : k + 1 < 2100 := (Nat.le_add_right _ _).trans_lt (hi.trans_lt (by decide))
  have hk : k < w.s * w.n := hl.symm ▸ Nat.lt_of_succ_lt hh
  have hn : k + 1 < w.s * w.n := hl.symm ▸ hh
  have hU := (Rat.cast_nonneg (K := ℝ)).mpr hu
  refine hw.arc_grid hl hrh k j i hj hi le_rfl hab le_rfl hp hz
    (by exact_mod_cast hA) (by exact_mod_cast hB) hx hy hU ?_
  dsimp only
  refine ⟨arc_curvature he hU ?_ ?_, ?_, ?_⟩
  · rw [bend_eq hk hk rfl (Set.left_mem_Icc.mpr hab)]
    exact_mod_cast hlc
  · rw [bend_eq hk hn (by rw [Nat.cast_succ]) (Set.right_mem_Icc.mpr hab)]
    exact_mod_cast hrc
  · apply lt_of_lt_of_le _ (hw.arc_start hl hh j i z Z)
    rw [show (U : ℝ) * (((k : ℝ) + 1) / 100 - k / 100) ^ 2 / 8 = U / 80000 by ring]
    exact_mod_cast hlm
  · apply lt_of_lt_of_le _ (hw.arc_end hl hh j i z Z)
    rw [show (U : ℝ) * (((k : ℝ) + 1) / 100 - k / 100) ^ 2 / 8 = U / 80000 by ring]
    exact_mod_cast hrm

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
