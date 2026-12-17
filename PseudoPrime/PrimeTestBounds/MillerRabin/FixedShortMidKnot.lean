/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMovingCut
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary

/-! # Discrete middle comparisons at exact hundredth knots -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- At a knot k strictly inside the middle tail, use j + 1 covered
segments and i + 1 free segments. Both outer and both inner slopes
come from the integer row. Only the scalar comparison remains. -/
theorem Valid.at_cut {a : ShortRow} (ha : a.Valid) (hl : a.s * a.n = 2100) (hrh : RiemannHypothesis)
    {X U P Z : ℝ} (k j i : ℕ) (hj : 1210 + j + 1 = k) (hi : k + i = 2099)
    (hx : (⌊Real.exp (k / 100)⌋₊ : ℝ) ≤ X) (hz : Z ≤ correctedPsiError (k / 100))
    (hp : P ≤ signedPairMass a.test X 179872)
    (hmargin :
      let w := (a.W : ℝ)
               let x := (a.lag 1210 : ℝ) / w
               let y := (a.lag k : ℝ) / w
               let z := (a.tailNode 3 k : ℝ) / w
               2 * U + 3 * ((a.G : ℝ) / w) <
        P + (a.midSum true 1210 j : ℝ) / gammaScale / w +
            (a.midSum false k i : ℝ) / gammaScale / w +
            min (0.054 * x) (0.0936 * x) +
            2 * Z * (3 * y - z) -
          0.049 *
            (|2 * (a.midSlope true 1210 / w) - 3 * x| +
              |2 * (a.midSlope true (1210 + j) / w) - 3 * y| +
              |2 * (a.midSlope false k / w) - z| +
              |2 * (a.midSlope false 2099 / w)|)) :
    SignedMassAbove U X := by
  have hlo : 1210 ≤ k := hj ▸ Nat.le_add_right 1210 (j + 1)
  have hhi : k < 2100 := Nat.lt_succ_of_le ((Nat.le_add_right k i).trans hi.le)
  have hat : 12.1 ≤ (k : ℝ) / 100 := by
    have h : (1210 : ℝ) ≤ k := by exact_mod_cast hlo
    linarith only [h]
  have htb : (k : ℝ) / 100 ≤ (a.s * a.n : ℕ) * (1 / 100 : ℝ) := by
    have h : (k : ℝ) < 2100 := by exact_mod_cast hhi
    rw [hl, Nat.cast_ofNat]
    linarith only [h]
  have he : (1210 + j).succ = k := hj
  have hl' := ha.mid_sum hl hrh true 1210 j le_rfl (Nat.lt_of_succ_lt (he.symm ▸ hhi))
  have hr' := ha.mid_sum hl hrh false k i hlo (hi.trans_lt (by decide))
  rw [← Nat.cast_succ, he, show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at hl'
  rw [hi,
    show ((↑(2099 : ℕ) : ℝ) + 1) / 100 = (a.s * a.n : ℕ) * (1 / 100 : ℝ)
      by
      rw [hl]
      norm_num only] at hr'
  apply ha.moving hrh hat htb hx hz hl' hr' hp
  have hk : k < a.s * a.n := hl.symm ▸ hhi
  have hx0 := a.test_knot (hlo.trans_lt hk)
  rw [Nat.cast_ofNat] at hx0
  rw [show (12.1 : ℝ) = 1210 / 100 by norm_num only, hx0, a.test_knot hk, ha.free_knot hk]
  exact hmargin

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
