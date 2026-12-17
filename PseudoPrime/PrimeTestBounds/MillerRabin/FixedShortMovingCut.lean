/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPsiError
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowTransfer

/-! # Signed comparisons with a variable logarithmic cutoff -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- A lower bound on the shifted psi error at a moving cut suffices.
The two splines are evaluated at the cut, with their difference
charged against Z. The two cell estimates retain their outer slopes. -/
theorem Valid.moving {a : ShortRow} (ha : a.Valid) {t X U p q r s L R P Z : ℝ}
    (hrh : RiemannHypothesis) (hat : 12.1 ≤ t) (htb : t ≤ (a.s * a.n : ℕ) * (1 / 100 : ℝ))
    (hx : (⌊Real.exp t⌋₊ : ℝ) ≤ X) (hz : Z ≤ correctedPsiError t)
    (hl : LogCellLower (a.midSpline true) (Real.log (2 * Real.pi)) 12.1 t p q L)
    (hr :
      LogCellLower (a.midSpline false) (Real.log (2 * Real.pi)) t ((a.s * a.n : ℕ) * (1 / 100 : ℝ))
        r s R)
    (hp : P ≤ signedPairMass a.test X 179872)
    (hmargin :
      2 * U + 3 * ((a.G : ℝ) / a.W) <
        P + L + R + min (0.054 * a.test 12.1) (0.0936 * a.test 12.1) +
            2 * Z * (3 * a.test t - a.free t) -
          0.049 *
            (|2 * p - 3 * a.test 12.1| + |2 * q - 3 * a.test t| + |2 * r - a.free t| + |2 * s|)) :
    SignedMassAbove U X := by
  have hh : (0 : ℝ) < 1 / 100 := by norm_num only
  have h0 : (0 : ℝ) ≤ 12.1 := by norm_num only
  have hlog :
    (a.s * a.n : ℕ) * (1 / 100 : ℝ) ≤
      Real.log (⌊Real.exp ((a.s * a.n : ℕ) * (1 / 100 : ℝ))⌋₊ + 1 : ℕ) := by
    apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have he : gridLag (a.s * a.n) a.fine = a.node := funext ha.knot
  rw [mid_covered, ← he] at hl
  rw [ha.mid_free, ← free_eq ha] at hr
  rw [ha.prefix, show 179872 = ⌊Real.exp 12.1⌋₊ + 1 by rw [anchor_floor]] at hp
  rw [ha.test_eq h0, ha.test_eq (h0.trans hat), ← free_eq ha] at hmargin
  rw [← shiftedPsiError_corrected] at hz
  refine
    signedMassAbove_of_grid hh ha.mass_pos (Nat.succ_pos _) hlog ((ha.margin hmargin).trans_le ?_)
  refine
    signedPairMass_cells hat htb hx
      (fun u hu ↦ cellSpline_unknown_le hh ((h0.trans hat).trans hu.1) _ a.fine)
      (cellSpline_unknown_end hh _ a.fine) (fun u hu ↦ (integratedPsiError_corrected hrh hu.1).le)
      (hl.congr hat fun u hu ↦ cellSpline_passed hh (h0.trans hu.1) _ a.fine) hr hp ?_ hz
  rw [shiftedPsiError_corrected]
  exact covered_anchor_le _

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
