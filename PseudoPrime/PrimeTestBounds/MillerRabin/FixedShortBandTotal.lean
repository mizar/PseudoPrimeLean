/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTerm

/-! # The correction at zero and its twelve-term gamma enclosure -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace BandBox

/-- Undo the two frequency scalings in the correction at the origin. -/
def center (p : BandBox) (o : BandOrigin) (w : ShortRow) :=
  let h := bandInv p.root
  let u := bandMul o.first h
  let v := bandMul (bandMul o.second h) h
  bandSub (bandMul (p.constant w) v) (bandMul (p.correction w) u)

/-- The central correction used in the conductor and gamma terms
belongs to a single interval on the whole root bracket. -/
theorem Valid.center_mem {p : BandBox} {w : ShortRow} {a : ℝ} (hp : p.Valid w (a ^ 2))
    {o : BandOrigin} (ho : o.Valid w a (w.bandC (a ^ 2)) (-2 * w.bandC (a ^ 2) * w.bandU (a ^ 2)))
    (hl : 0 < p.root.lower) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    (p.center o w).Contains bandScale (bandCorrection w.mainTest a c d 0) := by
  have hr :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hl) (Int.cast_pos.mpr (by decide : 0 < bandScale)))
      hp.1.1
  have hi := band_inv hp.1 hl
  have hu := band_mul ho.first hi
  have hv := band_mul (band_mul ho.second hi) hi
  simp only [ShortRow.bandAt, bandState, Nat.cast_zero, zero_div] at hu hv
  rw [mul_right_comm, mul_inv_cancel₀ hr.ne', one_mul] at hu
  rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring, mul_assoc (a ^ 2) (a ^ 2),
    mul_right_comm (a ^ 2) _ (a ^ 2)⁻¹, mul_inv_cancel₀ hr.ne', one_mul, mul_right_comm,
    mul_inv_cancel₀ hr.ne', one_mul] at hv
  simpa only [center, bandCorrection, bandResponse, neg_mul, sub_eq_add_neg] using
    band_sub (band_mul hp.constant_mem hv) (band_mul hp.correction_mem hu)

/-- Starting at the digamma contribution, accumulate n correction terms. -/
def total (p : BandBox) (o : BandOrigin) (w : ShortRow) : ℕ → Analysis.IntegerInterval
  | 0 => bandMul (bandHull (-5.37218344) (-5.37218340)) (p.center o w)
  | n + 1 => (p.total o w n).add (p.term o w n)

/-- The shared baseline and each recurrence term are enclosed
independently. Addition then gives the full finite value. -/
theorem Valid.total_mem {p : BandBox} {w : ShortRow} {a : ℝ} (hp : p.Valid w (a ^ 2))
    {o : BandOrigin} (ho : o.Valid w a (w.bandC (a ^ 2)) (-2 * w.bandC (a ^ 2) * w.bandU (a ^ 2)))
    (hw : w.Valid) (hl : 0 < p.root.lower) (n : ℕ) (hz : ∀ j < n, 0 < (p.denominator j).lower) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    (p.total o w n).Contains bandScale
      (bandBaseline * bandCorrection w.mainTest a c d 0 +
        ∑ j ∈ Finset.range n, bandGammaTerm w a c d j) := by
  induction n with
  | zero =>
    dsimp only
    rw [Finset.sum_range_zero, add_zero, total]
    apply band_mul _ (hp.center_mem ho hl)
    apply band_hull
    · exact le_trans (by norm_num only) grid_gamma_baseline.1
    · exact le_trans grid_gamma_baseline.2 (by norm_num only)
  | succ n ih =>
    dsimp only
    rw [Finset.sum_range_succ, ← add_assoc, total]
    exact
      Analysis.IntegerInterval.add_contains (ih (fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)))
        (hp.term_mem ho hw hl n (hz n (Nat.lt_succ_self n)))

end BandBox

end PseudoPrime.PrimeTestBounds.MillerRabin
