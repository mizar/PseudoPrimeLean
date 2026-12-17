/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandInv
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandFinite

/-! # Horner enclosures for the main gamma polynomial -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Spectral tick enclosure of a finite sequence of signed drops,
starting at knot k and weighted by consecutive powers of the ratio. -/
def ShortRow.bandHorner (w : ShortRow) (q : Analysis.IntegerInterval) (k : ℕ) :
    ℕ → Analysis.IntegerInterval
  | 0 => bandRound 0
  | n + 1 =>
    (bandSub (w.bandNode k) (w.bandNode (k + 1))).add (bandMul q (w.bandHorner q (k + 1) n))

/-- The normalized lag identities turn the recursive enclosure
into the exact geometric sum for any number of cells. -/
theorem ShortRow.Valid.band_horner {w : ShortRow} (hw : w.Valid) {q : Analysis.IntegerInterval}
    {x : ℝ} (hq : q.Contains bandScale x) (k n : ℕ) :
    (w.bandHorner q k n).Contains bandScale
      (∑ i ∈ Finset.range n, gridDrop (w.s * w.n) w.fine (k + i) * x ^ i) := by
  induction n generalizing k with
  | zero =>
    rw [bandHorner, Finset.sum_range_zero]
    simpa only [Rat.cast_zero] using band_round 0
  | succ n
    ih =>
    rw [bandHorner, Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, add_comm (∑ _ ∈ _, _)]
    have hd :
      (bandSub (w.bandNode k) (w.bandNode (k + 1))).Contains bandScale
        (gridDrop (w.s * w.n) w.fine k) := by
      rw [gridDrop, hw.knot, hw.knot]
      exact band_sub (hw.band_node k) (hw.band_node (k + 1))
    convert! Analysis.IntegerInterval.add_contains hd (band_mul hq (ih (k + 1))) using 1
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_right_comm k 1 i, Nat.add_assoc, pow_succ]
    ring

/-- Rational rate of the jth gamma term. -/
def bandRateQ (j : ℕ) : ℚ :=
  1 / 2 + 2 * (j : ℚ)

/-- Rational and real rates agree under the canonical cast. -/
theorem band_rate_cast (j : ℕ) : (bandRateQ j : ℝ) = gridGammaRate j := by
  simp only [bandRateQ, gridGammaRate, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_mul, Rat.cast_natCast]

/-- Apply the geometrical prefactor after summing the signed drops. -/
def ShortRow.bandMainTerm (w : ShortRow) (j : ℕ) :=
  let q := bandRatio j
  bandMul (bandMul (bandRound (200 / bandRateQ j ^ 2)) (bandSub (bandRound 1) q))
    (w.bandHorner q 0 (w.s * w.n))

/-- Certified enclosure of a single main gamma term on any valid row. -/
theorem ShortRow.Valid.band_main_term {w : ShortRow} (hw : w.Valid) (j : ℕ) :
    (w.bandMainTerm j).Contains bandScale (gridGammaTerm (w.s * w.n) w.fine j) := by
  have h := hw.band_horner (band_ratio j) 0 (w.s * w.n)
  simp only [Nat.zero_add] at h
  have hs := band_round (200 / bandRateQ j ^ 2)
  have ho := band_round 1
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, band_rate_cast] at hs
  rw [Rat.cast_one] at ho
  convert! band_mul (band_mul hs (band_sub ho (band_ratio j))) h using 1
  unfold gridGammaTerm
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
