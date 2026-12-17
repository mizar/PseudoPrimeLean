/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBounds

/-! # Propagate enclosures along the main spline -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The exact zero state represented at the common integer scale. -/
def bandEnd : BandBounds :=
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

namespace ShortRow

/-- Enclose the normalized integer lag at knot k. -/
def bandNode (w : ShortRow) (k : ℕ) :=
  Analysis.roundedConstant bandScale (w.lag k) w.W

/-- Propagate the right enclosure to knot k with the signed
driving slope computed from two enclosed knots. -/
def bandStep (w : ShortRow) (R : Analysis.IntegerInterval) (p : BandPhase) (k : ℕ)
    (z : BandBounds) :=
  let b := w.bandNode (k + 1)
  let m := bandMul (bandRound 100) (bandSub b (w.bandNode k))
  z.back R (bandRound (1 / 100)) p b m

/-- The zero state propagated over n cells starting at k.
The terminal index must be 1600 for the enclosure theorem. -/
def bandRun (w : ShortRow) (R : Analysis.IntegerInterval) (p : BandPhase) (k : ℕ) : ℕ → BandBounds
  | 0 => bandEnd
  | n + 1 => w.bandStep R p k (w.bandRun R p (k + 1) n)

/-- Positivity of the row energy justifies division at every knot. -/
theorem Valid.band_node {w : ShortRow} (hw : w.Valid) (k : ℕ) :
    (w.bandNode k).Contains bandScale (w.node k) := by
  have h :=
    Analysis.roundedConstant_contains (G := bandScale) (p := w.lag k) (by decide) (d := w.W)
      (by exact_mod_cast hw.positive)
  rw [Int.cast_natCast] at h
  exact h

/-- A single step uses the same common rotation at every knot. -/
theorem Valid.band_step_covers {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600)
    {R : Analysis.IntegerInterval} {p : BandPhase} {a : ℝ} (ha : a ≠ 0)
    (hr : R.Contains bandScale (a ^ 2)) (hc : p.cosine.Contains bandScale (Real.cos (a / 100)))
    (hs : p.ratio.Contains bandScale (Real.sin (a / 100) / a)) {k : ℕ} (hk : k < 1600)
    {z : BandBounds} (hz : z.Covers (w.bandAt a (k + 1))) :
    (w.bandStep R p k z).Covers (w.bandAt a k) := by
  have h := band_round (1 / 100)
  have d := band_round 100
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  rw [Rat.cast_ofNat] at d
  rw [hw.band_step hl ha hk]
  exact
    hz.back hr h hc hs (hw.band_node (k + 1))
      (band_mul d (band_sub (hw.band_node (k + 1)) (hw.band_node k)))

/-- Backward induction certifies the four enclosures for every
suffix ending at the terminal knot, including the full run to zero. -/
theorem Valid.band_run {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600)
    {R : Analysis.IntegerInterval} {p : BandPhase} {a : ℝ} (ha : a ≠ 0)
    (hr : R.Contains bandScale (a ^ 2)) (hc : p.cosine.Contains bandScale (Real.cos (a / 100)))
    (hs : p.ratio.Contains bandScale (Real.sin (a / 100) / a)) (k n : ℕ) (hn : k + n = 1600) :
    (w.bandRun R p k n).Covers (w.bandAt a k) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at hn
    subst k
    rw [band_at_end, bandRun]
    norm_num only [BandBounds.Covers, bandEnd, Analysis.IntegerInterval.Contains, bandScale,
      and_self]
  | succ n ih =>
    rw [bandRun]
    have hk : k < 1600 := hn ▸ Nat.lt_add_of_pos_right (Nat.succ_pos n)
    exact
      hw.band_step_covers hl ha hr hc hs hk
        (ih (k + 1)
          (by
            rw [Nat.add_right_comm, Nat.add_assoc]; exact hn))

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
