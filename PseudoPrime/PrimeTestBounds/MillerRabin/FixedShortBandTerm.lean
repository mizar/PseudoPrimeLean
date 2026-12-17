/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandHorner

/-! # Directed evaluation of a signed correction term -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The denominator common to both terminal equations at rate j. -/
def BandBox.denominator (p : BandBox) (j : ℕ) :=
  (bandRound (bandRateQ j ^ 2)).add p.root

/-- The second residual is the difference of the scaled central
values divided by the squared frequency. -/
theorem BandOrigin.Valid.second_mem {o : BandOrigin} {w : ShortRow} {a c d : ℝ}
    (h : o.Valid w a c d) {p : BandBox} (hp : p.Valid w (a ^ 2))
    (hl : 0 < p.root.lower) :
    let u := bandSolve w.mainTest a 16
    (bandMul (bandSub o.second o.first) (bandInv p.root)).Contains bandScale
      (a ^ 2 * bandSolve u a 16 0 - u 0) := by
  have hr := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hl)
    (Int.cast_pos.mpr (by decide : 0 < bandScale))) hp.1.1
  have hz := band_mul (band_sub h.second h.first) (band_inv hp.1 hl)
  simp only [ShortRow.bandAt, bandState, Nat.cast_zero, zero_div] at hz
  convert! hz using 1
  rw [← div_eq_mul_inv, eq_div_iff hr.ne']
  ring

/-- The two applications of the centered recurrence, with outward
rounding after each product. -/
def BandBox.term (p : BandBox) (o : BandOrigin) (w : ShortRow) (j : ℕ) :=
  let x := bandSub o.first (bandRound 1)
  let y := bandMul (bandSub o.second o.first) (bandInv p.root)
  let r := bandRound (2 / bandRateQ j)
  let z := bandInv (p.denominator j)
  let h := bandMul ((w.bandMainTerm j).add (bandMul r x)) z
  let k := bandMul (h.add (bandMul r y)) z
  bandSub (bandMul (p.constant w) k) (bandMul (p.correction w) h)

/-- The computed interval contains the exact jth contribution,
provided the root and both denominators have positive lower ticks. -/
theorem BandBox.Valid.term_mem {p : BandBox} {w : ShortRow} {a : ℝ}
    (hp : p.Valid w (a ^ 2)) {o : BandOrigin}
    (ho : o.Valid w a (w.bandC (a ^ 2)) (-2 * w.bandC (a ^ 2) * w.bandU (a ^ 2)))
    (hw : w.Valid) (hl : 0 < p.root.lower) (j : ℕ) (hz : 0 < (p.denominator j).lower) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    (p.term o w j).Contains bandScale (bandGammaTerm w a c d j) := by
  have hr := band_round (2 / bandRateQ j)
  have hh := band_round (bandRateQ j ^ 2)
  have h1 := band_round 1
  rw [Rat.cast_div, Rat.cast_ofNat, band_rate_cast] at hr
  rw [Rat.cast_pow, band_rate_cast] at hh
  rw [Rat.cast_one] at h1
  have hx := band_sub ho.first h1
  simp only [ShortRow.bandAt, bandState, Nat.cast_zero, zero_div] at hx
  have hy := ho.second_mem hp hl
  have hi := band_inv (Analysis.IntegerInterval.add_contains hh hp.1) hz
  have hu := band_mul (Analysis.IntegerInterval.add_contains (hw.band_main_term j)
    (band_mul hr hx)) hi
  have hv := band_mul (Analysis.IntegerInterval.add_contains hu (band_mul hr hy)) hi
  convert! band_sub (band_mul hp.constant_mem hv) (band_mul hp.correction_mem hu) using 1
  unfold bandGammaTerm
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
