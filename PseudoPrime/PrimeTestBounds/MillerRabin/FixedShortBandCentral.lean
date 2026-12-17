/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRun
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandAccept

/-! # Central correction from the scaled terminal states -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Compare the scaled correction at the origin against the
fourth power of the frequency without interval division. -/
def BandBox.central (p : BandBox) (w : ShortRow) (q : BandPhase) : Bool :=
  let z := w.bandRun p.root q 0 1600
  let M := bandSub (bandMul (p.constant w) z.v)
    (bandMul (bandMul (p.correction w) p.root) z.u)
  let B := bandMul p.root p.root
  decide (-B.lower ≤ M.lower ∧ M.upper ≤ B.lower)

private theorem central_abs {I J : Analysis.IntegerInterval} {x y : ℝ}
    (hi : I.Contains bandScale x) (hj : J.Contains bandScale y)
    (h : -J.lower ≤ I.lower ∧ I.upper ≤ J.lower) : |x| ≤ y := by
  have hx := Analysis.interval_contains_of_bounds (S := ⟨-J.lower, J.lower⟩)
    (by decide : 0 < bandScale) h.1 h.2 hi
  apply le_trans _ hj.1
  rw [abs_le, ← neg_div, ← Int.cast_neg]
  exact hx

/-- The scaled coordinates evaluate the numerator of the signed
correction exactly. At zero the knot argument is also zero. -/
theorem ShortRow.band_at_zero (w : ShortRow) (a c d : ℝ) :
    c * (w.bandAt a 0).v - d * a ^ 2 * (w.bandAt a 0).u =
      bandCorrection w.mainTest a c d 0 * (a ^ 2 * a ^ 2) := by
  simp only [bandAt, bandState, Nat.cast_zero, zero_div, bandCorrection, bandResponse]
  ring

/-- The two integer tests for the root bracket and the rotation
justify the real correction bound at the origin of a low row. -/
theorem BandBox.Valid.central_bound {p : BandBox} {w : ShortRow} {a : ℝ}
    (hp : p.Valid w (a ^ 2)) (hw : w.Valid) (hl : w.s * w.n = 1600)
    {q : BandPhase} {l r : ℚ} (hq : q.check l r) (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ))
    (h : p.central w q) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    |bandCorrection w.mainTest a c d 0| ≤ 1 := by
  obtain ⟨hc, hs⟩ := BandPhase.bounds hq ha
  have h0 : 0 < l := (of_decide_eq_true hq).1
  have h1 : 0 < a := lt_of_lt_of_le (by exact_mod_cast h0) ha.1
  have ht := hw.band_run hl h1.ne' hp.1 hc hs 0 1600 rfl
  have hm := band_sub (band_mul hp.constant_mem ht.2.2.1)
    (band_mul (band_mul hp.correction_mem hp.1) ht.1)
  have he := central_abs hm (band_mul hp.1 hp.1) (of_decide_eq_true h)
  have h2 := mul_pos (sq_pos_of_pos h1) (sq_pos_of_pos h1)
  rw [ShortRow.band_at_zero, abs_mul, abs_of_pos h2] at he
  exact le_of_mul_le_mul_right (he.trans_eq (one_mul _).symm) h2

end PseudoPrime.PrimeTestBounds.MillerRabin
