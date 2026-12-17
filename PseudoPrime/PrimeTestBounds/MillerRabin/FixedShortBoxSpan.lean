/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxCell

/-! # From the corrected psi ticks to a fixed signed mass span -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate the corrected boundary exactly at log m. This is also
valid when m is a prime power, since the prefix includes m. -/
theorem CorrectedBoundary.at_integer {m : ℕ} {z : ℤ} (h : CorrectedBoundary m z) (hm : 0 < m) :
    ((-(z : ℚ) / 1000 : ℚ) : ℝ) ≤ correctedPsiError (Real.log m) := by
  push_cast
  exact
    h.at_log hm le_rfl (Real.log_le_log (Nat.cast_pos.mpr hm) (le_add_of_nonneg_right zero_le_one))

/-- A fixed cutoff needs one strict comparison at the right height.
The left height controls the cutoff and the signed mass is monotone
in both parameters. The window encloses log m and its half exponential. -/
theorem ShortRow.Valid.box_span {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100)
    (hrh : RiemannHypothesis) {m : ℕ} {z d : ℤ} {l h a b : ℚ}
    (hp : (w.arcPrefix z : ℝ) ≤ signedPairMass w.test 179871 179872) (hc : CutWindow m l h a b)
    (hz : CorrectedBoundary m d) (k j i : ℕ) (A B : ℚ) (s : ℕ) (hm : 0 < m) (hj : 1210 + j + 1 = k)
    (hi : k + 1 + i = 2099) (ha : (k : ℚ) / 100 ≤ a) (hb : b ≤ ((k : ℚ) + 1) / 100) (hA : 0 < A)
    (hcut :
      Analysis.rationalLogIntervalCheck (1 + A / (5569 / 1000)) s 32 0
          ((2713 / 10000 - m / A ^ 2) * A / (361 / 125)) =
        true)
    (hcheck : 2 * B < w.boxBase k j i z + w.boxMinimum k l h a b (-(d : ℚ) / 1000)) :
    MassSpan SignedMassAbove A B := by
  have hs := hw.box_cut hl hrh hp hc k j i _ B hm (hz.at_integer hm) hj hi ha hb hcheck
  have hpA : 0 < (A : ℝ) := Rat.cast_pos.mpr hA
  have hx : (m : ℝ) ≤ fixedShortCutoff A := by
    have hlog := (Analysis.rationalLogIntervalCheck_sound hcut).2
    push_cast at hlog
    have hh : (m : ℝ) / (A : ℝ) ^ 2 ≤ fixedShortCoeff A := by
      unfold fixedShortCoeff
      rw [show (5.569 : ℝ) = 5569 / 1000 by norm_num only, le_sub_comm, div_mul_eq_mul_div,
        div_le_iff₀ hpA]
      linarith only [hlog]
    apply le_trans _ (le_max_right _ _)
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hpA)).mp (hh.trans (le_max_right _ _))
  intro L hl' hu
  exact hs.cell hpA hl' hu hx

end PseudoPrime.PrimeTestBounds.MillerRabin
