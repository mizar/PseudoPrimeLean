/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxCost

/-! # Composing an integer cut with the two fixed tails -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- One logarithmic and one square-root enclosure for the integer
cut m. All bounds used in the signed mass test are inclusive. -/
def CutWindow (m : ℕ) (l h a b : ℚ) : Prop :=
  (l : ℝ) ≤ Real.sqrt m ∧ Real.sqrt m ≤ h ∧ (a : ℝ) ≤ Real.log m ∧ Real.log m ≤ b

/-- Check a window by a rational logarithm certificate and two
squarings. Nonnegativity of both root bounds fixes their signs. -/
theorem cut_window (m j : ℕ) (l h a b : ℚ) (hl : 0 ≤ l) (hh : 0 ≤ h) (hlm : l ^ 2 ≤ (m : ℚ))
    (hmh : (m : ℚ) ≤ h ^ 2) (he : Analysis.rationalLogIntervalCheck m j 32 a b = true) :
    CutWindow m l h a b := by
  have hp := Analysis.rationalLogIntervalCheck_sound he
  rw [Rat.cast_natCast] at hp
  exact
    ⟨(Real.le_sqrt (Rat.cast_nonneg.mpr hl) (Nat.cast_nonneg m)).mpr (by exact_mod_cast hlm),
      Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hh, by exact_mod_cast hmh⟩, hp⟩

/-- If m is an integer beyond the direct prefix, evaluate the moving
estimate at log m itself. A signed lower bound for psi and a single
rational comparison then suffice up to height B. -/
theorem ShortRow.Valid.box_cut {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100)
    (hrh : RiemannHypothesis) {m : ℕ} {z : ℤ} {l h a b : ℚ}
    (hp : (w.arcPrefix z : ℝ) ≤ signedPairMass w.test 179871 179872) (hc : CutWindow m l h a b)
    (k j i : ℕ) (Z B : ℚ) (hm : 0 < m) (hz : (Z : ℝ) ≤ correctedPsiError (Real.log m))
    (hj : 1210 + j + 1 = k) (hi : k + 1 + i = 2099) (ha : (k : ℚ) / 100 ≤ a)
    (hb : b ≤ ((k : ℚ) + 1) / 100) (hcheck : 2 * B < w.boxBase k j i z + w.boxMinimum k l h a b Z) :
    SignedMassAbove B m := by
  obtain ⟨hlr, hhr, hla, hhb⟩ := hc
  have h1 := (Rat.cast_le (K := ℝ)).mpr ha
  have h2 := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at h1 h2
  have ht : Real.log m ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100) :=
    ⟨h1.trans hla, hhb.trans h2⟩
  have hk : 1210 ≤ k := hj ▸ Nat.le_add_right 1210 (j + 1)
  have hh : k + 1 < 2100 := (Nat.le_add_right _ _).trans_lt (hi.trans_lt (by decide))
  have hn : k < w.s * w.n := hl.symm ▸ Nat.lt_of_succ_lt hh
  have ha0 : (12.1 : ℝ) ≤ k / 100 := by
    have h0 : (1210 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h0]
  have hb0 : ((k : ℝ) + 1) / 100 ≤ (w.s * w.n : ℕ) * (1 / 100 : ℝ) := by
    have h0 : (k : ℝ) + 1 < 2100 := by exact_mod_cast hh
    rw [hl, Nat.cast_ofNat]
    linarith only [h0]
  refine
    hw.arc_piece hrh ha0 hb0 (ShortRow.arc_line true hn) (ShortRow.arc_line false hn) hp ht
      (Real.exp_log (Nat.cast_pos.mpr hm)).le hz (hw.arc_left hl hrh hj (hl ▸ hn) ht)
      (hw.arc_right hl hrh hk hi ht) ?_
  exact
    lt_of_lt_of_le (by exact_mod_cast hcheck)
      (add_le_add (hw.box_base hl hh j i z) (ShortRow.box_minimum_le hm w k Z hlr hhr hla hhb))

end PseudoPrime.PrimeTestBounds.MillerRabin
