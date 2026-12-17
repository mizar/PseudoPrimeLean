/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcPartial

/-! # Attaching the moving cell to its two fixed tails -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Extend a covered integral to any cut in the next affine piece.
D pays the whole piece's integrated error and the slope jump at a. -/
theorem LogCellLower.to_cut {a b t p d l q L D : ℝ} {f : ℝ → ℝ}
    (hl : LogCellLower f (Real.log (2 * Real.pi)) 12.1 a l q L) (hrh : RiemannHypothesis)
    (ha : 12.1 ≤ a) (ht : t ∈ Set.Icc a b) (hf : Set.EqOn f (fun x ↦ p * x + d) (Set.Icc a b))
    (hd :
      D ≤
        L - cellMain p a (f a) - 0.049 * cellRate p (f a) (f b) * (b - a) - 0.049 * |2 * (p - q)|) :
    LogCellLower f (Real.log (2 * Real.pi)) 12.1 t l p (D + cellMain p t (p * t + d)) := by
  have h :=
    hl.join (logCellLower_partial hrh ha le_rfl ht.1 ht.2 hf) ha ht.1
      (integratedPsiError_corrected hrh ha).le
  unfold LogCellLower at h ⊢
  rw [hf ht] at h ⊢
  dsimp only at h
  linarith only [h, hd]

/-- Extend a free integral backwards from b to any cut in the preceding
affine piece. E includes the whole piece's error and the jump at b. -/
theorem LogCellLower.from_cut {a b t c p d q h R E : ℝ} {f : ℝ → ℝ}
    (hr : LogCellLower f (Real.log (2 * Real.pi)) b c q h R) (hrh : RiemannHypothesis)
    (ha : 12.1 ≤ a) (ht : t ∈ Set.Icc a b) (hb : b ≤ c)
    (hf : Set.EqOn f (fun x ↦ p * x + d) (Set.Icc a b))
    (he :
      E ≤
        R + cellMain p b (f b) - 0.049 * cellRate p (f a) (f b) * (b - a) - 0.049 * |2 * (q - p)|) :
    LogCellLower f (Real.log (2 * Real.pi)) t c p h (E - cellMain p t (p * t + d)) := by
  have h' :=
    (logCellLower_partial hrh ha ht.1 ht.2 le_rfl hf).join hr ht.2 hb
      (integratedPsiError_corrected hrh ((ha.trans ht.1).trans ht.2)).le
  unfold LogCellLower at h' ⊢
  rw [hf ht] at h' ⊢
  dsimp only at h'
  linarith only [h', he]

/-- For a valid row both affine pieces on the active grid interval
can be used directly in the moving comparison. The prefix needs
only the anchor floor, independently of the logarithmic cutoff. -/
theorem ShortRow.Valid.arc_piece {w : ShortRow} (hw : w.Valid) {a b t l h p q r s D E P Z X L : ℝ}
    (hrh : RiemannHypothesis) (ha : 12.1 ≤ a) (hb : b ≤ (w.s * w.n : ℕ) * (1 / 100 : ℝ))
    (hf : Set.EqOn (w.midSpline true) (fun x ↦ p * x + r) (Set.Icc a b))
    (hg : Set.EqOn (w.midSpline false) (fun x ↦ q * x + s) (Set.Icc a b))
    (hp : P ≤ signedPairMass w.test 179871 179872) (ht : t ∈ Set.Icc a b) (hx : Real.exp t ≤ X)
    (hz : Z ≤ correctedPsiError t)
    (hl :
      LogCellLower (w.midSpline true) (Real.log (2 * Real.pi)) 12.1 t l p
        (D + cellMain p t (p * t + r)))
    (hr :
      LogCellLower (w.midSpline false) (Real.log (2 * Real.pi)) t ((w.s * w.n : ℕ) * (1 / 100 : ℝ))
        q h (E - cellMain q t (q * t + s)))
    (hm : 2 * L < w.arcBase P D E l h + arcValue p q r s Z t) : SignedMassAbove L X := by
  have ht0 : 0 ≤ t := le_trans (by norm_num only) (ha.trans ht.1)
  have hf' := hf ht
  have hg' := hg ht
  have he : gridLag (w.s * w.n) w.fine = w.node := funext hw.knot
  rw [ShortRow.mid_covered, ← he, cellSpline_passed (by norm_num only) ht0, ← hw.test_eq ht0] at hf'
  rw [hw.mid_free] at hg'
  apply hw.arc_test hrh (ha.trans ht.1) (ht.2.trans hb) hx hz hf' hg' hl hr _ hm
  apply hp.trans
  apply signedPairMass_mono
  have h0 := Nat.floor_le (Real.exp_pos 12.1).le
  rw [anchor_floor, Nat.cast_ofNat] at h0
  exact h0.trans ((Real.exp_le_exp.mpr (ha.trans ht.1)).trans hx)

end PseudoPrime.PrimeTestBounds.MillerRabin
