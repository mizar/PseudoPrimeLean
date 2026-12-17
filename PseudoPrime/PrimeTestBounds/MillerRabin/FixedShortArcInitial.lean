/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcSum

/-! # The initial moving piece at the direct-sum anchor -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- On the first cell there is no preceding slope jump. Use its
complete tick and remove the primitive at the right endpoint. -/
noncomputable def arcInitial (w : ShortRow) (k : ℕ) : ℝ :=
  w.arcSum true k 0 -
    cellMain (w.arcSlope true k) (((k : ℝ) + 1) / 100) (w.midSpline true (((k : ℝ) + 1) / 100))

private theorem initial_left {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100)
    (hrh : RiemannHypothesis) {k : ℕ} (hk : k = 1210) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    let p := w.arcSlope true k
    LogCellLower (w.midSpline true) (Real.log (2 * Real.pi)) 12.1 t (w.arcSlope true 1210) p
      (w.arcInitial k + cellMain p t (p * t + w.arcIntercept true k)) := by
  have hn : k < w.s * w.n := by
    rw [hl, hk]; decide
  have he : (k : ℝ) / 100 = 12.1 := by
    rw [hk]; norm_num only
  have h :
    LogCellLower (w.midSpline true) (Real.log (2 * Real.pi)) 12.1 (k / 100) (w.arcSlope true 1210)
      (w.arcSlope true k) 0 := by
    rw [he, hk]
    simp only [LogCellLower, logCellMass, Finset.Ioc_self, Finset.sum_empty, sub_self, add_zero,
      le_refl]
  apply h.to_cut hrh he.ge ht (arc_line true hn)
  have h' := tick_cost hw true (hl ▸ hn : k < 2100) hl
  rw [sub_self, mul_zero, abs_zero, mul_zero]
  dsimp only [arcInitial, arcSum, arcSlope, midSum] at h' ⊢
  linarith only [h']

/-- The initial grid cell supplies a signed mass span. The logarithmic
cuts a and b may lie strictly inside the cell. Check the exponential
cutoffs and the two margins with the same curvature bound and psi price.
Every intermediate height then follows by the chord estimates. -/
theorem Valid.arc_initial {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100)
    (hrh : RiemannHypothesis) {a b A B P Z U : ℝ} (k i : ℕ) (hj : k = 1210) (hi : k + 1 + i = 2099)
    (ha : (k : ℝ) / 100 ≤ a) (hab : a ≤ b) (hb : b ≤ ((k : ℝ) + 1) / 100)
    (hp : P ≤ signedPairMass w.test 179871 179872) (hz : ∀ t ∈ Set.Icc a b, Z ≤ correctedPsiError t)
    (hA : 100 ≤ A) (hB : 100 ≤ B) (hx : Real.exp a ≤ A ^ 2 * fixedShortCoeff A)
    (hy : Real.exp b ≤ B ^ 2 * fixedShortCoeff B) (hU : 0 ≤ U)
    (hcheck :
      let p := w.arcSlope true k
      let q := w.arcSlope false k
      let r := w.arcIntercept true k
      let s := w.arcIntercept false k
      let C :=
        w.arcBase P (w.arcInitial k) (w.arcRight k i) (w.arcSlope true 1210) (w.arcSlope false 2099)
      (∀ t ∈ Set.Icc a b, Real.exp (t / 2) * ((p - q) * t + (r - s) + 2 * (p - q)) ≤ U) ∧
        2 * A + U * (b - a) ^ 2 / 8 < C + arcValue p q r s Z a ∧
        2 * B + U * (b - a) ^ 2 / 8 < C + arcValue p q r s Z b) :
    MassSpan SignedMassAbove A B := by
  obtain ⟨hc, h1, h2⟩ := hcheck
  refine arc_span hab hU hc hA hB hx hy h1 h2 ?_
  intro t ht L hcut hm
  have hk : 1210 ≤ k := hj.ge
  have hh := (Nat.le_add_right (k + 1) i).trans hi.le
  have hn : k < w.s * w.n := hl.symm ▸ (hh.trans (by decide : 2099 ≤ 2100))
  have ha0 : (12.1 : ℝ) ≤ k / 100 := by
    have h : (1210 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h]
  have hb0 : ((k : ℝ) + 1) / 100 ≤ (w.s * w.n : ℕ) * (1 / 100 : ℝ) := by
    have h : (k : ℝ) + 1 ≤ 2099 := by exact_mod_cast hh
    rw [hl, Nat.cast_ofNat]
    linarith only [h]
  have ht' := Set.Icc_subset_Icc ha hb ht
  exact
    hw.arc_piece hrh ha0 hb0 (arc_line true hn) (arc_line false hn) hp ht' hcut (hz t ht)
      (initial_left hw hl hrh hj ht') (hw.arc_right hl hrh hk hi ht') hm

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
