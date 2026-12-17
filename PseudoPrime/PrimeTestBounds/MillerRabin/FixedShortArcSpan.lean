/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcValue

/-! # Transferring endpoint margins to an entire interval of heights -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem height_weights {A B L : ℝ} (hA : A ≤ L) (hB : L ≤ B) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u * A + v * B = L := by
  rcases (hA.trans hB).eq_or_lt with h | h
  · exact
      ⟨1, 0, zero_le_one, le_rfl, by ring, by
        rw [one_mul, zero_mul, add_zero]
        exact le_antisymm hA (hB.trans h.ge)⟩
  have hp := sub_pos.mpr h
  refine
    ⟨(B - L) / (B - A), (L - A) / (B - A), div_nonneg (sub_nonneg.mpr hB) hp.le,
      div_nonneg (sub_nonneg.mpr hA) hp.le, ?_, ?_⟩
  · rw [← add_div, div_eq_iff hp.ne']
    ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hp.ne']
  ring

/-- If a moving comparison follows from an affine-height margin, it
suffices to check both endpoints with the curvature allowance. The
cutoff chord supplies the needed exponential bound at every height. -/
theorem arc_span {a d p q r s Z U A B C : ℝ} (had : a ≤ d) (hU : 0 ≤ U)
    (hc : ∀ t ∈ Set.Icc a d, Real.exp (t / 2) * ((p - q) * t + (r - s) + 2 * (p - q)) ≤ U)
    (hA : 100 ≤ A) (hB : 100 ≤ B) (hx : Real.exp a ≤ A ^ 2 * fixedShortCoeff A)
    (hy : Real.exp d ≤ B ^ 2 * fixedShortCoeff B)
    (ha : 2 * A + U * (d - a) ^ 2 / 8 < C + arcValue p q r s Z a)
    (hd : 2 * B + U * (d - a) ^ 2 / 8 < C + arcValue p q r s Z d)
    (ht :
      ∀ t ∈ Set.Icc a d,
        ∀ L : ℝ,
          Real.exp t ≤ fixedShortCutoff L →
            2 * L < C + arcValue p q r s Z t → SignedMassAbove L (fixedShortCutoff L)) :
    MassSpan SignedMassAbove A B := by
  intro L hl hi
  obtain ⟨u, v, hu, hv, hs, rfl⟩ := height_weights hl hi
  have hm := (convex_Icc a d) (Set.left_mem_Icc.mpr had) (Set.right_mem_Icc.mpr had) hu hv hs
  simp only [smul_eq_mul] at hm
  exact ht _ hm _ (fixedShort_chord hA hB hx hy hu hv hs) (arcValue_margin had hU hc ha hd hu hv hs)

namespace ShortRow

/-- The part of the moving margin independent of the cut. P bounds
the direct prefix, D and E are the two integral offsets, and l and h
are the slopes at the anchor and the support endpoint. -/
noncomputable def arcBase (a : ShortRow) (P D E l h : ℝ) : ℝ :=
  P + D + E + min (0.054 * a.test 12.1) (0.0936 * a.test 12.1) -
    0.049 * (|2 * l - 3 * a.test 12.1| + |2 * h|) -
    3 * ((a.G : ℝ) / a.W)

/-- For a cut within one affine piece the two moving primitives
combine into one main term. This converts the chord margin directly
into the signed mass comparison used by the criterion. -/
theorem Valid.arc_test {a : ShortRow} (ha : a.Valid) {t X L P D E l h p q r s Z : ℝ}
    (hrh : RiemannHypothesis) (hat : 12.1 ≤ t) (htb : t ≤ (a.s * a.n : ℕ) * (1 / 100 : ℝ))
    (hx : Real.exp t ≤ X) (hz : Z ≤ correctedPsiError t) (hf : 3 * a.test t = p * t + r)
    (hw : a.free t = q * t + s)
    (hl :
      LogCellLower (a.midSpline true) (Real.log (2 * Real.pi)) 12.1 t l p
        (D + cellMain p t (p * t + r)))
    (hr :
      LogCellLower (a.midSpline false) (Real.log (2 * Real.pi)) t ((a.s * a.n : ℕ) * (1 / 100 : ℝ))
        q h (E - cellMain q t (q * t + s)))
    (hp : P ≤ signedPairMass a.test X 179872)
    (hm : 2 * L < a.arcBase P D E l h + arcValue p q r s Z t) : SignedMassAbove L X := by
  apply ha.moving hrh hat htb ((Nat.floor_le (Real.exp_pos t).le).trans hx) hz hl hr hp
  rw [hf, hw]
  unfold arcBase arcValue cellMain at hm
  unfold cellMain
  rw [show (p - q) * t + (r - s) = p * t + r - (q * t + s) by ring] at hm
  linarith only [hm]

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
