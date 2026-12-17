/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCenter

/-! # Interval rules for uniform triples near a zero band -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The uniform triples in a closed interval admit a rejecting prime
at the corrected cutoff under GRH. The ordinary and band arguments
can be joined before combining with the nonuniform cases. -/
def UniformCell (a b : ℝ) : Prop :=
  ∀ n : ℕ,
    1 < n →
      Odd n →
      a ≤ Real.log n →
      Real.log n ≤ b →
      UniformKorseltTriple n →
      AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
      HasRejectingPrime n (fixedShortCutoff (Real.log n))

/-- Adjacent uniform comparisons cover their union, including the joint endpoint. -/
theorem UniformCell.join {a b c : ℝ} (h : UniformCell a b) (k : UniformCell b c) :
    UniformCell a c := by
  intro n hn ho hl hu
  rcases le_total (Real.log n) b with ht | ht
  · exact h n hn ho hl ht
  exact k n hn ho ht hu

/-- A positive triple margin proves the uniform case directly. Use
the smallest cutoff on the interval and its largest log conductor. -/
theorem UniformCell.of_score {a b : ℝ} {m : ℕ} {u : ShortRow} (ha : 0 < a)
    (hx : (m : ℝ) ≤ fixedShortCutoff a) (h : u.LowBound 3 m (2 * b)) : UniformCell a b := by
  intro n hn ho hl hu ht hg
  exact (h.triple.cell ha hl hu hx).witness hn ho ht hg

/-- Two auxiliary tests sandwich a reflected zero count, with a gap
between the possible even integer bounds. The spectral inequalities need
only hold where the given main cap allows a reflected pair. -/
def BandAux (u : ℝ → ℝ) (a b X C : ℝ) : Prop :=
  ∃ (f g : ℝ → ℝ) (A B : ℝ) (count : ℝ → ℕ),
    (BandTest f a X A ∧ BandTest f b X A) ∧
      (BandTest g a X B ∧ BandTest g b X B) ∧
      (∀ t : ℝ,
        t ≠ 0 →
          (splineAngularFourier u t).re + (splineAngularFourier u (-t)).re ≤ C →
          -(splineAngularFourier f t).re ≤ count |t| ∧
            (count |t| : ℝ) ≤ (splineAngularFourier g t).re) ∧
      ⌊A / 2⌋ + ⌊B / 2⌋ < 0

/-- Use the row comparison to bound the main mass at both endpoints,
then apply the even-count exclusion with the two auxiliary tests. -/
theorem BandAux.uniform {a b C : ℝ} {m : ℕ} {u : ShortRow} (h : BandAux u.mainTest a b m C)
    (ha : 0 < a) (hab : a ≤ b) (hx : (m : ℝ) ≤ fixedShortCutoff a) (hm : u.LowBound 3 m (2 * b - C))
    (hs :
      (∀ t, 0 ≤ (splineAngularFourier u.mainTest t).re) ∧
        8 < (splineAngularFourier u.mainTest 0).re)
    (hc : C ≤ 8) : UniformCell a b := by
  intro n hn ho hl hr ht hg
  obtain ⟨f, g, A, B, count, hf, hG, hp, he⟩ := h
  have aux (t : ℝ) (htb : t ≤ b) : BandTest u.mainTest t m C := by
    obtain ⟨h1, h2, h3, R, K, N, h4, h5, h6, h7, h8⟩ := hm.band t
    exact ⟨h1, h2, h3, R, K, N, h4, h5, h6, h7, by linarith only [h8, htb]⟩
  exact
    fixedShort_band_cell hn ho ht hg ha hl hr hx ⟨aux a hab, aux b le_rfl⟩ hf hG hs.1
      (hc.trans_lt hs.2) count hp he

end PseudoPrime.PrimeTestBounds.MillerRabin
