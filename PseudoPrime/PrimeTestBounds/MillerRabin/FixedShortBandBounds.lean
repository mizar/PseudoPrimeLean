/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandKnot
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRotation
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCompare

/-! # Directed interval propagation for the auxiliary states -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Subtract intervals by reversing the endpoints of the second. -/
def bandSub (I J : Analysis.IntegerInterval) :=
  I.add J.neg

/-- Subtraction preserves real containment at the common scale. -/
theorem band_sub {I J : Analysis.IntegerInterval} {x y : ℝ} (hx : I.Contains bandScale x)
    (hy : J.Contains bandScale y) : (bandSub I J).Contains bandScale (x - y) := by
  rw [sub_eq_add_neg]
  exact Analysis.IntegerInterval.add_contains hx (Analysis.IntegerInterval.neg_contains hy)

/-- Four integer intervals enclosing the scaled values and slopes
of the first and second solutions at a common node. -/
structure BandBounds where
  u : Analysis.IntegerInterval
  x : Analysis.IntegerInterval
  v : Analysis.IntegerInterval
  y : Analysis.IntegerInterval

/-- Each coordinate must contain the corresponding real state entry. -/
def BandBounds.Covers (z : BandBounds) (w : BandState) : Prop :=
  z.u.Contains bandScale w.u ∧
    z.x.Contains bandScale w.x ∧ z.v.Contains bandScale w.v ∧ z.y.Contains bandScale w.y

/-- Compute one interval step. The position input is the right
knot value and the driving slope is measured in real units. -/
def BandBounds.back (z : BandBounds) (R H : Analysis.IntegerInterval) (p : BandPhase)
    (b m : Analysis.IntegerInterval) : BandBounds :=
  let A := bandSub z.u b
  let B := bandSub z.x m
  let C := bandSub z.v b
  let D := bandSub z.y m
  let c := p.cosine
  let s := p.ratio
  let rs := bandMul R s
  let l := bandSub b (bandMul H m)
  let half := bandRound (1 / 2)
  let j := bandMul (bandMul H rs) half
  let k := bandMul (bandSub (bandMul H c) s) half
  let q := bandMul (bandMul R ((bandMul H c).add s)) half
  ⟨bandSub (l.add (bandMul c A)) (bandMul s B), (m.add (bandMul rs A)).add (bandMul c B),
    ((bandSub (l.add (bandMul c C)) (bandMul s D)).add (bandMul j A)).add (bandMul k B),
    (bandSub ((m.add (bandMul rs C)).add (bandMul c D)) (bandMul q A)).add (bandMul j B)⟩

/-- The interval step encloses the exact rotation, including the
coupling terms between the two oscillators. -/
theorem BandBounds.Covers.back {z : BandBounds} {w : BandState} (hz : z.Covers w)
    {R H b m : Analysis.IntegerInterval} {p : BandPhase} {ρ h c s β μ : ℝ}
    (hr : R.Contains bandScale ρ) (hh : H.Contains bandScale h) (hc : p.cosine.Contains bandScale c)
    (hs : p.ratio.Contains bandScale s) (hb : b.Contains bandScale β)
    (hm : m.Contains bandScale μ) : (z.back R H p b m).Covers (w.back ρ h c s β μ) := by
  have A := band_sub hz.1 hb
  have B := band_sub hz.2.1 hm
  have C := band_sub hz.2.2.1 hb
  have D := band_sub hz.2.2.2 hm
  have l := band_sub hb (band_mul hh hm)
  have rs := band_mul hr hs
  have half := band_round (1 / 2)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at half
  have j := band_mul (band_mul hh rs) half
  have k := band_mul (band_sub (band_mul hh hc) hs) half
  have q := band_mul (band_mul hr (Analysis.IntegerInterval.add_contains (band_mul hh hc) hs)) half
  rw [← mul_assoc h, mul_one_div] at j
  rw [mul_one_div] at k q
  have v := band_sub (Analysis.IntegerInterval.add_contains l (band_mul hc C)) (band_mul hs D)
  have y :=
    Analysis.IntegerInterval.add_contains (Analysis.IntegerInterval.add_contains hm (band_mul rs C))
      (band_mul hc D)
  exact
    ⟨band_sub (Analysis.IntegerInterval.add_contains l (band_mul hc A)) (band_mul hs B),
      Analysis.IntegerInterval.add_contains
        (Analysis.IntegerInterval.add_contains hm (band_mul rs A)) (band_mul hc B),
      Analysis.IntegerInterval.add_contains (Analysis.IntegerInterval.add_contains v (band_mul j A))
        (band_mul k B),
      Analysis.IntegerInterval.add_contains (band_sub y (band_mul q A)) (band_mul j B)⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
