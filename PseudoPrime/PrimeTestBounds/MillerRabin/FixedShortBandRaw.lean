/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandMesh
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTraceRound
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLoss

/-! # Integer direct scores for signed chord approximations -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Both mesh endpoints of a split record, with the same coverage
decision for all powers of the base. This score excludes the common
rounding charge, which is deducted once after summing. -/
def DirectSplit.bandRaw (b : DirectSplit) (v : ℕ → ℤ) (m p : ℕ) : ℤ :=
  b.dot (fun i ↦ knotTrace 3 m p (bandMesh v i))

/-- The full integer comparison at cutoff m. The normalization is
32 times the knot denominator times the direct weight scale. -/
def bandRawSum (v : ℕ → ℤ) (m : ℕ) : ℤ :=
  directPairs fun p e ↦ (directRecord p e).bandRaw v m p

private theorem trace_cast {D : ℕ} (hd : 0 < D) (v : ℕ → ℤ) (m p i : ℕ) :
    (knotTrace 3 m p (bandMesh v i) : ℝ) = (32 * D) * directTrace 3 m p (bandFine v D i) := by
  have h : (0 : ℝ) < 32 * D := mul_pos (by norm_num only) (Nat.cast_pos.mpr hd)
  rw [← direct_trace_scale _ _ _ h.le, bandFine, mul_div_cancel₀ _ h.ne']
  simp only [knotTrace, directTrace, Nat.cast_le, apply_ite Int.cast, Int.cast_mul, Nat.cast_ofNat,
    Int.cast_ofNat, Int.cast_min, Int.cast_neg]

/-- Compare each integer record with its exact signed test at
the logarithm, including its share of the total error. -/
theorem BandApprox.record {f : ℝ → ℝ} {v : ℕ → ℤ} {D : ℕ} (h : BandApprox f v D) {p e : ℕ}
    (hp : DirectPair p e) (m : ℕ) :
    let b := directRecord p e
    (b.bandRaw v m p : ℝ) ≤
      32 * D *
        (10 ^ 20 * (directWeight p e * directTrace 3 m p (f (e * Real.log p))) + b.bandLoss) := by
  have hb := direct_record_valid p e hp
  have he := hb.2.2
  simp only [Nat.cast_pow, Nat.cast_ofNat] at he
  have ht :=
    band_trace_round (p := p) (X := m)
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 10 ^ 20) (direct_weight_nonneg p e)) hb.2.1
      (h.fine_abs (directRecord p e).i) (h.fine_abs ((directRecord p e).i + 1)) he
      (h.fine_error hb.1 hb.2.1)
  dsimp only
  rw [hb.loss, DirectSplit.bandRaw, DirectSplit.dot, Int.cast_add, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, trace_cast h.positive, trace_cast h.positive]
  rw [mul_assoc (10 ^ 20)] at ht
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left ht
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 32) (Nat.cast_nonneg D)))
  exact le_of_eq (by ring)

/-- After summing all records, a margin of 0.00846 in the normalized
integer comparison suffices for the exact nonlinear mass bound. -/
theorem BandApprox.mass {f : ℝ → ℝ} {v : ℕ → ℤ} {D : ℕ} (h : BandApprox f v D) (m : ℕ) {P : ℝ}
    (hs : 32 * D * (10 ^ 20 * (P + 0.00846)) ≤ (bandRawSum v m : ℝ)) : P ≤ directMass 3 m f := by
  have ht := direct_pairs_mono fun p e hp ↦ h.record hp m
  rw [bandRawSum, direct_pairs_cast] at hs
  rw [direct_pairs_mul, direct_pairs_add, direct_pairs_mul] at ht
  have hx :=
    le_of_mul_le_mul_left (hs.trans ht)
      (mul_pos (by norm_num only : (0 : ℝ) < 32) (Nat.cast_pos.mpr h.positive))
  unfold directMass
  linarith only [hx, band_loss_total]

end PseudoPrime.PrimeTestBounds.MillerRabin
