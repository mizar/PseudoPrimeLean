/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortInterpolation

/-! # Common checker for the two families of FixedShort grids -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A coarse mirrored grid and its claimed integer bounds.
There are n coarse heights in packed, each repeated s times on the fine mesh.
A bounds their magnitudes, W is the fine energy and D bounds the coarse drops.
The first m drops refine the tail, and G bounds W times the gamma correction.
Only rows satisfying the integer checks may enter the mass comparison. -/
structure ShortRow where
  n : ℕ
  s : ℕ
  packed : ℤ
  A : ℕ
  W : ℕ
  D : ℕ
  m : ℕ
  G : ℤ

namespace ShortRow

/-- Read a height from the packed integer with the same centered 96-bit
decoder as for lags, reversing the index. Extend the heights by zero. -/
def height (r : ShortRow) (i : ℕ) : ℤ :=
  if i < r.n then squareLag r.n r.packed (r.n - 1 - i) else 0

/-- The real fine staircase repeats each coarse height s times. -/
def fine (r : ShortRow) (i : ℕ) : ℝ :=
  (r.height (i / r.s) : ℝ)

/-- The exact integer numerator at fine lag k, obtained by interpolation
from the packed square, before normalization by W. -/
def lag (r : ShortRow) (k : ℕ) : ℤ :=
  expandedLag r.n r.s (r.packed ^ 2) k

/-- One coarse signed difference determines all s drops in the block. -/
def drop (r : ShortRow) (j : ℕ) : ℤ :=
  squareDrop r.n (r.packed ^ 2) j

/-- Sum one product per coarse block, selecting the column by sign,
then add the central constant and the retained-drop tail in rational arithmetic. -/
def budget (r : ShortRow) : ℚ :=
  let dot :=
    ∑ j ∈ Finset.range r.n,
      r.drop j * (if 0 < r.drop j then gammaBlock r.s j gammaUpper else gammaBlock r.s j gammaLower)
  (-5.37218340) * r.W + (dot : ℚ) / gammaScale +
    200 * gammaPeakRat r.D r.m (fun k ↦ r.drop (k / r.s)) / 4797

/-- Check the signed representation, symmetry, energy and bounds together.
The cap on the length is the size of the shared gamma table. -/
def check (r : ShortRow) : Bool :=
  decide
    (0 < r.s ∧
      r.s * r.n ≤ 2100 ∧
      r.m ≤ r.s * r.n ∧
      0 < r.W ∧
      r.n * r.A ^ 2 < 2 ^ 95 ∧
      (∀ i : Fin r.n,
        r.height (r.n - 1 - i.val) = r.height i.val ∧
          |r.height i.val| ≤ (r.A : ℤ) ∧ r.drop i.val ≤ (r.D : ℤ)) ∧
      signedPack (2 ^ 96) r.n r.height = r.packed ∧ r.lag 0 = (r.W : ℤ) ∧ r.budget ≤ (r.G : ℚ))

/-- A successful integer check supplies the real staircase energy,
every normalized knot and the scaled gamma bound for subsequent comparisons. -/
structure Valid (r : ShortRow) : Prop where
  stride : 0 < r.s
  positive : 0 < r.W
  energy : (∑ i ∈ Finset.range (r.s * r.n), r.fine i ^ 2) = (r.W : ℝ)
  knot : ∀ k, gridLag (r.s * r.n) r.fine k = (r.lag k : ℝ) / r.W
  gamma : r.W * compactEvenGamma (gridCorrelation (r.s * r.n) (1 / 100) r.fine) ≤ (r.G : ℝ)

/-- Apply the mirror-square identities and the grouped gamma dot product
to turn a kernel-checked row into all real estimates at once. -/
theorem valid_of_check {r : ShortRow} (h : r.check = true) : r.Valid := by
  unfold check at h
  obtain ⟨hs, hn, hm, hw, ha, hi, hp, he, hb⟩ := of_decide_eq_true h
  have hg : MirrorGrid r.n r.height r.A :=
    ⟨fun i hx ↦ (hi ⟨i, hx⟩).1, fun i hx ↦ (hi ⟨i, hx⟩).2.1, ha⟩
  have hz (i : ℕ) (hx : r.n ≤ i) : r.height i = 0 := by rw [height, ite_eq_right (not_lt.mpr hx)]
  have hv := congrArg (fun v : ℤ ↦ v ^ 2) hp
  unfold lag at he
  refine ⟨hs, hw, ?_, ?_, ?_⟩
  · have ht := congrArg (fun x : ℤ ↦ (x : ℝ)) ((hg.expanded hz hs hv 0).trans he)
    simpa only [lagNumerator, Nat.sub_zero, Nat.add_zero, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, fine, sq] using ht
  · intro k
    rw [show r.fine = fun i ↦ (r.height (i / r.s) : ℝ) from rfl, hg.expanded_knot hz hs hv, he,
      Int.cast_natCast]
    rfl
  · have hu := hg.expanded_gamma hz hs hv hn hm hw he (D := r.D) (fun i hx ↦ (hi ⟨i, hx⟩).2.2)
    rw [gammaBudget, gamma_dot_blocks hs] at hu
    exact hu.trans (by simpa only [Rat.cast_intCast] using! (Rat.cast_le (K := ℝ)).mpr hb)

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
