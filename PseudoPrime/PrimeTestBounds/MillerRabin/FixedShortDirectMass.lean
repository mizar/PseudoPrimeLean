/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPairs
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowTransfer
import Mathlib.Data.Nat.Prime.Pow

/-! # Exact signed prefix and the contribution of each newly covered base -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The scaled trace lower bound at a knot y is r times y for a covered
base p. Otherwise take the worst of the two allowed endpoint traces.
The two witness comparisons use r = 1 and r = 3. -/
noncomputable def directTrace (r X : ℝ) (p : ℕ) (y : ℝ) : ℝ :=
  if (p : ℝ) ≤ X then r * y else min (r * y) (-y)

/-- Weight at the power p^e. The logarithm belongs to the prime base,
while the square root uses the entire power. -/
noncomputable def directWeight (p e : ℕ) : ℝ :=
  2 * (Real.log p / Real.sqrt ((p ^ e : ℕ) : ℝ))

/-- The exact direct mass before the gamma correction. Using e log p
allows a single logarithm enclosure for every power of the same base. -/
noncomputable def directMass (r X : ℝ) (f : ℝ → ℝ) : ℝ :=
  directPairs fun p e ↦ directWeight p e * directTrace r X p (f (e * Real.log p))

/-- The von Mangoldt weight is nonnegative on every direct pair. -/
theorem direct_weight_nonneg (p e : ℕ) : 0 ≤ directWeight p e := by
  exact mul_nonneg (by norm_num only) (div_nonneg (Real.log_natCast_nonneg p) (Real.sqrt_nonneg _))

/-- For nonnegative weights the trace minimum commutes with scaling.
This lets both knot contributions use the same signed trace rule. -/
theorem direct_trace_scale (r X : ℝ) (p : ℕ) {w : ℝ} (hw : 0 ≤ w) (y : ℝ) :
    directTrace r X p (w * y) = w * directTrace r X p y := by
  unfold directTrace
  split
  · ring
  · rw [mul_min_of_nonneg _ _ hw, mul_neg, mul_left_comm r w]

/-- Linear interpolation of two endpoint traces is a lower bound even
if the affine test changes sign inside the interval. -/
theorem direct_trace_add (r X : ℝ) (p : ℕ) (x y : ℝ) :
    directTrace r X p x + directTrace r X p y ≤ directTrace r X p (x + y) := by
  unfold directTrace
  split
  · exact (mul_add _ _ _).symm.le
  · rw [mul_add, neg_add]
    exact
      le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
        (add_le_add (min_le_right _ _) (min_le_right _ _))

/-- When r is nonnegative, passing a base adds (r+1) times the positive
part. A negative kernel value does not change at the cutoff. -/
theorem direct_trace_split {r : ℝ} (hr : 0 ≤ r) (X : ℝ) (p : ℕ) (y : ℝ) :
    directTrace r X p y = min (r * y) (-y) + (r + 1) * (if (p : ℝ) ≤ X then max y 0 else 0) := by
  unfold directTrace
  split
  · rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy,
        min_eq_left ((mul_nonpos_of_nonneg_of_nonpos hr hy).trans (neg_nonneg.mpr hy)), mul_zero,
        add_zero]
    · rw [max_eq_left hy, min_eq_right ((neg_nonpos.mpr hy).trans (mul_nonneg hr hy))]
      ring
  · rw [mul_zero, add_zero]

/-- Decompose the direct prefix into a fixed worst-case sum and one
nonnegative correction indexed only by covered bases, for either r. -/
theorem direct_mass_split {r : ℝ} (hr : 0 ≤ r) (X : ℝ) (f : ℝ → ℝ) :
    directMass r X f =
      (directPairs fun p e ↦
          directWeight p e * min (r * f (e * Real.log p)) (-f (e * Real.log p))) +
        (r + 1) *
          directPairs
            (fun p e ↦
              directWeight p e * (if (p : ℝ) ≤ X then max (f (e * Real.log p)) 0 else 0)) := by
  rw [← direct_pairs_mul, ← direct_pairs_add, directMass]
  congr 1
  funext p e
  rw [direct_trace_split hr]
  ring

private noncomputable def signedAtom (f : ℝ → ℝ) (X : ℝ) (n : ℕ) : ℝ :=
  directTrace 3 X n.minFac (2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * f (Real.log n))

private theorem signed_atom_zero (f : ℝ → ℝ) (X : ℝ) {n : ℕ} (hn : ¬IsPrimePow n) :
    signedAtom f X n = 0 := by
  have hz := not_ne_iff.mp (mt ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
  simp only [signedAtom, directTrace, hz, zero_div, mul_zero, zero_mul, neg_zero, min_self,
    ite_self]

private theorem signed_atom_pow (f : ℝ → ℝ) (X : ℝ) {p e : ℕ} (h : DirectPair p e) :
    signedAtom f X (p ^ e) = directWeight p e * directTrace 3 X p (f (e * Real.log p)) := by
  rw [signedAtom, h.1.pow_minFac h.2.1.ne', ArithmeticFunction.vonMangoldt_apply_pow h.2.1.ne',
    ArithmeticFunction.vonMangoldt_apply_prime h.1, Nat.cast_pow, Real.log_pow]
  have he := direct_trace_scale 3 X p (direct_weight_nonneg p e) (f (e * Real.log p))
  simpa only [directWeight, Nat.cast_pow] using he

/-- The complete paired direct mass at r = 3 equals the prefix in the
uniform witness criterion. Filter only zero atoms before reindexing, so
the equality includes all negative prime-power terms. -/
theorem signed_prefix_eq (f : ℝ → ℝ) (X : ℝ) : signedPairMass f X 179872 = directMass 3 X f := by
  change (∑ n ∈ Finset.range 179872, signedAtom f X n) = _
  trans ∑ n ∈ Finset.range 179872 with IsPrimePow n, signedAtom f X n
  · symm
    apply Finset.sum_subset (Finset.filter_subset IsPrimePow _)
    intro n hn h
    exact signed_atom_zero f X (fun hp ↦ h (Finset.mem_filter.mpr ⟨hn, hp⟩))
  · rw [direct_sum_eq, directMass]
    exact direct_pairs_eq _ _ (fun _ _ h ↦ signed_atom_pow f X h)

end PseudoPrime.PrimeTestBounds.MillerRabin
