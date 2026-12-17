/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPositions

/-! # Integer comparison for the direct prime-power sum -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Cast the integer sum using the prime enumeration and the proper powers
separately. This lets the kernel evaluate only integer weights. -/
theorem direct_pairs_cast (f : ℕ → ℕ → ℤ) :
    ((directPairs f : ℤ) : ℝ) = directPairs (fun p e ↦ (f p e : ℝ)) := by
  simp only [directPairs, ← direct_prime_sum, Int.cast_add, Int.cast_sum]

/-- For a cutoff m and prime base p, take the covered trace or the worst
allowed trace on a signed integer knot z. The multiplier r is one or three. -/
def knotTrace (r m p : ℕ) (z : ℤ) : ℤ :=
  if p ≤ m then r * z else min (r * z) (-z)

/-- With positive energy, multiplying by 32 W cancels the normalization
at either endpoint. The coverage decision agrees for natural cutoffs. -/
theorem ShortRow.Valid.knot_trace {a : ShortRow} (ha : a.Valid) (r m p j t : ℕ) :
    (knotTrace r m p (a.subLag j t) : ℝ) =
      (32 * a.W) * directTrace r m p (a.subNode j t) := by
  have hw : (0 : ℝ) < 32 * a.W :=
    mul_pos (by norm_num only) (Nat.cast_pos.mpr ha.positive)
  rw [← direct_trace_scale _ _ _ hw.le, subNode, mul_div_cancel₀ _ hw.ne']
  simp only [knotTrace, directTrace, Nat.cast_le, apply_ite Int.cast, Int.cast_mul,
    Int.cast_natCast, Int.cast_min, Int.cast_neg]

/-- Integer numerator for one split record, including its error charge.
The result is in units of 1 / (32 W) times the common logarithm unit. -/
def DirectSplit.score (b : DirectSplit) (a : ShortRow) (r m p : ℕ) : ℤ :=
  b.x * knotTrace r m p (a.subLag (b.i / 32) (b.i % 32)) +
    b.y * knotTrace r m p (a.subLag (b.i / 32) (b.i % 32 + 1)) -
      (r : ℤ) * b.err * (32 * a.W)

/-- The integer score exactly represents the rounded lower contribution
at either multiplier, by cancellation at both knots. -/
theorem ShortRow.Valid.score_eq {a : ShortRow} (ha : a.Valid)
    (b : DirectSplit) (r m p : ℕ) :
    (b.score a r m p : ℝ) = (32 * a.W) * b.contribution a r m p := by
  simp only [DirectSplit.score, DirectSplit.contribution, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, ha.knot_trace]
  ring

/-- Sum the scaled integer scores over all certified records. The cutoff
applies to the base, including when a higher power exceeds it. -/
def directScore (a : ShortRow) (r m : ℕ) : ℤ :=
  directPairs fun p e ↦ (directRecord p e).score a r m p

/-- A single integer numerator supplies the direct lower bound for the
uniform triple comparison at a natural cutoff. Divide out the positive
energy scale and apply the certified split estimate. -/
theorem ShortRow.Valid.prefix_of_score {a : ShortRow} (ha : a.Valid)
    (hn : 1210 ≤ a.s * a.n) (m : ℕ) {P : ℝ}
    (hp : (32 * a.W) * (10 ^ 20 * P) ≤ (directScore a 3 m : ℝ)) :
    P ≤ signedPairMass a.test m 179872 := by
  apply ha.direct_prefix hn
  have hw : (0 : ℝ) < 32 * a.W :=
    mul_pos (by norm_num only) (Nat.cast_pos.mpr ha.positive)
  apply le_of_mul_le_mul_left _ hw
  simpa only [directScore, direct_pairs_cast, ha.score_eq, Nat.cast_ofNat,
    direct_pairs_mul] using hp

end PseudoPrime.PrimeTestBounds.MillerRabin
