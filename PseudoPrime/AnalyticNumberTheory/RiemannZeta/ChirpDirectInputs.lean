/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpColumnPack
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpRecords

/-! # Primitive shifts for rotations and paired channels -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Round the biased difference of u and v using a single right shift.
The combined constant includes the output bias and the half-unit. -/
def chirpShiftRound (u v : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (Nat.add u (columnBias * 2 ^ 80 + 2 ^ 79)) v) 80

/-- Rotate two biased coordinates x, y by a, b and return the next pair.
Both components reuse the same two bias products before rounding. -/
def chirpShiftRotate (x y a b : ℕ) : ℕ × ℕ :=
  let p := Nat.mul (Nat.add x a) columnBias
  let q := Nat.mul (Nat.add y b) columnBias
  (chirpShiftRound (Nat.add (Nat.mul x a) q) (Nat.add (Nat.mul y b) p),
    chirpShiftRound (Nat.add (Nat.add (Nat.mul x b) (Nat.mul y a)) (2 * columnBias ^ 2))
      (Nat.add p q))

/-- Recover the current amplitude and multiplier from the four low fields of v.
Only their rotated amplitude is needed by the sum and snapshot updates. -/
def chirpReadPair (v : ℕ) : ℕ × ℕ :=
  chirpShiftRotate (Nat.land v (2 ^ 88 - 1)) (Nat.land (Nat.shiftRight v 88) (2 ^ 88 - 1))
    (Nat.land (Nat.shiftRight v 176) (2 ^ 88 - 1)) (Nat.land (Nat.shiftRight v 264) (2 ^ 88 - 1))

/-- Create a paired source with n padding fields and kernel words x, y.
For 32-column rows compute the length from the row count and pack all degrees together.
Irregular rows or a different total length use the general construction. -/
def chirpRowSource (rows : List (List ℕ)) (n x y : ℕ) : ChirpSource :=
  if rows.all (fun row => row.length == 32) && ((Nat.mul 32 rows.length) + n == 4096) then
    ⟨x, y, chirpPackedTerms rows n⟩
  else sourceFromRows rows n x y

/-- Combining the offsets and shifting by 80 bits preserves division by the
binary scale, even if natural subtraction has saturated. -/
private theorem shift_round_eq (u v : ℕ) : chirpShiftRound u v = rotationRound u v := by
  unfold chirpShiftRound rotationRound
  rw [Nat.add_assoc, ← Nat.shiftRight_eq_div_pow]
  rfl

/-- The two bias products add to the original imaginary correction.
Expanding the products and using the shift identity recovers both coordinates. -/
private theorem shift_rotate_eq (x y a b : ℕ) :
    chirpShiftRotate x y a b = columnRotate x y a b := by
  have he : (x + y + a + b) * columnBias = (x + a) * columnBias + (y + b) * columnBias := by ring
  simp only [chirpShiftRotate, shift_round_eq, columnRotate, he]
  rfl

/-- The mask of the lowest k bits is the remainder modulo 2^k for every u. -/
private theorem channel_mask (u k : ℕ) : Nat.land u (2 ^ k - 1) = Nat.mod u (2 ^ k) := by
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- The two coordinates computed from v are the first two outputs of the
reference rotation. Masking each of the four fields preserves its value. -/
theorem chirp_read_pair_eq (v : ℕ) :
    chirpReadPair v = ((readRotation v).1, (readRotation v).2.1) := by
  simp only [chirpReadPair, shift_rotate_eq, channel_mask]
  rfl

/-- For rows of length 32 the flattened size is 32 times their number.
Induction avoids traversing the flattened list during the executable check. -/
private theorem flat_count {rows : List (List ℕ)}
    (h : rows.all (fun row => row.length == 32) = true) :
    rows.flatten.length = Nat.mul 32 rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatten_cons, List.length_append, beq_iff_eq.mp h.1, ih h.2, List.length_cons,
      Nat.add_comm]
    rfl

/-- The optimized source agrees with the paired source for every layout.
The row-length check either selects the fallback or justifies the shorter size test. -/
theorem chirp_row_source_eq (rows : List (List ℕ)) (n x y : ℕ) :
    chirpRowSource rows n x y = pairedSource rows n x y := by
  cases he : rows.all (fun row => row.length == 32) with
  | false =>
    simp only [chirpRowSource, pairedSource, he, Bool.false_and, Bool.false_eq_true, ite_false]
  | true => simp only [chirpRowSource, pairedSource, flat_count he, chirp_packed_terms_eq he]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
