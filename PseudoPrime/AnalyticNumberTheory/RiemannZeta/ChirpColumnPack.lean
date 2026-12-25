/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpChannelPair
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpChannelPair

/-! # Reordering all eleven degrees of one chirp row at once -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- In radix b, the first n digits of this number are all one.
Use these digits to justify both of the constant bit patterns below. -/
private def copies (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + b * copies b n

/-- Multiplication by the pattern repeats any digit x below the radix.
Removing the lowest digit leaves the product with the shorter pattern. -/
private theorem copies_digit {b x i n : ℕ} (hx : x < b) (hi : i < n) :
    x * copies b n / b ^ i % b = x := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [copies, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    cases i with
    | zero => rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ
      i =>
      rw [Nat.pow_succ, Nat.mul_comm (b ^ i), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ ((Nat.zero_le x).trans_lt hx), Nat.div_eq_of_lt hx, Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Selecting a 200-bit digit at bit k ignores all bits above its end.
Both divisions depend only on the remainder modulo the end position. -/
private theorem low_digit (x : ℕ) {k m : ℕ} (h : k + 200 ≤ m) :
    x % 2 ^ m / 2 ^ k % 2 ^ 200 = x / 2 ^ k % 2 ^ 200 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x, ← Nat.pow_add,
    Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 h)]

-- The largest constant here is the 11-field mask cut from 2^70400.
set_option exponentiation.threshold 70400

/-- Pack each input row once and read the eleven pairs in descending degree.
The row check in the caller guarantees exactly 32 columns per row. -/
def chirpPackedTerms (rows : List (List ℕ)) (n : ℕ) : List (ℕ × ℕ) :=
  let ws := rows.map rowWord
  (List.range 11).map fun i => packedPair ws n (10 - i)
where
  /-- Separate the first eleven pairs of w by 6400 bits. The product repeats
  the low 2200 bits every 6200 bits, and the mask keeps one pair in each copy. -/
  spread (w : ℕ) : ℕ :=
    let base := Nat.land w (2 ^ 2200 - 1)
    let x := ((2 ^ 68200 - 1) / (2 ^ 6200 - 1) : ℕ)
    let mask := Nat.mul (2 ^ 200 - 1) ((2 ^ 70400 - 1) / (2 ^ 6400 - 1))
    Nat.land (Nat.mul base x) mask
  /-- One pass through a row places all eleven degrees in separate fields.
  The first column becomes the low digit of each field. -/
  rowWord (row : List ℕ) : ℕ := row.foldr (fun w r => Nat.add (spread w) (Nat.shiftLeft r 200)) 0
  /-- Read the field of degree j in every row and append the n padding pairs.
  Each 6400-bit field accounts for one row of 32 columns. -/
  packedWord (ws : List ℕ) (n j : ℕ) : ℕ :=
    let pos := Nat.mul 6400 j
    ws.foldr
      (fun w acc =>
        Nat.add (Nat.land (Nat.shiftRight w pos) (2 ^ 6400 - 1)) (Nat.shiftLeft acc 6400))
      (channelPad * Analysis.meshOnes n)
  /-- Split the real and imaginary components of degree j from the same
  packed word. Move the imaginary part down by 100 bits before masking it. -/
  packedPair (ws : List ℕ) (n j : ℕ) : ℕ × ℕ :=
    let z := packedWord ws n j
    (Nat.land z (channelMask 4096), Nat.land (Nat.shiftRight z 100) (channelMask 4096))

/-- Read the j-th 6400-bit field of v. The field will hold up to 32 columns. -/
private def slot (v j : ℕ) : ℕ :=
  (v >>> (6400 * j)) &&& (2 ^ 6400 - 1)

/-- A 6400-bit field is a single digit in radix 2^6400. Express the
shift and mask as division and remainder to check carries. -/
private theorem slot_eq (v j : ℕ) : slot v j = v / (2 ^ 6400) ^ j % 2 ^ 6400 := by
  rw [slot, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Selecting the j-th digit after replication reads the original j-th pair.
Each 6200-bit copy is long enough for all eleven 200-bit pairs. -/
private theorem copy_at (w : ℕ) {j : ℕ} (hj : j < 11) :
    w % 2 ^ 2200 * copies (2 ^ 6200) 11 / 2 ^ (6400 * j) % 2 ^ 200 = channelDigit w j := by
  have he : 200 * j + 200 ≤ 2200 := Nat.mul_le_mul_left 200 hj
  have hw : w % 2 ^ 2200 < 2 ^ 6200 :=
    (Nat.mod_lt w (Nat.two_pow_pos 2200)).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have hs : 6400 * j = 6200 * j + 200 * j := Nat.add_mul 6200 200 j
  rw [hs, Nat.pow_add, Nat.pow_mul 2 6200, ← Nat.div_div_eq_div_mul, ←
    low_digit _ (he.trans (by decide : 2200 ≤ 6200)), copies_digit hw hj, low_digit _ he,
    channelDigit, Nat.shiftRight_eq_div_pow]

/-- Each of the eleven 6400-bit fields in the spread column contains
exactly the 200-bit digit read by the reference channel extraction. -/
private theorem spread_slot (w : ℕ) {j : ℕ} (hj : j < 11) :
    slot (chirpPackedTerms.spread w) j = channelDigit w j := by
  let mask := (2 ^ 200 - 1) * copies (2 ^ 6400) 11
  have hm : slot mask j = 2 ^ 200 - 1 := by
    rw [slot_eq]
    exact copies_digit (by decide +kernel) hj
  have hx : (2 ^ 68200 - 1) / (2 ^ 6200 - 1) = copies (2 ^ 6200) 11 := by decide +kernel
  have hy : (2 ^ 70400 - 1) / (2 ^ 6400 - 1) = copies (2 ^ 6400) 11 := by decide +kernel
  dsimp only [chirpPackedTerms.spread]
  rw [hx, hy]
  change slot ((w &&& (2 ^ 2200 - 1)) * copies (2 ^ 6200) 11 &&& mask) j = _
  rw [slot, Nat.shiftRight_and_distrib, Nat.and_assoc]
  unfold slot at hm
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    copy_at w hj]

/-- Split two numbers into their first digits and remaining quotients
before adding the scaled second number. This identity needs no size bound. -/
private theorem split_add (x y c b : ℕ) :
    x % b + y % b * c + b * (x / b + y / b * c) = x + y * c := by
  rw [Nat.mul_add, ← Nat.mul_assoc b, Nat.add_add_add_comm, Nat.mod_add_div, ← Nat.add_mul,
    Nat.mod_add_div]

/-- If the first j digits do not carry, deleting them commutes with the
scaled sum. Remove the next digit by ordinary division in base b. -/
private theorem div_no_carry {x y c b j : ℕ} (hb : 0 < b)
    (h : ∀ i < j, x / b ^ i % b + y / b ^ i % b * c < b) :
    (x + y * c) / b ^ j = x / b ^ j + y / b ^ j * c := by
  induction j with
  | zero => rw [Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one]
  | succ j ih =>
    have he := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he, ← split_add _ _ _ b,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (h j (Nat.lt_succ_self j)), Nat.zero_add,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

/-- Appending one column shifts all existing 6400-bit fields by 200 bits.
Under the size test every field can be read without adjacent carries. -/
private theorem slot_join {x y j : ℕ} (h : ∀ i ≤ j, slot x i + slot y i * 2 ^ 200 < 2 ^ 6400) :
    slot (x + (y <<< 200)) j = slot x j + slot y j * 2 ^ 200 := by
  simp only [slot_eq, Nat.shiftLeft_eq] at h ⊢
  rw [div_no_carry (Nat.two_pow_pos 6400) (fun i hi => h i (Nat.le_of_lt hi)), ←
    split_add _ _ _ (2 ^ 6400), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h j (Nat.le_refl j))]

/-- Combining a new 200-bit digit and n previous digits fits in n+1 digits.
The strict bound prevents any carry from reaching the next field. -/
private theorem digit_join_lt {u v n : ℕ} (hu : u < 2 ^ 200) (hv : v < 2 ^ (200 * n)) :
    u + v * 2 ^ 200 < 2 ^ (200 * (n + 1)) := by
  rw [Nat.mul_succ, Nat.pow_add]
  calc
    _ < 2 ^ 200 + v * 2 ^ 200 := Nat.add_lt_add_right hu _
    _ = (v + 1) * 2 ^ 200 := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hv

/-- If the current row fits n columns, appending any new packed column
fits n+1 columns for every degree j below eleven. -/
private theorem spread_join_lt (w : ℕ) {row : List ℕ} {j : ℕ} (hj : j < 11)
    (hv : slot (chirpPackedTerms.rowWord row) j < 2 ^ (200 * row.length)) :
    slot (chirpPackedTerms.spread w) j + slot (chirpPackedTerms.rowWord row) j * 2 ^ 200 <
      2 ^ (200 * (row.length + 1)) := by
  rw [spread_slot w hj]
  exact digit_join_lt (Nat.mod_lt _ (Nat.two_pow_pos 200)) hv

/-- For at most 32 columns each field is the reference fold for its degree.
The simultaneous size bound at every earlier degree justifies the shift. -/
private theorem row_slot (row : List ℕ) (hr : row.length ≤ 32) (j : ℕ) (hj : j < 11) :
    slot (chirpPackedTerms.rowWord row) j =
        row.foldr (fun w r => columnJoin (channelDigit w j) r 200) 0 ∧
      slot (chirpPackedTerms.rowWord row) j < 2 ^ (200 * row.length) := by
  induction row generalizing j with
  | nil =>
    simp only [chirpPackedTerms.rowWord, List.foldr_nil, slot_eq, Nat.zero_div, Nat.zero_mod,
      List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.zero_lt_one, and_self]
  | cons w row ih =>
    rw [List.length_cons] at hr ⊢
    have hh := ih (Nat.le_of_succ_le hr)
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 200 hr)
    have hc (i : ℕ) (hi : i ≤ j) :=
      (spread_join_lt w (hi.trans_lt hj) (hh i (hi.trans_lt hj)).2).trans_le he
    change
      slot (chirpPackedTerms.spread w + (chirpPackedTerms.rowWord row <<< 200)) j = _ ∧
        slot (chirpPackedTerms.spread w + (chirpPackedTerms.rowWord row <<< 200)) j < _
    rw [slot_join hc]
    refine ⟨?_, spread_join_lt w hj (hh j hj).2⟩
    rw [spread_slot w hj, (hh j hj).1, List.foldr_cons, columnJoin, Nat.shiftLeft_eq]

/-- With 32 columns per row the j-th field contributes exactly the
reference inner fold. Induction keeps the final padding unchanged. -/
private theorem packed_word_eq {rows : List (List ℕ)}
    (h : rows.all (fun row => row.length == 32) = true) (n : ℕ) {j : ℕ} (hj : j < 11) :
    chirpPackedTerms.packedWord (rows.map chirpPackedTerms.rowWord) n j = channelData rows n j := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have hr := (row_slot row (beq_iff_eq.mp h.1).le j hj).1
    change
      slot (chirpPackedTerms.rowWord row) j +
          (chirpPackedTerms.packedWord (rows.map chirpPackedTerms.rowWord) n j <<< 6400) =
        _
    rw [hr, ih h.2]
    rfl

/-- For 32-column rows the shared packing produces the same two input words
for every degree as the individual folds. No bound on the columns is needed. -/
theorem chirp_packed_terms_eq {rows : List (List ℕ)}
    (h : rows.all (fun row => row.length == 32) = true) (n : ℕ) :
    chirpPackedTerms rows n = (List.range 11).map fun i => channelPair rows n (10 - i) := by
  unfold chirpPackedTerms
  apply List.map_congr_left
  intro i _
  have hj : 10 - i < 11 := (Nat.sub_le 10 i).trans_lt (by decide)
  dsimp only [chirpPackedTerms.packedPair]
  rw [packed_word_eq h n hj]
  rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
