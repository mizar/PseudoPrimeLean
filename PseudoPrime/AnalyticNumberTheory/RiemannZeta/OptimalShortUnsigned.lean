/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortTest
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortWords
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortMul
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortFactors
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout

/-! # Offset multiplication for 48-bit powers -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Shift both signed coordinates by four times the binary scale before
packing. Decoding will require lower bounds and a carry bound. -/
def shortEncode (a : ℤ × ℤ) : ℕ :=
  shortPack (a.1 + 2 ^ 50).toNat (a.2 + 2 ^ 50).toNat

/-- Unsigned complex multiplication. Each numerator includes the output
bias and the half-unit used by the signed Euclidean division. -/
def shortUnsigned (u v : ℕ) : ℕ :=
  let a := u % 2 ^ 64
  let b := u >>> 64
  let c := v % 2 ^ 64
  let d := v >>> 64
  let x := (a * c + 2 ^ 50 * (b + d) + 2 ^ 98 + 2 ^ 47 - (b * d + 2 ^ 50 * (a + c))) >>> 48
  let y := (a * d + b * c + 2 ^ 101 + 2 ^ 98 + 2 ^ 47 - 2 ^ 50 * (a + b + c + d)) >>> 48
  shortPack x y

/-- Taking the nonnegative part commutes with division by the positive
binary scale. Negative signed inputs give zero in both orders. -/
private theorem short_div_nat (w : ℤ) : w.toNat / 2 ^ 48 = (w / 2 ^ 48).toNat := by
  rcases le_or_gt 0 w with h | h
  · have he := Int.natCast_ediv w.toNat (2 ^ 48)
    rw [Int.toNat_of_nonneg h, Nat.cast_pow, Nat.cast_ofNat] at he
    rw [← he, Int.toNat_natCast]
  · have he : w / 2 ^ 48 < 0 := by
      rw [Int.ediv_lt_iff_lt_mul (by decide : (0 : ℤ) < 2 ^ 48), zero_mul]
      exact h
    rw [Int.toNat_of_nonpos h.le, Nat.zero_div, Int.toNat_of_nonpos he.le]

/-- An unsigned difference followed by a shift gives the encoding of
the rounded signed numerator when the two biases are included. -/
private theorem short_bias_eq {u v : ℕ} {w : ℤ} (h : (u : ℤ) - v = w + 2 ^ 47 + 2 ^ 50 * 2 ^ 48) :
    (u - v) >>> 48 = (Analysis.chirpRound w (2 ^ 47) + 2 ^ 50).toNat := by
  rw [Nat.shiftRight_eq_div_pow, ← Int.toNat_sub, h, short_div_nat,
    Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ^ 48 ≠ 0)]
  rfl

/-- For arbitrary packed inputs the unsigned expression is exactly
the encoding of the signed product. Any saturation is accounted for by
the encoding function; range bounds are needed only when decoding. -/
theorem short_unsigned_eq (u v : ℕ) :
    shortUnsigned u v = shortEncode (shortMul (shortUnpack u 1) (shortUnpack v 1)) := by
  unfold shortUnsigned shortEncode shortMul shortUnpack
  dsimp only
  congr 1
  · apply short_bias_eq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  · apply short_bias_eq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring

/-- Splitting a pair at an arbitrary positive radix recovers its
coordinates when the first is strictly below the radix. -/
private theorem short_radix {x b : ℕ} (hx : x < b) (y : ℕ) :
    (x + b * y) % b = x ∧ (x + b * y) / b = y := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le x) hx
  rw [mul_comm b y, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.add_mul_div_right _ _ hb,
    Nat.div_eq_of_lt hx, zero_add]
  exact ⟨rfl, rfl⟩

/-- Restore the coordinates and subtract the accumulated offsets. -/
theorem short_unpack_pair {x : ℕ} (hx : x < 2 ^ 64) (y k : ℕ) :
    shortUnpack (shortPack x y) k = ((x : ℤ) - k * 2 ^ 50, (y : ℤ) - k * 2 ^ 50) := by
  have h := short_radix hx y
  simp only [shortUnpack, shortPack, Nat.shiftRight_eq_div_pow, h.1, h.2]

/-- The two fields fit below the square of their radix. -/
private theorem short_double_lt {x y b : ℕ} (hx : x < b) (hy : y < b) : x + b * y < b * b := by
  have h := Nat.mul_le_mul_right b (show y + 1 ≤ b from hy)
  rw [Nat.add_mul, one_mul] at h
  rw [mul_comm b y, add_comm]
  exact (Nat.add_lt_add_left hx _).trans_le h

/-- Two 64-bit coordinates occupy a single 128-bit slot. -/
theorem short_pack_lt {x y : ℕ} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : shortPack x y < 2 ^ 128 := by
  have h := short_double_lt hx hy
  rw [← pow_add] at h
  exact h

/-- The coordinate bound for a sum of k signed pairs. It guarantees
nonnegative biased digits throughout accumulation. -/
def ShortFits (k : ℕ) (p : ℤ × ℤ) : Prop :=
  |p.1| ≤ (k : ℤ) * 2 ^ 50 ∧ |p.2| ≤ (k : ℤ) * 2 ^ 50

/-- Pack an integer sum with the bias counted once per term. -/
def shortSumCode (k : ℕ) (p : ℤ × ℤ) : ℕ :=
  shortPack (p.1 + k * 2 ^ 50).toNat (p.2 + k * 2 ^ 50).toNat

/-- The total bias leaves enough room for 1600 terms in each field. -/
private theorem short_digit_range {a : ℤ} {k : ℕ} (hk : k ≤ 1600) (ha : |a| ≤ (k : ℤ) * 2 ^ 50) :
    0 ≤ a + (k : ℤ) * 2 ^ 50 ∧ (a + (k : ℤ) * 2 ^ 50).toNat < 2 ^ 64 := by
  have ht : (k : ℤ) ≤ 1600 := by exact_mod_cast hk
  rw [abs_le] at ha
  have hl : 0 ≤ a + (k : ℤ) * 2 ^ 50 := by linarith only [ha.1]
  refine ⟨hl, (Int.toNat_lt hl).mpr ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat]
  linarith only [ht, ha.2]

/-- A bounded sum can be decoded exactly, including both signs. -/
theorem short_decode_sum {k : ℕ} (hk : k ≤ 1600) {p : ℤ × ℤ} (h : ShortFits k p) :
    shortUnpack (shortSumCode k p) k = p := by
  obtain ⟨hx, hu⟩ := short_digit_range hk h.1
  have hy := (short_digit_range hk h.2).1
  rw [shortSumCode, short_unpack_pair hu, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy,
    add_sub_cancel_right, add_sub_cancel_right]

/-- Encoding a bounded single pair consumes fewer than 128 bits. -/
theorem short_encode_lt {p : ℤ × ℤ} (h : ShortFits 1 p) : shortEncode p < 2 ^ 128 := by
  have hl := (short_digit_range (by decide : 1 ≤ 1600) h.1).2
  have hr := (short_digit_range (by decide : 1 ≤ 1600) h.2).2
  simpa only [shortEncode, Nat.cast_one, one_mul] using short_pack_lt hl hr

/-- A single encoded term decodes without saturation. -/
theorem short_decode_one {p : ℤ × ℤ} (h : ShortFits 1 p) : shortUnpack (shortEncode p) 1 = p := by
  simpa only [shortSumCode, shortEncode, Nat.cast_one, one_mul] using
    short_decode_sum (by decide : 1 ≤ 1600) h

/-- Bounds for successive terms add, allowing induction over the
integer prefix. -/
theorem short_fits_add {k : ℕ} {p q : ℤ × ℤ} (hp : ShortFits k p) (hq : ShortFits 1 q) :
    ShortFits (k + 1) (p + q) := by
  rw [ShortFits, Nat.cast_add, add_mul]
  exact
    ⟨(abs_add_le _ _).trans (add_le_add hp.1 hq.1), (abs_add_le _ _).trans (add_le_add hp.2 hq.2)⟩

/-- For nonnegative biased coordinates, natural-number addition
represents the signed sum with the combined bias. -/
private theorem short_digit_add {k : ℕ} {a b : ℤ} (ha : |a| ≤ (k : ℤ) * 2 ^ 50)
    (hb : |b| ≤ (1 : ℕ) * (2 : ℤ) ^ 50) :
    (a + (k : ℤ) * 2 ^ 50).toNat + (b + 2 ^ 50).toNat =
      (a + b + ((k + 1 : ℕ) : ℤ) * 2 ^ 50).toNat := by
  rw [abs_le] at ha hb
  rw [Nat.cast_one, one_mul] at hb
  have hl : 0 ≤ a + (k : ℤ) * 2 ^ 50 := by linarith only [ha.1]
  have hr : 0 ≤ b + 2 ^ 50 := by linarith only [hb.1]
  rw [Nat.cast_add, Nat.cast_one,
    show a + b + ((k : ℤ) + 1) * 2 ^ 50 = a + (k : ℤ) * 2 ^ 50 + (b + 2 ^ 50) by ring]
  rw [Int.toNat_add hl hr]

/-- The running sum is updated by ordinary natural addition, with no
per-coordinate rounding or unpacking. -/
theorem short_sum_step {k : ℕ} {p q : ℤ × ℤ} (hp : ShortFits k p) (hq : ShortFits 1 q) :
    shortSumCode k p + shortEncode q = shortSumCode (k + 1) (p + q) := by
  simp only [shortSumCode, shortEncode, shortPack, Prod.fst_add, Prod.snd_add]
  rw [← short_digit_add hp.1 hq.1, ← short_digit_add hp.2 hq.2, mul_add]
  ac_rfl

/-- The binary representation of any complex number of modulus at
most two has adequate room in both fields. -/
theorem short_fits_norm {p : ℤ × ℤ} (h : ‖shortDecode p‖ ≤ 2) : ShortFits 1 p := by
  have hx := (Complex.abs_re_le_norm _).trans h
  have hy := (Complex.abs_im_le_norm _).trans h
  rw [(short_coords p).1, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2 ^ 48),
    div_le_iff₀ (by norm_num only : (0 : ℝ) < 2 ^ 48)] at hx
  rw [(short_coords p).2, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2 ^ 48),
    div_le_iff₀ (by norm_num only : (0 : ℝ) < 2 ^ 48)] at hy
  have hu : (2 : ℝ) * 2 ^ 48 ≤ 2 ^ 50 := by norm_num only
  rw [ShortFits, Nat.cast_one, one_mul]
  exact ⟨by exact_mod_cast hx.trans hu, by exact_mod_cast hy.trans hu⟩

/-- For a certified factor table, the analytic error and the exact
modulus bound suffice for safe packing at each positive index. -/
theorem short_factor_fits {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} {f : ℕ → ℤ × ℤ}
    (hf : ShortFactors s N (fun n => shortDecode (f n))) {n : ℕ} (hn : 0 < n) (hu : n ≤ N) :
    ShortFits 1 (f n) := by
  have he := short_factor_error hs hf n hn hu
  apply short_fits_norm
  have h := norm_sub_norm_le (shortDecode (f n)) ((n : ℂ) ^ (-s))
  linarith only [he, h, short_norm_le hs hn]

/-- The packed product agrees with signed nearest rounding on all
bounded input pairs, independently of the factorization. -/
theorem short_unsigned_mul {p q : ℤ × ℤ} (hp : ShortFits 1 p) (hq : ShortFits 1 q) :
    shortUnsigned (shortEncode p) (shortEncode q) = shortEncode (shortMul p q) := by
  rw [short_unsigned_eq, short_decode_one hp, short_decode_one hq]

/-- Encode each term independently, then accumulate by natural addition. -/
def shortPackedPrefix (f : ℕ → ℤ × ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => shortPackedPrefix f k + shortEncode (f (k + 1))

/-- A bounded prefix preserves the sum bound and the accumulated offset. -/
private theorem short_packed_sum {f : ℕ → ℤ × ℤ} {k : ℕ}
    (h : ∀ n, 0 < n → n ≤ k → ShortFits 1 (f n)) :
    ShortFits k (shortPrefix f k) ∧ shortPackedPrefix f k = shortSumCode k (shortPrefix f k) := by
  induction k with
  | zero =>
    refine ⟨?_, rfl⟩
    simp only [shortPrefix, ShortFits, abs_zero, Nat.cast_zero, zero_mul, le_refl, and_self]
  | succ k ih =>
    obtain ⟨hp, he⟩ := ih (fun n hn hu => h n hn (Nat.le_succ_of_le hu))
    have hq := h (k + 1) (Nat.succ_pos _) le_rfl
    rw [shortPrefix, shortPackedPrefix, he]
    exact ⟨short_fits_add hp hq, short_sum_step hp hq⟩

/-- The decoded sum agrees exactly with the existing endpoint prefix.
The 1600-term cap prevents carries between the two 64-bit fields. -/
theorem short_unpack_prefix {f : ℕ → ℤ × ℤ} {k : ℕ} (hk : k ≤ 1600)
    (h : ∀ n, 0 < n → n ≤ k → ShortFits 1 (f n)) :
    shortUnpack (shortPackedPrefix f k) k = shortPrefix f k := by
  obtain ⟨hp, he⟩ := short_packed_sum h
  rw [he, short_decode_sum hk hp]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
