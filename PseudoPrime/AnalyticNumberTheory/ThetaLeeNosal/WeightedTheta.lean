/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096
import all PseudoPrime.Data.Popcount
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Data.Nat.Bitwise

/-! # Weighted theta increments from a shared sieve -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- A live bit in a clipped byte certifies a prime within the right endpoint
whose logarithm dominates the common weight. Scan the bits in increasing
order and count only the corresponding disjoint jumps of theta. -/
private theorem clipped_scan {a b z n : ℕ} {c : ℝ}
    (ok :
      ∀ i < n,
        z.testBit i = true →
          (a + 2 * i + 1).Prime ∧ a + 2 * i + 1 ≤ b ∧ c ≤ Real.log (a + 2 * i + 1 : ℕ)) :
    (Data.bitCountPrefix n z : ℝ) * c ≤
      Chebyshev.theta (min (a + 2 * n) b : ℕ) - Chebyshev.theta (min a b : ℕ) := by
  induction n with
  | zero =>
    simp only [Data.bitCountPrefix, Nat.cast_zero, zero_mul, Nat.mul_zero, Nat.add_zero, sub_self,
      le_refl]
  | succ n ih =>
    have h := ih (fun i hi ↦ ok i (hi.trans (Nat.lt_succ_self n)))
    rw [Nat.mul_succ, ← Nat.add_assoc, Data.bitCountPrefix]
    by_cases hb : z.testBit n = true
    · obtain ⟨hp, hle, hl⟩ := ok n (Nat.lt_succ_self n) hb
      have hg := hl.trans (prime_step hp (Nat.succ_pos _) le_rfl)
      have hm := Chebyshev.theta_mono (Nat.cast_le.mpr (le_min (Nat.le_succ (a + 2 * n + 1)) hle))
      rw [min_eq_left ((Nat.le_succ _).trans hle)] at h
      rw [ite_eq_left hb, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [h, hg, hm]
    have hm :=
      Chebyshev.theta_mono (Nat.cast_le.mpr (min_le_min_right b (Nat.le_add_right (a + 2 * n) 2)))
    rw [ite_eq_right hb, Nat.add_zero]
    linarith only [h, hm]

/-- A table lookup on the low eight bits implements the clipped scan.
Reducing modulo 256 leaves each relevant bit unchanged. -/
private theorem clipped_byte {a b z : ℕ} {c : ℝ}
    (ok :
      ∀ i < 8,
        z.testBit i = true →
          (a + 2 * i + 1).Prime ∧ a + 2 * i + 1 ≤ b ∧ c ≤ Real.log (a + 2 * i + 1 : ℕ)) :
    (byteCount z : ℝ) * c ≤
      Chebyshev.theta (min (a + 16) b : ℕ) - Chebyshev.theta (min a b : ℕ) := by
  let v : Fin 256 := ⟨z % 256, Nat.mod_lt _ (by decide)⟩
  have he : byteCount z = Data.bitCountPrefix 8 v.val := by
    rw [← byte_checked]
    have hmask (n : ℕ) : Nat.land n 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8
    simp only [byteCount, v, hmask, Nat.mod_mod]
  rw [he]
  apply clipped_scan
  intro i hi hb
  change (z % 2 ^ 8).testBit i = true at hb
  simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hb
  exact ok i hi hb

/-- The strict affine logarithm estimate also gives a closed lower bound.
Subtract the increment before applying the strict estimate at any smaller
anchor, then restore it using the order characterization by strict cuts. -/
theorem log_affine_closed {a b y L : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b)
    (hL : L ≤ Real.log a) : L + 2 / (a + b) * (y - a) ≤ Real.log y := by
  apply le_of_forall_lt
  intro x hx
  have h :=
    Analysis.log_gt_affine_of_anchor ha (hay.trans hyb) hay hyb
      ((sub_lt_iff_lt_add.mpr hx).trans_le hL)
  rwa [sub_add_cancel] at h

/-- A live bit of the odd sieve lies below its width even in a partial byte.
Combining this mask bound with the factor basis puts the certified prime
inside the original interval, including an odd right endpoint. -/
private theorem clipped_prime {a b i : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b + 1 < (4096 + 1) * (4096 + 1))
    (hz : (liveBits basis a ((b - a + 1) / 2)).testBit i = true) :
    (a + 2 * i + 1).Prime ∧ a + 2 * i + 1 ≤ b := by
  let w := (b - a + 1) / 2
  have hi : i < w := by
    by_contra hn
    change (liveBits basis a w).testBit i = true at hz
    simp only [liveBits, Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, decide_eq_false hn, Bool.false_and, bne_self_eq_false] at hz
    exact Bool.noConfusion hz
  have hw : 2 * w ≤ b - a + 1 := Nat.mul_div_le _ _
  have he := Nat.add_sub_of_le hab
  have hu : a + 2 * w ≤ b + 1 := by linarith only [hw, he]
  have hp := live_is_prime basis (fun _ ↦ coversPacked) ha (hu.trans_lt hb) hi hz
  rw [Nat.add_right_comm] at hp
  exact ⟨hp, by linarith only [hu, hi]⟩

/-- A byte at index j starts at offset 16j. Two consecutive bytes use the
same affine lower bound at offset 32 floor(j/2) + 1. The common denominator
is cleared before computing the total so only one rounding is needed. -/
private def bytePrice (a b S T j : ℕ) : ℕ :=
  T * (a + b) + 2 * S * (32 * (j / 2) + 1)

/-- The scaled price at a bin's leftmost odd integer bounds the price at
any live position in either of its bytes. The anchor tick T can be any
certified lower bound for S times the logarithm of a. -/
private theorem price_le {a b S T j y : ℕ} (ha : 1 ≤ a) (hS : 0 < S) (ht : (T : ℝ) ≤ S * Real.log a)
    (hy : a + 16 * j + 1 ≤ y) (hb : y ≤ b) :
    (bytePrice a b S T j : ℝ) / ((S : ℝ) * (a + b)) ≤ Real.log y := by
  have hs : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have h0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hd : (0 : ℝ) < a + (b : ℝ) := add_pos_of_pos_of_nonneg h0 (Nat.cast_nonneg _)
  have hj : a + 32 * (j / 2) + 1 ≤ y := by linarith only [hy, Nat.mul_div_le j 2]
  have hm : (a : ℝ) + 32 * ((j / 2 : ℕ) : ℝ) + 1 ≤ y := by exact_mod_cast hj
  have hay : (a : ℝ) ≤ y :=
    Nat.cast_le.mpr (((Nat.le_add_right a _).trans (Nat.le_succ _)).trans hy)
  have hl :=
    log_affine_closed h0 hay (Nat.cast_le.mpr hb)
      ((div_le_iff₀ hs).mpr (ht.trans_eq (mul_comm _ _)))
  apply le_trans _ hl
  simp only [bytePrice, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  apply (div_le_iff₀ (mul_pos hs hd)).2
  rw [add_mul, ← mul_assoc, div_mul_cancel₀ _ hs.ne',
    mul_right_comm (2 / ((a : ℝ) + b)) _ ((S : ℝ) * (a + b)), mul_comm (S : ℝ), ← mul_assoc,
    div_mul_cancel₀ _ hd.ne']
  linarith only [mul_le_mul_of_nonneg_left hm hs.le]

/-- Sum the scaled counts in the first n bytes of a single live mask.
Reading each byte from the same mask avoids a fresh sieve for every bin. -/
private def weightedBytes (a b S T z : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun j acc ↦ acc + byteCount (z >>> (8 * j)) * bytePrice a b S T j)

/-- Sum clipped theta increments across successive bytes. Bounds at intermediate
endpoints telescope, even when the final byte extends past b. -/
private theorem weightedBytes_le {a b S T : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b + 1 < (4096 + 1) * (4096 + 1)) (hS : 0 < S) (ht : (T : ℝ) ≤ S * Real.log a) (n : ℕ) :
    let z := liveBits basis a ((b - a + 1) / 2)
    (weightedBytes a b S T z n : ℝ) / ((S : ℝ) * (a + b)) ≤
      Chebyshev.theta (min (a + 16 * n) b : ℕ) - Chebyshev.theta a := by
  intro z
  induction n with
  | zero =>
    change ((0 : ℕ) : ℝ) / _ ≤ _
    simp only [Nat.cast_zero, zero_div, Nat.mul_zero, Nat.add_zero, min_eq_left hab, sub_self,
      le_refl]
  | succ j
    ih =>
    have hg :=
      clipped_byte (a := a + 16 * j) (b := b) (z := z >>> (8 * j)) (c :=
        (bytePrice a b S T j : ℝ) / ((S : ℝ) * (a + b)))
        (by
          intro i _ hz
          rw [Nat.testBit_shiftRight] at hz
          obtain ⟨hp, hy⟩ := clipped_prime ha hab hb hz
          rw [show a + 2 * (8 * j + i) + 1 = a + 16 * j + 2 * i + 1 by ring] at hp hy
          exact ⟨hp, hy, price_le ha hS ht (Nat.succ_le_succ (Nat.le_add_right _ _)) hy⟩)
    change
      ((weightedBytes a b S T z j + byteCount (z >>> (8 * j)) * bytePrice a b S T j : ℕ) : ℝ) / _ ≤
        _
    rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, Nat.mul_succ, ← Nat.add_assoc]
    exact (add_le_add ih hg).trans_eq (by ring)

/-- Integer lower tick for the theta increment on (a,b]. Use a single sieve
with trial factors through 4096. Each 32-integer bin shares an affine price,
and division by the common denominator rounds down only after summation. -/
def weightedThetaTick (a b S T : ℕ) : ℕ :=
  let w := (b - a + 1) / 2
  weightedBytes a b S T (liveBits basis a w) ((w + 7) / 8) / (a + b)

/-- For a positive scale and a certified starting logarithm tick, the weighted
sieve gives a lower tick for the full theta increment. The sieve radius is
valid through b+1 and clipping accounts for both possible endpoint parities. -/
theorem weightedThetaTick_le {a b S T : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b + 1 < (4096 + 1) * (4096 + 1)) (hS : 0 < S) (ht : (T : ℝ) ≤ S * Real.log a) :
    (weightedThetaTick a b S T : ℝ) ≤ S * (Chebyshev.theta b - Chebyshev.theta a) := by
  let w := (b - a + 1) / 2
  let n := (w + 7) / 8
  let v := weightedBytes a b S T (liveBits basis a w) n
  have h0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hd : (0 : ℝ) < a + (b : ℝ) := add_pos_of_pos_of_nonneg h0 (Nat.cast_nonneg _)
  have hs : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hm := Chebyshev.theta_mono (Nat.cast_le.mpr (min_le_right (a + 16 * n) b))
  have hg := (weightedBytes_le ha hab hb hS ht n).trans (sub_le_sub hm le_rfl)
  have hv : ((v / (a + b) : ℕ) : ℝ) * (a + (b : ℝ)) ≤ v := by
    exact_mod_cast Nat.div_mul_le_self v (a + b)
  apply le_of_mul_le_mul_right _ hd
  apply hv.trans
  rw [mul_assoc, mul_comm (Chebyshev.theta b - Chebyshev.theta a), ← mul_assoc]
  exact (div_le_iff₀ (mul_pos hs hd)).mp hg |>.trans_eq (mul_comm _ _)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
