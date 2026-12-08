/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Integer logarithm bounds from outward-rounded odd Taylor sums -/

namespace PseudoPrime.Analysis

private def divUp (a b : ℕ) : ℕ :=
  (a + b - 1) / b

private theorem div_down_le {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b :=
  (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

private theorem div_le_up {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (divUp a b : ℝ) := by
  have h := Nat.lt_mul_div_succ (a + b - 1) hb
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b ((a + b - 1) / b)] at h
  have ha := Nat.sub_add_cancel (show 1 ≤ a + b from hb.trans_le (Nat.le_add_left b a))
  have h' := Nat.succ_le_of_lt h
  rw [Nat.succ_eq_add_one, ha] at h'
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.le_of_add_le_add_right h')

private def covers (s : ℕ) (v : ℕ × ℕ) (x : ℝ) : Prop :=
  (v.1 : ℝ) ≤ s * x ∧ s * x ≤ (v.2 : ℝ)

private def mulTicks (s : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 * b.1 / s, divUp (a.2 * b.2) s)

private theorem mul_ticks_covers {s : ℕ} (hs : 0 < s) {a b : ℕ × ℕ} {x y : ℝ} (hx : 0 ≤ x)
    (ha : covers s a x) (hb : covers s b y) : covers s (mulTicks s a b) (x * y) := by
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hl := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg hs'.le hx)
  have hu := mul_le_mul ha.2 hb.2 (hb.1.trans' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h₀ := div_down_le (a := a.1 * b.1) hs
  have h₁ := div_le_up (a := a.2 * b.2) hs
  simp only [Nat.cast_mul] at h₀ h₁
  have hrew : (s : ℝ) * x * (s * y) / s = s * (x * y) := by
    rw [show (s : ℝ) * x * (s * y) = (s * (x * y)) * s by ring]
    exact mul_div_cancel_right₀ _ hs'.ne'
  exact
    ⟨h₀.trans ((div_le_div_of_nonneg_right hl hs'.le).trans_eq hrew),
      hrew.symm.le.trans ((div_le_div_of_nonneg_right hu hs'.le).trans h₁)⟩

private def oddTicks (s : ℕ) (r : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | n + 1, j, t =>
    let rest := oddTicks s r n (j + 1) (mulTicks s t r)
    (2 * t.1 / (2 * j + 1) + rest.1, divUp (2 * t.2) (2 * j + 1) + rest.2)

private theorem odd_term_lower (j : ℕ) {s : ℕ} {t : ℕ × ℕ} {x : ℝ} (ht : covers s t x) :
    ((2 * t.1 / (2 * j + 1) : ℕ) : ℝ) ≤ s * (2 * x / (2 * j + 1)) := by
  have hd : 0 < 2 * j + 1 := Nat.succ_pos _
  have h₀ := div_down_le (a := 2 * t.1) hd
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h₀
  have hl :=
    h₀.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 (by norm_num only : (0 : ℝ) ≤ 2))
        ((Nat.cast_pos (α := ℝ)).mpr hd).le)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hl
  exact hl.trans_eq (by ring)

private theorem odd_term_upper (j : ℕ) {s : ℕ} {t : ℕ × ℕ} {x : ℝ} (ht : covers s t x) :
    s * (2 * x / (2 * j + 1)) ≤ (divUp (2 * t.2) (2 * j + 1) : ℝ) := by
  have hd : 0 < 2 * j + 1 := Nat.succ_pos _
  have h₁ := div_le_up (a := 2 * t.2) hd
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h₁
  have hu :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num only : (0 : ℝ) ≤ 2))
          ((Nat.cast_pos (α := ℝ)).mpr hd).le).trans
      h₁
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hu
  exact (le_of_eq (by ring)).trans hu

private theorem odd_ticks_cover {s : ℕ} (hs : 0 < s) {r : ℕ × ℕ} {y : ℝ} (hr : covers s r y)
    (hy : 0 ≤ y) (n j : ℕ) {t : ℕ × ℕ} {x : ℝ} (hx : 0 ≤ x) (ht : covers s t x) :
    covers s (oddTicks s r n j t)
      (∑ i ∈ Finset.range n, 2 * x * y ^ i / (2 * ((j + i : ℕ) : ℝ) + 1)) := by
  induction n generalizing j t x with
  | zero =>
    simp only [oddTicks, covers, Finset.sum_range_zero, Nat.cast_zero, mul_zero, le_rfl, and_self]
  | succ n ih =>
    have htail := ih (j + 1) (mul_nonneg hx hy) (mul_ticks_covers hs hx ht hr)
    have hreindex :
      (∑ i ∈ Finset.range (n + 1), 2 * x * y ^ i / (2 * ((j + i : ℕ) : ℝ) + 1)) =
        2 * x / (2 * (j : ℝ) + 1) +
          ∑ i ∈ Finset.range n, 2 * (x * y) * y ^ i / (2 * ((j + 1 + i : ℕ) : ℝ) + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_right_comm j 1 i, Nat.add_assoc, pow_succ]
      ring
    rw [hreindex]
    simp only [oddTicks, covers, mul_add, Nat.cast_add] at htail ⊢
    exact ⟨add_le_add (odd_term_lower j ht) htail.1, add_le_add (odd_term_upper j ht) htail.2⟩

-- Keep symbolic ticks folded while the enclosure proof compares inequalities.
attribute [local irreducible] oddTicks mulTicks

private def logTickScale : ℕ :=
  1099511627776

/-- Integer lower and upper logarithm ticks at scale `2^40` for a ratio
in `[1,2]`. The odd Taylor terms at `(num - den)/(num + den)` are
rounded outward and the upper result includes one tick for the omitted
tail. Binary scaling extends this calculation to large integer inputs. -/
public def logUnitTicks (num den : ℕ) : ℕ × ℕ :=
  let s := logTickScale
  let z := (s * (num - den) / (num + den), divUp (s * (num - den)) (num + den))
  let t := oddTicks s (mulTicks s z z) 16 0 z
  (t.1, t.2 + 1)

private theorem scaled_log_odd_bounds {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 3) :
    let T := ∑ i ∈ Finset.range 16, 2 * z * (z * z) ^ i / (2 * (i : ℝ) + 1)
    (1099511627776 : ℝ) * T ≤ 1099511627776 * Real.log ((1 + z) / (1 - z)) ∧
      1099511627776 * Real.log ((1 + z) / (1 - z)) ≤ 1099511627776 * T + 1 := by
  intro T
  let S : ℝ := ∑ i ∈ Finset.range 16, z ^ (2 * i + 1) / (2 * i + 1)
  have hsum : T = 2 * S := by
    dsimp only [S, T]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, pow_one, pow_mul, pow_two]
    ring
  have hl := Real.sum_range_le_log_div hz₀ (hz₁.trans_lt (by norm_num only)) 16
  have hu := Real.log_div_le_sum_range_add hz₀ (hz₁.trans_lt (by norm_num only)) 16
  change S ≤ 1 / 2 * Real.log ((1 + z) / (1 - z)) at hl
  change 1 / 2 * Real.log ((1 + z) / (1 - z)) ≤ S + z ^ 33 / (1 - z ^ 2) at hu
  have hsq := pow_le_pow_left₀ hz₀ hz₁ 2
  have hd : 0 < 1 - z ^ 2 := by linarith only [hsq]
  have hpow :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hz₁ 33)
      (show (0 : ℝ) ≤ 2199023255552 by norm_num only)
  have htail : 2199023255552 * z ^ 33 / (1 - z ^ 2) ≤ 1 :=
    (div_le_iff₀ hd).mpr
      (by
        linarith only [hsq, hpow,
          show (2199023255552 : ℝ) * (1 / 3) ^ 33 ≤ 1 - (1 / 3 : ℝ) ^ 2 by norm_num only])
  have hℓ := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 2199023255552 by norm_num only)
  have hᵤ := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2199023255552 by norm_num only)
  rw [hsum]
  constructor
  · linarith only [hℓ]
  · rw [mul_add, ← mul_div_assoc] at hᵤ
    linarith only [hᵤ, htail]

/-- On positive denominators with `den ≤ num ≤ 2 * den`, the integer log
ticks enclose the scaled real logarithm. The odd series upper remainder
is smaller than one tick at the prescribed scale. -/
public theorem log_unit_ticks_sound {num den : ℕ} (hd : 0 < den) (hlo : den ≤ num)
    (hhi : num ≤ 2 * den) :
    ((logUnitTicks num den).1 : ℝ) ≤ 1099511627776 * Real.log ((num : ℝ) / den) ∧
      1099511627776 * Real.log ((num : ℝ) / den) ≤ ((logUnitTicks num den).2 : ℝ) := by
  let s := logTickScale
  let z := ((num : ℝ) - den) / (num + den)
  let a := (s * (num - den) / (num + den), divUp (s * (num - den)) (num + den))
  have hs : 0 < s := by decide
  have hden : 0 < num + den := hd.trans_le (Nat.le_add_left _ _)
  have hden' : 0 < ((num : ℝ) + den) := by exact_mod_cast hden
  have hlo' : (den : ℝ) ≤ num := by exact_mod_cast hlo
  have hhi' : (num : ℝ) ≤ 2 * den := by exact_mod_cast hhi
  have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hlo') hden'.le
  have hz₁ : z ≤ 1 / 3 := (div_le_iff₀ hden').mpr (by linarith only [hhi'])
  have hza : covers s a z := by
    constructor
    · have h := div_down_le (a := s * (num - den)) hden
      simpa only [a, z, Nat.cast_mul, Nat.cast_sub hlo, Nat.cast_add, mul_div_assoc] using h
    · have h := div_le_up (a := s * (num - den)) hden
      simpa only [a, z, Nat.cast_mul, Nat.cast_sub hlo, Nat.cast_add, mul_div_assoc] using h
  have h := odd_ticks_cover hs (mul_ticks_covers hs hz₀ hza hza) (mul_nonneg hz₀ hz₀) 16 0 hz₀ hza
  have he : (1 + z) / (1 - z) = (num : ℝ) / den := by
    apply (div_eq_div_iff (by linarith only [hz₁]) (Nat.cast_ne_zero.mpr hd.ne')).mpr
    have h := div_mul_cancel₀ (((num : ℝ) - den)) hden'.ne'
    change z * ((num : ℝ) + den) = (num : ℝ) - den at h
    linear_combination h
  have hscale : (s : ℝ) = 1099511627776 := by simp only [s, logTickScale, Nat.cast_ofNat]
  have hb := scaled_log_odd_bounds hz₀ hz₁
  obtain ⟨hl, hu⟩ := h
  simp only [zero_add, hscale] at hl hu
  dsimp only at hb
  rw [he] at hb
  let v := oddTicks s (mulTicks s a a) 16 0 a
  unfold logUnitTicks
  change
    (v.1 : ℝ) ≤ 1099511627776 * Real.log ((num : ℝ) / den) ∧
      1099511627776 * Real.log ((num : ℝ) / den) ≤ ((v.2 + 1 : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨hl.trans hb.1, hb.2.trans (add_le_add hu le_rfl)⟩

-- Binary scaling uses the unit enclosure without reducing its integer loop.
attribute [local irreducible] logUnitTicks

/-- For a positive ratio at least one, reduce the mantissa to `[1,2]`
using the binary logarithm of the integer quotient. Add the corresponding
multiple of the enclosed logarithm of two. The output has scale `2^40`. -/
public def logRatioTicks (num den : ℕ) : ℕ × ℕ :=
  let k := (num / den).log2
  let v := logUnitTicks num (den * 2 ^ k)
  let two := logUnitTicks 2 1
  (v.1 + k * two.1, v.2 + k * two.2)

/-- The integer ratio ticks enclose the real logarithm for `0 < den ≤ num`.
In particular, denominator one supplies integer logarithms for the
Chebyshev anchor computation. -/
public theorem log_ratio_ticks_sound {num den : ℕ} (hd : 0 < den) (hn : den ≤ num) :
    ((logRatioTicks num den).1 : ℝ) ≤ 1099511627776 * Real.log ((num : ℝ) / den) ∧
      1099511627776 * Real.log ((num : ℝ) / den) ≤ ((logRatioTicks num den).2 : ℝ) := by
  let k := (num / den).log2
  let d := den * 2 ^ k
  have hq := (Nat.log2_eq_iff (Nat.div_pos hn hd).ne').mp (rfl : (num / den).log2 = k)
  have hd₀ : 0 < d := Nat.mul_pos hd (Nat.two_pow_pos k)
  have hlo : d ≤ num := (Nat.mul_comm den (2 ^ k)).le.trans ((Nat.le_div_iff_mul_le hd).mp hq.1)
  have hhi : num ≤ 2 * d := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp hq.2
    rw [pow_succ] at h
    exact
      h.le.trans_eq
        (show 2 ^ k * 2 * den = 2 * d by
          dsimp only [d]; ac_rfl)
  have hunit := log_unit_ticks_sound hd₀ hlo hhi
  have htwo := log_unit_ticks_sound (num := 2) (den := 1) (by decide) (by decide) (by decide)
  have hpow : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num only) _
  have hdiv : 0 < (num : ℝ) / d :=
    div_pos (Nat.cast_pos.mpr (hd.trans_le hn)) (Nat.cast_pos.mpr hd₀)
  have hmul : (2 : ℝ) ^ k * ((num : ℝ) / d) = (num : ℝ) / den := by
    rw [show (d : ℝ) = (den : ℝ) * 2 ^ k by
        simp only [d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat],
      ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hpow.ne']
  have hlog : Real.log ((num : ℝ) / den) = k * Real.log 2 + Real.log ((num : ℝ) / d) := by
    rw [← hmul, Real.log_mul hpow.ne' hdiv.ne', Real.log_pow]
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at htwo
  have hleft := mul_le_mul_of_nonneg_left htwo.1 (Nat.cast_nonneg k)
  have hright := mul_le_mul_of_nonneg_left htwo.2 (Nat.cast_nonneg k)
  have he :
    (1099511627776 : ℝ) * Real.log ((num : ℝ) / den) =
      1099511627776 * Real.log ((num : ℝ) / d) + k * (1099511627776 * Real.log 2) := by
    rw [hlog, mul_add, add_comm, mul_left_comm (1099511627776 : ℝ) (k : ℝ)]
  unfold logRatioTicks
  rw [he]
  simp only [Nat.cast_add, Nat.cast_mul]
  exact ⟨add_le_add hunit.1 hleft, add_le_add hunit.2 hright⟩

end PseudoPrime.Analysis
