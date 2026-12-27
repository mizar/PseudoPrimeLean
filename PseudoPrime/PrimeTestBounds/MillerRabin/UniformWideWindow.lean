/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Compat.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltParameters

/-! # Coprime wide windows for uniform Korselt triples -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For ordered Korselt parameters with a ≥ 2 and b ≥ 3, replacing q by
((p-1)(p+a)+3)/3 and factoring the difference at a=2 bounds the product pqr.
The polynomial bound itself is strictly below p^6/9 for p ≥ 5. -/
theorem korselt_parameter_product_le {p q r a : ℝ} (hp : 5 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : 2 ≤ a) (hap : a ≤ p) (he : a * (r - 1) = p * q - 1)
    (hb : 3 * (q - 1) ≤ (p - 1) * (p + a)) :
    18 * (p * q * r) ≤ p * (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 3) ∧
      p * (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 3) < 2 * p ^ 6 := by
  let Q := ((p - 1) * (p + a) + 3) / 3
  have hqQ : q ≤ Q := by
    dsimp only [Q]; linarith only [hb]
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have ha₀ : 0 < a := by linarith only [ha]
  have hR : r ≤ (p * Q - 1 + a) / a :=
    (le_div_iff₀ ha₀).mpr (by linarith only [he, mul_le_mul_of_nonneg_left hqQ hp₀])
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hqQ hp₀) hR hr (mul_nonneg hp₀ (hq.trans hqQ))
  have hs : 0 ≤ p * (a - 2) * (p - 1) * (p ^ 2 + 3 - 2 * a) * (p ^ 2 - p + 3) := by
    have h₁ : 0 ≤ p ^ 2 + 3 - 2 * a := by nlinarith only [sq_nonneg (p - 1), hap]
    have h₂ : 0 ≤ p ^ 2 - p + 3 := by nlinarith only [sq_nonneg (p - 1), hp]
    exact
      mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hp₀ (sub_nonneg.mpr ha)) (by linarith only [hp])) h₁) h₂
  constructor
  · apply (mul_le_mul_iff_left₀ (show 0 < 18 * a by linarith only [ha₀])).mp
    have h := (le_div_iff₀ ha₀).mp (hprod.trans_eq (mul_div_assoc _ _ _).symm)
    dsimp only [Q] at h
    nlinarith only [h, hs]
  · have h :=
      mul_nonneg (sub_nonneg.mpr hp)
        (show 0 ≤ p ^ 2 + 3 * p + 11 by linarith only [sq_nonneg p, hp])
    have hc : 0 < p ^ 3 - 2 * p ^ 2 - 4 * p - 3 := by nlinarith only [h]
    nlinarith only [mul_pos
        (mul_pos (by linarith only [hp] : 0 < p) (by linarith only [sq_nonneg p] : 0 < p ^ 2 + 1))
        hc]

/-- Every uniform Korselt triple with least factor p satisfies the sharp polynomial
bound of the quotient argument and hence 9n < p^6. -/
theorem uniform_polynomial_sixth {n p q r : ℕ} (hn : n = p * q * r) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hu : UniformKorseltTriple n) :
    18 * n ≤ p * (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 3) ∧ 9 * n < p ^ 6 := by
  obtain ⟨a, ha, hap, he, b, hb⟩ := uniformKorselt_ordered_parameters hn hp hq hr hpq hqr hu
  obtain ⟨h2, h3⟩ := uniform_quotient_residues hn hp hq hr hpq hqr hu he hb
  have ha₂ := Nat.le_of_dvd ha h2
  have hb₃ : 3 ≤ b := h3 ▸ Nat.mod_le b 4
  have hqt := (Nat.mul_le_mul_left (q - 1) hb₃).trans_eq hb.symm
  have hp₅ : 5 ≤ p := by
    by_contra! hf
    have hne (x : ℕ) (hx : x.Prime) : x ≠ 4 := fun h ↦ (by decide : ¬Nat.Prime 4) (h ▸ hx)
    have hp₃ : p = 3 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hf) (hne p hp)))
        (ha₂.trans_lt hap)
    have ha' : a = 2 := Nat.le_antisymm (Nat.le_of_lt_succ (hap.trans_eq hp₃)) ha₂
    rw [hp₃, ha'] at hqt
    have hq₅ : 5 ≤ q := Nat.lt_of_le_of_ne (hp₃.symm.trans_lt hpq : 3 < q) (hne q hq).symm
    exact
      (by decide : ¬(5 - 1) * 3 ≤ (3 - 1) * (3 + 2))
        ((Nat.mul_le_mul_right 3 (Nat.sub_le_sub_right hq₅ 1)).trans hqt)
  have he' : (a : ℝ) * ((r : ℝ) - 1) = (p : ℝ) * q - 1 := by
    simpa only [Nat.cast_mul, Nat.cast_sub hr.pos, Nat.cast_sub (Nat.mul_pos hp.pos hq.pos),
      Nat.cast_one] using congrArg (Nat.cast (R := ℝ)) he
  have hb' := Nat.cast_le (α := ℝ).mpr hqt
  simp only [Nat.cast_mul, Nat.cast_sub hq.pos, Nat.cast_sub hp.pos, Nat.cast_one,
    Nat.cast_add] at hb'
  have hh :=
    korselt_parameter_product_le (by exact_mod_cast hp₅) (Nat.cast_nonneg q) (Nat.cast_nonneg r)
      (by exact_mod_cast ha₂) (by exact_mod_cast hap.le) he'
      (by simpa only [Nat.cast_ofNat, mul_comm (q - 1 : ℝ) 3] using hb')
  rw [hn]
  constructor
  · exact_mod_cast hh.1
  · have hlt := hh.1.trans_lt hh.2
    exact_mod_cast (show 9 * ((p : ℝ) * q * r) < (p : ℝ) ^ 6 by linarith only [hlt])

/-- The exponential at log 91 supplies a lower bound for its ratio to L.
Together with the stronger sixth-power bound this pays for the wide window. -/
private theorem exp_window {L scale : ℝ} (hL : 91 ≤ L) (hs : 0 ≤ scale) (hu : scale ≤ 26 / 25) :
    ((scale * L / 2) ^ 4) ^ 6 ≤ 9 * Real.exp L := by
  have hL₀ : 0 ≤ L := (by norm_num only : (0 : ℝ) ≤ 91).trans hL
  have he : (44 : ℝ) ≤ Real.exp (91 / 24) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 91 / 24) 11)
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one]
  have hratio : 44 / 91 * L ≤ Real.exp (L / 24) := by
    calc
      _ ≤ 44 * ((L - 91) / 24 + 1) := by linarith only [hL]
      _ ≤ Real.exp (91 / 24) * Real.exp ((L - 91) / 24) :=
        mul_le_mul he (Real.add_one_le_exp _) (by linarith only [hL]) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]; congr 1; ring
  have hscaled : scale * L / 2 ≤ 13 / 25 * L := by
    exact
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hL₀) (by norm_num only)).trans_eq
        (by ring)
  have hf := pow_le_pow_left₀ (div_nonneg (mul_nonneg hs hL₀) (by norm_num only)) hscaled 24
  have hg := pow_le_pow_left₀ (mul_nonneg (by norm_num only) hL₀) hratio 24
  have hcoeff : (13 / 25 * L) ^ 24 ≤ 9 * (44 / 91 * L) ^ 24 := by
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num only) (pow_nonneg hL₀ _)
  rw [← Real.exp_natCast_mul,
    show ((24 : ℕ) : ℝ) * (L / 24) = L by
      norm_num only [Nat.cast_ofNat]; ring] at hg
  rw [← pow_mul]
  exact hf.trans (hcoeff.trans (mul_le_mul_of_nonneg_left hg (by norm_num only)))

/-- For an ordered uniform Korselt triple, the enlarged cutoff used by
the Gaussian comparisons still has square below the smallest prime factor. -/
theorem uniform_scaled_window_lt_prime {n p q r : ℕ} (hn : n = p * q * r) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hu : UniformKorseltTriple n)
    (hL : 91 ≤ Real.log n) {scale : ℝ} (hs : 0 ≤ scale) (hmax : scale ≤ 26 / 25) :
    (scale * Real.log n / 2) ^ 4 < (p : ℝ) := by
  have hnpos : 0 < n := hn ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hb : 9 * (n : ℝ) < (p : ℝ) ^ 6 := by
    exact_mod_cast (uniform_polynomial_sixth hn hp hq hr hpq hqr hu).2
  have hw := exp_window hL hs hmax
  rw [Real.exp_log (Nat.cast_pos.mpr hnpos)] at hw
  by_contra! h
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p) h 6
  linarith only [hw, hb, hpow]

/-- If the logarithm of an ordered uniform Korselt triple is at least 91,
its least prime exceeds the square of the quarter-square cutoff. Combine the
sixth-power product bound with exponential growth to justify the wide window. -/
theorem uniform_wideWindow_lt_prime {n p q r : ℕ} (hn : n = p * q * r) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hu : UniformKorseltTriple n)
    (hL : 91 ≤ Real.log n) : (Real.log n / 2) ^ 4 < (p : ℝ) := by
  simpa only [one_mul] using
    uniform_scaled_window_lt_prime hn hp hq hr hpq hqr hu hL (scale := 1) (by norm_num only)
      (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
