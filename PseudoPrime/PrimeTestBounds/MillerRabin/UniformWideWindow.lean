/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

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
    have hpnot4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    have hp₃ : p = 3 := by omega
    have ha' : a = 2 := by omega
    rw [hp₃, ha'] at hqt
    have hq₅ : 5 ≤ q := by
      have hodd := hq.odd_of_ne_two (hp.two_le.trans_lt hpq).ne'
      obtain ⟨i, hi⟩ := hodd
      omega
    omega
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

/-- For an ordered uniform Korselt triple, its product is strictly less than
twice the sixth power of its least prime. The quotient parameter bounds the other
two factors and hence controls the coprime window for character sums. -/
theorem uniform_lt_twice_sixth {n p q r : ℕ} (hn : n = p * q * r) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hu : UniformKorseltTriple n) : n < 2 * p ^ 6 := by
  have h := (uniform_polynomial_sixth hn hp hq hr hpq hqr hu).2
  omega

private theorem exp_window {L scale : ℝ} (hL : 465 ≤ L) (hs : 0 ≤ scale) (hu : scale ≤ 26 / 25) :
    2 * ((scale * L / 2) ^ 4) ^ 6 ≤ Real.exp L := by
  have h0 : 0 ≤ L := le_trans (by norm_num only : (0 : ℝ) ≤ 465) hL
  have h := Real.pow_div_factorial_le_exp (L / 24) (div_nonneg h0 (by norm_num only)) 3
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one,
    mul_one] at h
  have hpow := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 465) hL 2
  have hex : L ≤ Real.exp (L / 24) := by nlinarith only [h, h0, mul_le_mul_of_nonneg_right hpow h0]
  have he := pow_le_pow_left₀ h0 hex 24
  rw [← Real.exp_natCast_mul] at he
  have heq : (24 : ℝ) * (L / 24) = L := by ring
  rw [show ((24 : ℕ) : ℝ) * (L / 24) = L from heq] at he
  have hscaled : scale * L / 2 ≤ 3 / 4 * L := by
    apply (div_le_iff₀ (by norm_num only : (0 : ℝ) < 2)).2
    exact (mul_le_mul_of_nonneg_right hu h0).trans (by linarith only [h0])
  have hpow' := pow_le_pow_left₀ (div_nonneg (mul_nonneg hs h0) (by norm_num only)) hscaled 24
  rw [mul_pow] at hpow'
  rw [← pow_mul]
  norm_num only [Nat.reduceMul]
  exact
    (show 2 * (scale * L / 2) ^ 24 ≤ L ^ 24 from by linarith only [hpow', pow_nonneg h0 24]).trans
      he

/-- For an ordered uniform Korselt triple, the enlarged cutoff used by
the Gaussian comparisons still has square below the smallest prime factor. -/
theorem uniform_scaled_window_lt_prime {n p q r : ℕ} (hn : n = p * q * r) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hu : UniformKorseltTriple n)
    (hL : 465 ≤ Real.log n) {scale : ℝ} (hs : 0 ≤ scale) (hmax : scale ≤ 26 / 25) :
    (scale * Real.log n / 2) ^ 4 < (p : ℝ) := by
  have hnpos : 0 < n := hn ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hb : (n : ℝ) < 2 * (p : ℝ) ^ 6 := by
    exact_mod_cast uniform_lt_twice_sixth hn hp hq hr hpq hqr hu
  have hw := exp_window hL hs hmax
  rw [Real.exp_log (Nat.cast_pos.mpr hnpos)] at hw
  by_contra! h
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p) h 6
  linarith only [hw, hb, hpow]

/-- If the logarithm of an ordered uniform Korselt triple is at least 465,
its least prime exceeds the square of the quarter-square cutoff. Combine the
sixth-power product bound with exponential growth to justify the wide window. -/
theorem uniform_wideWindow_lt_prime {n p q r : ℕ} (hn : n = p * q * r) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hu : UniformKorseltTriple n)
    (hL : 465 ≤ Real.log n) : (Real.log n / 2) ^ 4 < (p : ℝ) := by
  simpa only [one_mul] using
    uniform_scaled_window_lt_prime hn hp hq hr hpq hqr hu hL (scale := 1) (by norm_num only)
      (by norm_num only)

/-- Every positive integer up to the square of the quarter cutoff is coprime to
a uniform Korselt triple of logarithm at least 465. The ordered least factor
exceeds the entire summation window, so each of the three factors is coprime. -/
theorem uniform_wideWindow_coprime {n m : ℕ} (hu : UniformKorseltTriple n) (hL : 465 ≤ Real.log n)
    (hm : 0 < m) (hwin : (m : ℝ) ≤ (Real.log n / 2) ^ 4) : m.Coprime n := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hn⟩ := uniform_korselt_ordered hu
  have hmp : m < p := by
    exact_mod_cast hwin.trans_lt (uniform_wideWindow_lt_prime hn hp hq hr hpq hqr hu hL)
  have cop {s : ℕ} (hs : s.Prime) (hlt : m < s) : m.Coprime s :=
    (hs.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hm hd))).symm
  rw [hn]
  exact
    ((cop hp hmp).mul_right (cop hq (hmp.trans hpq))).mul_right (cop hr (hmp.trans (hpq.trans hqr)))

end PseudoPrime.PrimeTestBounds.MillerRabin
