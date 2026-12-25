/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSelbergMass

/-! # A rational majorant for the Selberg Euler product -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The Euler factor is included exactly at prime indices. Writing
the product over a range allows induction by one integer at a time. -/
private noncomputable def localFactor (n : ℕ) : ℝ :=
  if n.Prime then 1 + 2 / ((n : ℝ) * (n - 1)) else 1

/-- The first five primes give the initial product, below the
rational majorant at eleven. -/
private theorem local_factor_initial :
    (∏ p ∈ Finset.range (11 + 1), localFactor p) ≤ 3.8 * ((11 : ℝ) - 1) / (11 + 1) := by
  have h : (Finset.range (11 + 1)).filter Nat.Prime = {2, 3, 5, 7, 11} := by decide
  unfold localFactor
  rw [← Finset.prod_filter, h]
  rw [Finset.prod_insert (by decide : 2 ∉ ({3, 5, 7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : 3 ∉ ({5, 7, 11} : Finset ℕ)),
    Finset.prod_insert (by decide : 5 ∉ ({7, 11} : Finset ℕ)),
    Finset.prod_pair (by decide : (7 : ℕ) ≠ 11)]
  norm_num only [Nat.cast_ofNat]

/-- For n at least eleven the ratio of successive majorants dominates
even the factor obtained by treating n+1 as prime. Clearing positive
denominators leaves the constant gap four. -/
private theorem rational_factor_step {n : ℝ} (hn : 11 ≤ n) :
    3.8 * (n - 1) / (n + 1) * (1 + 2 / ((n + 1) * n)) ≤ 3.8 * n / (n + 1 + 1) := by
  have ha : 0 < n + 1 := by linarith only [hn]
  have hb := mul_pos ha (by linarith only [hn] : 0 < n)
  have he : 1 + 2 / ((n + 1) * n) = ((n + 1) * n + 2) / ((n + 1) * n) := by
    rw [add_div, div_self hb.ne']
  rw [he, div_mul_div_comm, div_le_div_iff₀ (mul_pos ha hb) (add_pos ha one_pos)]
  linarith only

/-- Induct from eleven. Composite indices contribute one, and for
prime indices the rational step absorbs the full local factor. -/
private theorem local_factor_product {n : ℕ} (hn : 11 ≤ n) :
    (∏ p ∈ Finset.range (n + 1), localFactor p) ≤ 3.8 * ((n : ℝ) - 1) / (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat] using local_factor_initial
  | succ n hn ih =>
    have hl : (11 : ℝ) ≤ n := by exact_mod_cast hn
    have ha : 0 < (n : ℝ) + 1 := by linarith only [hl]
    have hp := div_nonneg zero_le_two (mul_nonneg ha.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    have hf : localFactor (n + 1) ∈ Set.Icc 0 (1 + 2 / (((n : ℝ) + 1) * n)) := by
      rw [localFactor, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      split
      · exact ⟨add_nonneg zero_le_one hp, le_rfl⟩
      · exact ⟨zero_le_one, le_add_of_nonneg_right hp⟩
    rw [Finset.prod_range_succ, Nat.cast_succ, add_sub_cancel_right]
    exact
      (mul_le_mul ih hf.2 hf.1
            (div_nonneg (mul_nonneg (by norm_num only) (by linarith only [hl])) ha.le)).trans
        (rational_factor_step hl)

/-- For every cutoff at least eleven the absolute Selberg weight
mass times its denominator is at most 3.8 times the cutoff. -/
theorem window_mass_le {z : ℕ} (hz : 11 ≤ z) : windowMass z * windowSelberg z ≤ 3.8 * z := by
  have h := local_factor_product hz
  have hp : 0 < (z : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg z) one_pos
  have hb :=
    h.trans
      (show 3.8 * ((z : ℝ) - 1) / (z + 1) ≤ 3.8
        by
        rw [div_le_iff₀ hp]
        linarith only)
  apply (window_mass_product (le_trans (by decide : 1 ≤ 11) hz)).trans
  rw [windowPrimorial, (NumberTheory.PrimeProducts.primeProductLECoprime_data z 1).2,
    NumberTheory.PrimeProducts.primeSetLECoprime, NumberTheory.PrimeProducts.primeSetLE,
    Finset.filter_true_of_mem (fun p _ ↦ Nat.coprime_one_right p), Finset.prod_filter,
    mul_comm (3.8 : ℝ)]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg z)

/-- At the medium cutoff the elementary weight mass costs at most
15.2 exp(L/4)/L. The half-unit gain is reserved for the main term. -/
theorem medium_mass_le {L : ℝ} (hl : 43 ≤ L) :
    windowMass ⌊Real.exp (L / 4)⌋₊ ≤ 15.2 * Real.exp (L / 4) / L := by
  have hz : 11 ≤ ⌊Real.exp (L / 4)⌋₊ :=
    Nat.le_floor
      (by
        rw [Nat.cast_ofNat]
        linarith only [hl, Real.add_one_le_exp (L / 4)])
  have hm : 0 ≤ windowMass ⌊Real.exp (L / 4)⌋₊ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 < L := by linarith only [hl]
  have hg := medium_selberg_lower hl
  rw [add_mul, div_mul_cancel₀ _ hp.ne'] at hg
  rw [le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hg hm, hm, window_mass_le hz,
    Nat.floor_le (Real.exp_pos (L / 4)).le]

/-- Count all survivors in a real half-open interval at the medium
cutoff. The main coefficient includes the harmonic improvement, and
the squared mass contributes at most 231.04 exp(L/2)/L². -/
theorem medium_sifted_le {L a b : ℝ} (hl : 43 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    let z := ⌊Real.exp (L / 4)⌋₊
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if (windowPrimorial z).Coprime n then (1 : ℝ) else 0) ≤
      (b - a) / ((1 / 4 + 0.5 / L) * L) + 231.04 * Real.exp (L / 2) / L ^ 2 := by
  intro z
  have hp : 0 < L := by linarith only [hl]
  have hz : 1 ≤ z :=
    Nat.le_floor
      (by
        rw [Nat.cast_one]
        linarith only [hl, Real.add_one_le_exp (L / 4)])
  apply (window_sifted_count ha hab hz).trans
  refine
    add_le_add
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hab)
        (mul_pos (add_pos (by norm_num only) (div_pos (by norm_num only) hp)) hp)
        (medium_selberg_lower hl))
      ?_
  have hm : 0 ≤ windowMass z := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  apply (pow_le_pow_left₀ hm (medium_mass_le hl) 2).trans
  rw [div_pow, mul_pow, sq (Real.exp _), ← Real.exp_add, show L / 4 + L / 4 = L / 2 by ring]
  norm_num only
  exact le_rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
