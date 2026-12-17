/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSine

/-! # Certified error for the real staircase sum -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem band_pair_error {x y z ε : ℝ} (hz : |z| ≤ 10 ^ 9) {φ : ℝ → ℝ}
    (hx : |Real.sin x - φ x| ≤ ε) (hy : |Real.sin y - φ y| ≤ ε) :
    |2 * z * (Real.sin x - Real.sin y) - 2 * z * (φ x - φ y)| ≤ 4 * 10 ^ 9 * ε := by
  rw [← mul_sub, sub_sub_sub_comm, abs_mul, abs_mul, abs_of_pos zero_lt_two]
  have h := (abs_sub _ _).trans (add_le_add hx hy)
  exact
    (mul_le_mul (mul_le_mul_of_nonneg_left hz zero_le_two) h (abs_nonneg _)
          (by norm_num only)).trans_eq
      (by ring)

/-- The 800 mirrored cells have heights of absolute value at most
one billion. The two endpoint errors per cell suffice for both rows. -/
theorem band_total_error {z : ℕ → ℝ} (hz : ∀ i < 800, |z (800 + i)| ≤ 10 ^ 9) {n : ℕ} (hn : Even n)
    (hn' : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |bandCosine z t * t - bandDifferences z (bandSine n) t| ≤
      3200 * 10 ^ 9 * (8 ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) := by
  rw [band_sine_eq, bandDifferences, bandDifferences, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let ε := (8 : ℝ) ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)
  have hsum : (∑ _i ∈ Finset.range 800, 4 * 10 ^ 9 * ε) = 3200 * 10 ^ 9 * ε := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  apply le_trans _ hsum.le
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hh : (i : ℝ) + 1 ≤ 800 := by exact_mod_cast Nat.succ_le_of_lt hi'
  have h1 := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) i)
  apply band_pair_error (hz i hi')
  · exact band_sine_error hn hn' (by positivity) (by linarith only [h1, ht', hh])
  exact band_sine_error hn hn' (by positivity) (by linarith only [h1, hh])

/-- A sign change of the centered polynomial with an error allowance
gives a positive frequency root of the original transform. The interval
can therefore be certified by rational endpoint arithmetic. -/
theorem band_cosine_root {z : ℕ → ℝ} (hz : ∀ i < 800, |z (800 + i)| ≤ 10 ^ 9) {n : ℕ} (hn : Even n)
    (hn' : n ≠ 0) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ 1) {ε : ℝ}
    (he : 3200 * 10 ^ 9 * (8 ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) ≤ ε)
    (ha : ε ≤ bandDifferences z (bandSine n) l) (hb : bandDifferences z (bandSine n) r ≤ -ε) :
    ∃ t ∈ Set.Icc l r, bandCosine z t = 0 := by
  have hc : Continuous (bandDifferences z Real.sin) := by
    unfold bandDifferences
    exact
      continuous_finsetSum _ fun i _ ↦
        continuous_const.mul
          ((Real.continuous_sin.comp (continuous_const.mul (continuous_id.div_const _))).sub
            (Real.continuous_sin.comp (continuous_const.mul (continuous_id.div_const _))))
  have h1 := (abs_le.mp ((band_total_error hz hn hn' hl.le (hlr.trans hr)).trans he)).1
  have h2 := (abs_le.mp ((band_total_error hz hn hn' (hl.le.trans hlr) hr).trans he)).2
  rw [band_sine_eq] at h1 h2
  obtain ⟨t, ht, ht'⟩ :=
    intermediate_value_Icc' hlr hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith only [h2, hb], by linarith only [h1, ha]⟩)
  rw [← band_sine_eq] at ht'
  exact ⟨t, ht, (mul_eq_zero.mp ht').resolve_right (hl.trans_le ht.1).ne'⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
