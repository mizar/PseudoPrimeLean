/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowTests
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMeshMass

/-! # Transferring signed direct and tail estimates to the low comparisons -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For any multiplier the unknown-base trace is a minorant even on
covered powers. Split at the exact anchor and keep the whole signed tail. -/
theorem trace_mass_tail (r X : ℝ) (f : ℝ → ℝ) {v : ℝ → ℝ} {b : ℝ} (hb : 12.1 ≤ b)
    (hv : ∀ t ∈ Set.Ioc 12.1 b, v t ≤ min (r * f t) (-f t)) :
    directMass r X f + logCellMass v 12.1 b ≤ traceMass r X f (⌊Real.exp b⌋₊ + 1) := by
  have he := Nat.succ_le_succ (Nat.floor_mono (Real.exp_le_exp.mpr hb))
  have hi :
    Finset.Ico (⌊Real.exp 12.1⌋₊ + 1) (⌊Real.exp b⌋₊ + 1) =
      Finset.Ioc ⌊Real.exp 12.1⌋₊ ⌊Real.exp b⌋₊ := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc, Nat.succ_le_iff, Nat.lt_succ_iff]
  have ha : ⌊Real.exp 12.1⌋₊ + 1 = 179872 := by rw [anchor_floor]
  rw [← trace_prefix, ← ha, traceMass, traceMass, ← Finset.sum_range_add_sum_Ico _ he, hi]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hl)
  have hl' := (Real.lt_log_iff_exp_lt hp).mpr (Nat.lt_of_floor_lt hl)
  have hu' := (Real.log_le_iff_le_exp hp).mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp hu)
  have hw : 0 ≤ 2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) :=
    mul_nonneg zero_le_two (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  rw [traceWeight, direct_trace_scale r X _ hw]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (hv _ ⟨hl', hu'⟩).trans ?_
  unfold directTrace
  split
  · exact min_le_left _ _
  · exact le_rfl

namespace ShortRow

variable {a : ShortRow}

/-- At support height 16, use the normalized autocorrelation of the
signed test on both half-lines. Truncate immediately after exp 16. -/
theorem Valid.low_test (ha : a.Valid) (hl : a.s * a.n = 1600) :
    ShortTest (gridCorrelation (a.s * a.n) (1 / 100) a.fine) (⌊Real.exp 16⌋₊ + 1) := by
  have hh : (0 : ℝ) < 1 / 100 := by norm_num only
  obtain ⟨K, hk, hf⟩ := grid_correlation_fourier_decay hh ha.mass_pos
  refine
    ⟨grid_correlation_even _ _ _, grid_correlation_continuous _ _ _, grid_correlation_compact hh _,
      grid_correlation_origin _ ha.mass_pos, ?_, (a.s * a.n : ℕ) * (1 / 100 : ℝ), K, fun _ hx ↦
      grid_correlation_zero hh _ hx.le, hk, hf, grid_fourier_nonneg hh ha.mass_pos⟩
  intro m hm
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hm)
  have ht := (Real.lt_log_iff_exp_lt hp).mpr (Nat.lt_of_floor_lt hm)
  apply grid_correlation_zero hh
  rw [hl]
  exact
    le_trans (by norm_num only : ((1600 : ℕ) : ℝ) * (1 / 100) ≤ 16) (ht.le.trans (le_abs_self _))

/-- Combine the actual integer score with any certified tail estimate.
All positive logarithm values agree with the decoded row, even where
the sign of the interpolant changes. -/
theorem Valid.low_mass (ha : a.Valid) (hl : a.s * a.n = 1600) {r m : ℕ} (hr : 1 ≤ r) {v : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Ioc 12.1 16, v t ≤ min (r * a.test t) (-a.test t)) {D : ℝ}
    (hd : D ≤ logCellMass v 12.1 16) :
    (directScore a r m : ℝ) / (32 * a.W * 10 ^ 20) + D ≤
      traceMass r m (gridCorrelation (a.s * a.n) (1 / 100) a.fine) (⌊Real.exp 16⌋₊ + 1) := by
  have hs :=
    ha.score_le_mass
      (by
        rw [hl]; decide)
      hr m
  refine
    ((add_le_add hs hd).trans
          (trace_mass_tail r m a.test (by norm_num only : (12.1 : ℝ) ≤ 16) hv)).trans_eq
      ?_
  unfold traceMass
  apply Finset.sum_congr rfl
  intro i _
  rw [traceWeight, traceWeight, ha.test_eq (Real.log_natCast_nonneg i)]

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
