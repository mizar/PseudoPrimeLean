/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteEM8
public import Mathlib.NumberTheory.ZetaValues
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteEM8

/-! # Periodic Bernoulli tails at arbitrary order on the critical line -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Periodic Bernoulli tail after k integrations. Its coefficient is
kept outside the integral so the recursion has only one division per step. -/
noncomputable def emPeriodic (s : ℂ) (N k : ℕ) : ℂ :=
  ∫ x in Set.Ioi (N : ℝ), (x : ℂ) ^ (-s - k) * (bernoulliFun k (Int.fract x) : ℂ)

/-- One integration by parts on an integer cell. The common boundary
value is the next Bernoulli number divided by the new order. -/
private theorem em_cell_next {s : ℂ} (hs : s.re = 1 / 2) {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-s - k) * (bernoulliFun k (Int.fract x) : ℂ)) =
      emCellBoundary (-s - k) ((bernoulli (k + 1) : ℝ) / ↑(k + 1 : ℕ)) n +
        (s + k) / ↑(k + 1 : ℕ) *
          ∫ x in (n : ℝ)..((n : ℝ) + 1),
            (x : ℂ) ^ (-s - ↑(k + 1 : ℕ)) * (bernoulliFun (k + 1) (Int.fract x) : ℂ) := by
  have hd (x : ℝ) := hasDerivAt_bernoulliFun (k + 1) x
  simp only [Nat.add_sub_cancel] at hd
  have hu : k + 1 ≠ 1 := (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk)).ne'
  rw [integral_periodic_primitive _ _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hd
      (continuous_bernoulliFun k) _ (critical_negative_shift_ne_zero hs k) n hn]
  rw [bernoulliFun_endpoints_eq_of_ne_one hu, bernoulliFun_eval_zero, emCellBoundary,
    Complex.ofReal_natCast,
    show (-s - k) / (↑(k + 1 : ℕ) : ℂ) = -((s + k) / ↑(k + 1 : ℕ)) by
      rw [← neg_div]; congr 1; ring,
    neg_mul, sub_neg_eq_add,
    show -s - (↑(k + 1 : ℕ) : ℂ) = -s - k - 1 by rw [Nat.cast_add, Nat.cast_one, sub_sub]]

/-- The boundary terms cancel on adjacent cells, leaving a formula on
the finite interval from N to M, including the case of an empty interval. -/
private theorem em_finite_next {s : ℂ} (hs : s.re = 1 / 2) {k : ℕ} (hk : 2 ≤ k) {N M : ℕ}
    (hn : 1 ≤ N) (hm : N ≤ M) :
    (∫ x in (N : ℝ)..(M : ℝ), (x : ℂ) ^ (-s - k) * (bernoulliFun k (Int.fract x) : ℂ)) =
      ((M : ℂ) ^ (-s - k) * (((bernoulli (k + 1) : ℝ) / ↑(k + 1 : ℕ) : ℝ) : ℂ) -
          (N : ℂ) ^ (-s - k) * (((bernoulli (k + 1) : ℝ) / ↑(k + 1 : ℕ) : ℝ) : ℂ)) +
        (s + k) / ↑(k + 1 : ℕ) *
          ∫ x in (N : ℝ)..(M : ℝ),
            (x : ℂ) ^ (-s - ↑(k + 1 : ℕ)) * (bernoulliFun (k + 1) (Int.fract x) : ℂ) := by
  rw [← sum_periodic_cells _ (continuous_bernoulliFun k) _ N M hn hm, ←
    sum_periodic_cells _ (continuous_bernoulliFun (k + 1)) _ N M hn hm, ←
    sum_em_boundaries _ _ _ _ hm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n h ↦ em_cell_next hs hk (hn.trans (Finset.mem_Ico.mp h).1)

/-- At every order at least two, the compact interval bound for the
Bernoulli polynomial and the negative real exponent give absolute convergence. -/
theorem em_periodic_integrable {s : ℂ} (hs : s.re = 1 / 2) {k : ℕ} (hk : 2 ≤ k) {N : ℕ}
    (hn : 1 ≤ N) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - k) * (bernoulliFun k (Int.fract x) : ℂ))
      (Set.Ioi (N : ℝ)) := by
  obtain ⟨C, hc⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_bernoulliFun k).continuousOn
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have he : (-s - k : ℂ).re < -1 := by
    rw [Complex.sub_re, Complex.neg_re, Complex.natCast_re, hs]
    linarith only [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have hd := (integrableOn_Ioi_rpow_of_lt he hN).mul_const C
  refine MeasureTheory.Integrable.mono' hd ?_ ?_
  · have hu : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - k)) (Set.Ioi (N : ℝ)) := by
      intro x hx
      exact
        (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (hN.trans hx).ne')).continuousWithinAt
    exact
      (hu.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.continuous_ofReal.measurable.comp
            ((continuous_bernoulliFun k).measurable.comp measurable_fract)).aestronglyMeasurable
  · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 := hN.trans hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real]
    exact
      mul_le_mul_of_nonneg_left (hc _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩)
        (Real.rpow_nonneg hx0.le _)

/-- Pass the finite identity to the limit at infinity. The boundary at N
is the only correction, so this identity can be iterated without expanding
any polynomial or computing an upper endpoint. -/
theorem em_periodic_next {s : ℂ} (hs : s.re = 1 / 2) {k : ℕ} (hk : 2 ≤ k) {N : ℕ} (hn : 1 ≤ N) :
    emPeriodic s N k =
      -((N : ℂ) ^ (-s - k) * ((bernoulli (k + 1) : ℂ) / ↑(k + 1 : ℕ))) +
        (s + k) / ↑(k + 1 : ℕ) * emPeriodic s N (k + 1) := by
  have ht (j : ℕ) (hj : 2 ≤ j) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ) (em_periodic_integrable hs hj hn)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := tendsto_em_boundary hs k (((bernoulli (k + 1) : ℝ) / ↑(k + 1 : ℕ) : ℝ) : ℂ) N
  have hl := hb.add ((ht (k + 1) (Nat.le_succ_of_le hk)).const_mul ((s + k) / ↑(k + 1 : ℕ)))
  have he := (Filter.eventually_ge_atTop N).mono fun M hm ↦ (em_finite_next hs hk hn hm).symm
  have hu := tendsto_nhds_unique (ht k hk) (hl.congr' he)
  simpa only [emPeriodic, Complex.ofReal_div, Complex.ofReal_ratCast, Complex.ofReal_natCast] using
    hu

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
