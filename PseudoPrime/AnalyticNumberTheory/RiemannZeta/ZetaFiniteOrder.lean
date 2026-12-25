/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaPeriodicStep
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaPeriodicStep
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteEM8

/-! # Critical-line Euler–Maclaurin formula at variable order -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The rising product divided by the order factorial. This multiplier
is used for the tail and for the next endpoint correction. -/
noncomputable def emWeight (s : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (s + j)) / (k.factorial : ℂ)

/-- The power sum up to, but excluding, N and its first two boundary terms.
Subsequent corrections are stored separately. -/
noncomputable def emLeading (s : ℂ) (N : ℕ) : ℂ :=
  (∑ j ∈ Finset.Icc 1 (N - 1), (j : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) / 2

/-- The boundary term created by advancing from order k to order k+1.
Only odd k contribute when k is positive. -/
noncomputable def emCorrection (s : ℂ) (N k : ℕ) : ℂ :=
  emWeight s k * ((N : ℂ) ^ (-s - k) * ((bernoulli (k + 1) : ℂ) / ↑(k + 1 : ℕ)))

/-- The finite expression at order k includes all positive correction
indices below k. Taking k even leaves k/2 nonzero Bernoulli terms. -/
noncomputable def emFinite (s : ℂ) (N k : ℕ) : ℂ :=
  emLeading s N + ∑ j ∈ Finset.Ico 1 k, emCorrection s N j

/-- The coefficient recurrence absorbs the multiplier of the new tail. -/
theorem em_weight_succ (s : ℂ) (k : ℕ) :
    emWeight s (k + 1) = emWeight s k * ((s + k) / ↑(k + 1 : ℕ)) := by
  rw [emWeight, emWeight, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    div_mul_div_comm, mul_comm (↑(k + 1 : ℕ) : ℂ)]

/-- Appending the last correction accounts for the full change of the
weighted integrals. The difference is independent of the order. -/
theorem em_finite_step {s : ℂ} (hs : s.re = 1 / 2) {N k : ℕ} (hn : 1 ≤ N) (hk : 2 ≤ k) :
    emFinite s N (k + 1) - emWeight s (k + 1) * emPeriodic s N (k + 1) =
      emFinite s N k - emWeight s k * emPeriodic s N k := by
  rw [emFinite, Finset.sum_Ico_succ_top (Nat.le_trans (by decide : 1 ≤ 2) hk), emFinite,
    em_weight_succ, em_periodic_next hs hk hn, emCorrection]
  ring

/-- Separate the last integer power and choose the sign of the pole term.
This form matches the leading part used by every positive cutoff. -/
private theorem em_leading_eq (s : ℂ) {N : ℕ} (hn : 1 ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, (j : ℂ) ^ (-s)) - (N : ℂ) ^ (1 - s) / (1 - s) - (N : ℂ) ^ (-s) / 2 =
      emLeading s N := by
  have ha := Nat.sub_add_cancel hn
  have hu :=
    Finset.sum_Icc_succ_top (a := 1) (b := N - 1) (ha.symm ▸ hn : 1 ≤ N - 1 + 1)
      (fun j : ℕ ↦ (j : ℂ) ^ (-s))
  rw [ha] at hu
  rw [hu, emLeading]
  have ht : (N : ℂ) ^ (1 - s) / (1 - s) = -((N : ℂ) ^ (1 - s) / (s - 1)) := by
    rw [← div_neg, neg_sub]
  rw [ht]
  ring

/-- At order two the first correction is the familiar first derivative
term. The explicit identity avoids expanding any higher Bernoulli number. -/
private theorem em_order_two (s : ℂ) (N : ℕ) :
    emFinite s N 2 = emLeading s N + s * (N : ℂ) ^ (-s - 1) / 12 := by
  rw [emFinite, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
    emCorrection, emWeight, Nat.one_add, bernoulli_two]
  simp only [Finset.prod_range_one, Nat.cast_zero, add_zero, Nat.cast_one, Nat.factorial_one,
    div_one, Rat.cast_inv, Rat.cast_ofNat]
  ring

/-- The sawtooth tail is the difference of the periodic second Bernoulli
tail and the constant part. The latter gives the first correction. -/
private theorem zeta_em_two {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 128 ≤ N) :
    riemannZeta s = emFinite s N 2 - emWeight s 2 * emPeriodic s N 2 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num only at hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    norm_num only at hs
  have hN : 1 ≤ N := le_trans (by decide : 1 ≤ 128) hn
  have ht : bernoulliFun 2 = bernoulliTwo := by
    funext x
    rw [bernoulliFun_two, bernoulliTwo, one_div]
  have hj := cpow_tail_cancellation_at s hs N hn
  rw [zeta_eq_finite_sawtooth (by linarith only [hs]) hs0 hs1 N hN, em_leading_eq s hN,
    sawtooth_tail_eq_bernoulli_at s hs N hn, em_order_two, emWeight, emPeriodic, ht]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, add_zero, one_mul, show Nat.factorial 2 = 2 by decide]
  linear_combination (s / 12) * hj

/-- At any order k at least two, the critical-line zeta value equals
the finite approximation minus its weighted periodic tail. -/
theorem zeta_em_finite {s : ℂ} (hs : s.re = 1 / 2) {N k : ℕ} (hn : 128 ≤ N) (hk : 2 ≤ k) :
    riemannZeta s = emFinite s N k - emWeight s k * emPeriodic s N k := by
  induction k, hk using Nat.le_induction with
  | base => exact zeta_em_two hs hn
  | succ k hk ih => exact ih.trans (em_finite_step hs (le_trans (by decide : 1 ≤ 128) hn) hk).symm

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
