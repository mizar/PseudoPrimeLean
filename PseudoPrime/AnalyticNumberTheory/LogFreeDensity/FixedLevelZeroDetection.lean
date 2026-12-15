/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.General.ReciprocalMellinInversion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Order.SuccPred.IntervalSucc
import PseudoPrime.AnalyticNumberTheory.DirichletL.Growth
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.Counting
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FixedLevelHybrid
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.LocalZeroCounting

/-! # Counting detected zeros at a fixed level -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- Local sampling bounds detected multiplicity when the strip and radius fit the Jensen disk. -/
theorem fixed_level_detected_disk_le {q X : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 X) (T r σ threshold : ℝ) (hT : 1 ≤ T) (hr : 0 < r)
    (hg : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hhi : σ ≤ 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (a : ℕ → ℂ)
    (hdet :
      ∀ χ, ∀ ρ ∈ Z χ, threshold ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let w (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
    r * ((∑ χ, ∑ ρ ∈ Z χ, w χ ρ) * threshold) ≤
      B * (C * ∑ n ∈ S, ‖a n‖ ^ 2) +
        2 * r ^ 2 * (B * (C * ∑ n ∈ S, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2)) := by
  intro B C w
  have hB : 0 ≤ B := by
    apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
    linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]
  have hm (χ : DirichletCharacter ℂ q) (y : ℝ) : (∑ ρ ∈ Z χ with |ρ.im - y| ≤ r, w χ ρ) ≤ B := by
    by_cases hχ : χ = 1
    · subst χ
      simpa only [hprincipal, Finset.filter_empty, Finset.sum_empty] using hB
    · exact window_order_le_of_jensen_disk hq hχ (Z χ) hhi hr.le hg (hZ χ) y
  apply
    le_trans _
      (fixed_level_weighted_samples S hS T r B hT hr hB Z (fun _ ρ ↦ ρ.im) w
        (fun _ _ _ ↦ Nat.cast_nonneg _) (fun χ ρ hρ ↦ (hZ χ ρ hρ).2.2.1) hm a)
  apply mul_le_mul_of_nonneg_left _ hr.le
  simp only [Finset.sum_mul]
  exact
    Finset.sum_le_sum fun χ _ ↦
      Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hdet χ ρ hρ) (Nat.cast_nonneg _)

/-- A common polynomial detecting zeros of nonprincipal characters at one level
bounds their total analytic multiplicity. Jensen controls the mass in each
height window, and the hybrid estimate controls the sampled polynomial energy. -/
theorem fixed_level_detected_order_le {q X : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 X) (T r σ threshold : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (a : ℕ → ℂ)
    (hdet :
      ∀ χ, ∀ ρ ∈ Z χ, threshold ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let w (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
    r * ((∑ χ, ∑ ρ ∈ Z χ, w χ ρ) * threshold) ≤
      B * (C * ∑ n ∈ S, ‖a n‖ ^ 2) +
        2 * r ^ 2 * (B * (C * ∑ n ∈ S, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2)) := by
  apply fixed_level_detected_disk_le hq S hS T r σ threshold hT hr _ hhi Z hprincipal hZ a hdet
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hr.le hr' 2
  linarith only [h₁, h₂]

/-- Bounds for the partial sums over a single period extend to every prefix
of a nonprincipal character, since complete periods have sum zero. -/
theorem character_prefix_period_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {B : ℝ} (hb : ∀ n < q, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ B) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n q with hn | hn
    · exact hb n hn
    · have hp := Nat.pos_of_ne_zero (NeZero.ne q)
      have he := DirichletL.character_sum_periodic hχ (n - q)
      rw [Nat.sub_add_cancel hn] at he
      rw [he]
      exact ih _ (Nat.sub_lt (hp.trans_le hn) hp)

/-- Abel truncation with a character-specific one-period prefix bound B retains
cancellation in both the endpoint and the integrated remainder. -/
theorem abel_error_of_prefix_bound {q M : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hM : 0 < M) {B : ℝ}
    (hB : ∀ n < q, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ B) :
    ‖(∑ k ∈ Finset.Icc 1 M, χ k * (k : ℂ) ^ (-s)) - DirichletCharacter.LFunction χ s‖ ≤
      B * (M : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) := by
  have hp := Nat.cast_pos (α := ℝ).mpr hM
  have h1 := Nat.one_le_cast (α := ℝ).mpr hM
  let f (t : ℝ) := (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k
  have hi :=
    intervalIntegral.integral_Ioi_sub_Ioi (DirichletL.integrableOn_charCpow_partialSum hχ hs) h1
  rw [intervalIntegral.integral_of_le h1] at hi
  have hz : s ≠ 0 := fun he ↦ hs.ne' (congrArg Complex.re he)
  rw [DirichletL.sum_charCpow_eq_sub_integral hq hz,
    DirichletL.L_eq_mul_abelIntegral_of_re_pos hq hχ hs, ← hi]
  have hc (a b c : ℂ) : a + (b - c) - b = a - c := by abel
  rw [mul_sub, hc]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  have he : ‖(M : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
    simpa only [Complex.ofReal_natCast, Complex.neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos hp (-s)
  rw [he]
  have ht : ‖∫ t in Set.Ioi (M : ℝ), f t‖ ≤ B * ((M : ℝ) ^ (-s.re) / s.re) := by
    have hh := integral_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith only [hs]) hp
    rw [show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq] at hh
    rw [← hh, ← MeasureTheory.integral_const_mul]
    apply (MeasureTheory.norm_integral_le_integral_norm _).trans
    apply
      MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrableOn_Ioi_rpow_of_lt (by linarith only [hs]) hp).const_mul _)
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp.trans ht), Complex.sub_re, Complex.neg_re,
      Complex.one_re, show -s.re - 1 = -(s.re + 1) by ring, mul_comm B]
    exact
      mul_le_mul_of_nonneg_left (character_prefix_period_bound hχ hB _)
        (Real.rpow_nonneg (hp.trans ht).le _)
  have hb :=
    mul_le_mul_of_nonneg_right (character_prefix_period_bound hχ hB M)
      (Real.rpow_nonneg hp.le (-s.re))
  have hd := mul_le_mul_of_nonneg_left ht (norm_nonneg s)
  dsimp only [f] at hd
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hb, hd]

/-- Abel summation gives a uniform truncation error for a nonprincipal character
in the positive half-plane. Both the endpoint sum and the tail use the period
bound for the partial character sums. -/
theorem norm_partial_sub_LFunction_le {q M : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hM : 0 < M) :
    ‖(∑ k ∈ Finset.Icc 1 M, χ k * (k : ℂ) ^ (-s)) - DirichletCharacter.LFunction χ s‖ ≤
      q * (M : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) := by
  exact abel_error_of_prefix_bound hq hχ hs hM (fun n _ ↦ DirichletL.norm_sum_Icc_one_le hχ n)

/-- At a zero in the positive half-plane, a finite character sum with a
mollifier and divisor-dependent truncation lengths is controlled by the Abel
tails. Choosing length `X / d` gives the hyperbolic truncation of the product. -/
theorem mollified_partial_at_zero_le {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hz : DirichletCharacter.LFunction χ s = 0) (D : Finset ℕ)
    (a : ℕ → ℂ) (M : ℕ → ℕ) (hM : ∀ d ∈ D, 0 < M d) :
    ‖∑ d ∈ D, a d * ∑ k ∈ Finset.Icc 1 (M d), χ k * (k : ℂ) ^ (-s)‖ ≤
      (q * (1 + ‖s‖ / s.re)) * ∑ d ∈ D, ‖a d‖ * (M d : ℝ) ^ (-s.re) := by
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have h := norm_partial_sub_LFunction_le hq hχ hs (hM d hd)
  rw [hz, sub_zero] at h
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

/-- In a hyperbolic truncation with `1 ≤ d ≤ X`, the product of the divisor
and its quotient exceeds half the length. Negative powers therefore give a
uniform decay factor for every term of the Abel remainder. -/
private theorem quotient_decay_le {d X : ℕ} (hd : 0 < d) (hdX : d ≤ X) {σ : ℝ} (hσ : 0 ≤ σ) :
    (d : ℝ) ^ (-σ) * ((X / d : ℕ) : ℝ) ^ (-σ) ≤ ((X : ℝ) / 2) ^ (-σ) := by
  have hm := Nat.div_pos hdX hd
  have hprod := Nat.mul_le_mul_left d hm
  have hb : X ≤ 2 * (d * (X / d)) := by
    have he := Nat.mod_add_div X d
    have hr := Nat.mod_lt X hd
    rw [Nat.mul_one] at hprod
    change X % d < d at hr
    linarith only [he, hr, hprod]
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  apply
    Real.rpow_le_rpow_of_nonpos (half_pos (Nat.cast_pos.mpr (hd.trans_le hdX))) _
      (neg_nonpos.mpr hσ)
  have hh : (X : ℝ) ≤ 2 * (d * ((X / d : ℕ) : ℝ)) := by exact_mod_cast hb
  linarith only [hh]

/-- A positive modulus and denominator make the partial sum factor positive
for every nonnegative numerator. The added unit also covers a zero numerator. -/
private theorem fixed_partial_factor_nonneg {q : ℕ} (hq : 1 < q) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) : 0 < (q : ℝ) * (1 + x / y) := by
  exact
    mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hq))
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx hy.le))

/-- At a zero in the positive half-plane, the triangularly truncated product
of the character series with the Graham mollifier is bounded explicitly by its
upper cutoff times the uniform Abel decay. -/
theorem graham_partial_at_zero_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hz : DirichletCharacter.LFunction χ s = 0) (hU : 0 < U)
    (hUV : U ≤ V) (hVX : V ≤ X) :
    ‖∑ d ∈ Finset.Icc 1 V,
          ((Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-s)) *
            ∑ k ∈ Finset.Icc 1 (X / d), χ k * (k : ℂ) ^ (-s)‖ ≤
      (q * (1 + ‖s‖ / s.re)) * (V * ((X : ℝ) / 2) ^ (-s.re)) := by
  apply
    (mollified_partial_at_zero_le hq hχ hs hz _ _ _
        (fun d hd ↦
          Nat.div_pos ((Finset.mem_Icc.mp hd).2.trans hVX) (Finset.mem_Icc.mp hd).1)).trans
  apply mul_le_mul_of_nonneg_left _ ((fixed_partial_factor_nonneg hq (norm_nonneg s) hs).le)
  have hterm (d : ℕ) (hd : d ∈ Finset.Icc 1 V) :
    ‖(Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-s)‖ * ((X / d : ℕ) : ℝ) ^ (-s.re) ≤
      |Arithmetic.grahamWeight U V d| * ((X : ℝ) / 2) ^ (-s.re) := by
    have hd₀ := (Finset.mem_Icc.mp hd).1
    have hn : ‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-s.re) := by
      simpa only [Complex.ofReal_natCast, Complex.neg_re] using
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hd₀) (-s)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hn, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply
      (mul_le_of_le_one_left
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (χ.norm_le_one _)).trans
    exact quotient_decay_le hd₀ ((Finset.mem_Icc.mp hd).2.trans hVX) hs.le
  apply (Finset.sum_le_sum hterm).trans
  rw [← Finset.sum_mul]
  exact
    mul_le_mul_of_nonneg_right (Arithmetic.graham_abs_mass_le hU hUV)
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) zero_le_two) _)

/-- Subtracting the unit coefficient from the triangular Graham sum leaves
a detector of norm at least half the logarithmic width at every zero for which
the explicit Abel error fits within half that width. -/
theorem graham_tail_at_zero_ge {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hz : DirichletCharacter.LFunction χ s = 0) (hU : 0 < U)
    (hUV : U ≤ V) (hVX : V ≤ X)
    (hbudget :
      (q * (1 + ‖s‖ / s.re)) * (V * ((X : ℝ) / 2) ^ (-s.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    Real.log ((V : ℝ) / U) / 2 ≤
      ‖(∑ d ∈ Finset.Icc 1 V,
            ((Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-s)) *
              ∑ k ∈ Finset.Icc 1 (X / d), χ k * (k : ℂ) ^ (-s)) -
          Real.log ((V : ℝ) / U)‖ := by
  let A :=
    ∑ d ∈ Finset.Icc 1 V,
      ((Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-s)) *
        ∑ k ∈ Finset.Icc 1 (X / d), χ k * (k : ℂ) ^ (-s)
  let L := Real.log ((V : ℝ) / U)
  have ha : ‖A‖ ≤ L / 2 := (graham_partial_at_zero_le hq hχ hs hz hU hUV hVX).trans hbudget
  have hL := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hU)).mpr (Nat.cast_le.mpr hUV))
  have ht := norm_sub_le A (A - (L : ℂ))
  rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL] at ht
  change L / 2 ≤ ‖A - (L : ℂ)‖
  linarith only [ht, ha]

/-- Reindex the truncated product by `n = d*k`. Character multiplicativity
and the product law for positive integer powers give its Graham divisor
coefficient at each index of the resulting Dirichlet polynomial. -/
theorem graham_partial_eq_dirichlet {q U V : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hUV : U ≤ V) (X : ℕ) (s : ℂ) :
    (∑ d ∈ Finset.Icc 1 V,
        ((Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-s)) *
          ∑ k ∈ Finset.Icc 1 (X / d), χ k * (k : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Icc 1 X,
        ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-s)) := by
  let F (n : ℕ) := χ n * (n : ℂ) ^ (-s)
  have hm (d k : ℕ) : F (d * k) = F d * F k := by
    simp only [F, Nat.cast_mul, map_mul, Complex.natCast_mul_cpow]
    ring
  have hrow (d : ℕ) (hd : d ∈ Finset.Icc 1 V) :
    ((Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-s)) *
        (∑ k ∈ Finset.Icc 1 (X / d), F k) =
      ∑ n ∈ Finset.Icc 1 X, if d ∣ n then (Arithmetic.grahamWeight U V d : ℂ) * F n else 0 := by
    rw [← Finset.sum_filter, Arithmetic.sum_multiples_eq_quotient (Finset.mem_Icc.mp hd).1,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hm]
    simp only [F, mul_assoc]
  change (∑ d ∈ Finset.Icc 1 V, _ * ∑ k ∈ Finset.Icc 1 (X / d), F k) = _
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Arithmetic.graham_sum_eq_filtered hUV (Finset.mem_Icc.mp hn).1, Complex.ofReal_sum,
    Finset.sum_mul, Finset.sum_filter]

/-- Any weighted Graham sum through X splits into the unit contribution and
the range above U. Möbius cancellation removes every intermediate coefficient.
The weights may include the character, complex power, and smoothing kernel. -/
theorem graham_weighted_sum_split {U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hUX : U ≤ X) (w : ℕ → ℂ) :
    let f := fun n : ℕ ↦ ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * w n
    ∑ n ∈ Finset.Icc 1 X, f n = (Real.log ((V : ℝ) / U) : ℂ) * w 1 + ∑ n ∈ Finset.Ioc U X, f n := by
  intro f
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 U ∪ Finset.Ioc U X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    exact
      ⟨fun hn ↦ (le_or_gt n U).elim (fun h ↦ Or.inl ⟨hn.1, h⟩) (fun h ↦ Or.inr ⟨h, hn.2⟩), fun hn ↦
        hn.elim (fun h ↦ ⟨h.1, h.2.trans hUX⟩) (fun h ↦ ⟨hU.trans h.1, h.2⟩)⟩
  have hd : Disjoint (Finset.Icc 1 U) (Finset.Ioc U X) :=
    Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_Ioc.mp hb).1.not_ge (Finset.mem_Icc.mp ha).2
  rw [hsplit, Finset.sum_union hd]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp only [f, Nat.divisors_one, Finset.sum_singleton,
      Arithmetic.grahamWeight_of_le zero_lt_one hU hUV, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, one_mul]
  · intro n hn hne
    dsimp only [f]
    rw [Arithmetic.sum_grahamWeight_eq_zero (lt_of_le_of_ne (Finset.mem_Icc.mp hn).1 hne.symm)
        (Finset.mem_Icc.mp hn).2 hUV,
      Complex.ofReal_zero, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩))

/-- The linear smoothing weight yields a detector dichotomy at every complex
argument. Either the full smoothed sum or its tail above U attains half the
weighted unit mass. No Abel truncation budget is assumed. -/
theorem graham_linear_detector_or {q U V X : ℕ} (χ : DirichletCharacter ℂ q) (hU : 0 < U)
    (hUV : U ≤ V) (hUX : U ≤ X) (s : ℂ) :
    let w := fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s) * ((1 - (n : ℝ) / X : ℝ) : ℂ)
    let f := fun n : ℕ ↦ ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * w n
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    D ≤ ‖∑ n ∈ Finset.Icc 1 X, f n‖ ∨ D ≤ ‖∑ n ∈ Finset.Ioc U X, f n‖ := by
  intro w f D
  have h := graham_weighted_sum_split hU hUV hUX w
  change (∑ n ∈ Finset.Icc 1 X, f n) = _ + ∑ n ∈ Finset.Ioc U X, f n at h
  have he := eq_sub_of_add_eq (a := (Real.log ((V : ℝ) / U) : ℂ) * w 1) h.symm
  have hn := norm_sub_le (∑ n ∈ Finset.Icc 1 X, f n) (∑ n ∈ Finset.Ioc U X, f n)
  rw [← he] at hn
  simp only [w, Nat.cast_one, map_one, Complex.one_cpow, one_mul, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs] at hn
  have hh := (le_abs_self _).trans hn
  dsimp only [D]
  by_cases hfull : Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2 ≤ ‖∑ n ∈ Finset.Icc 1 X, f n‖
  · exact Or.inl hfull
  · exact Or.inr (by linarith only [hh, lt_of_not_ge hfull])

/-- At a zero satisfying the Abel error budget, the Dirichlet polynomial with
Graham divisor coefficients on `U < n ≤ X` has norm at least half the log width.
All terms between one and the lower cutoff vanish by Möbius inversion. -/
theorem graham_dirichlet_at_zero_ge {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) (hU : 0 < U) (hUV : U ≤ V) (hVX : V ≤ X)
    (hbudget :
      (q * (1 + ‖s‖ / s.re)) * (V * ((X : ℝ) / 2) ^ (-s.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    Real.log ((V : ℝ) / U) / 2 ≤
      ‖∑ n ∈ Finset.Ioc U X,
          ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) *
            (χ n * (n : ℂ) ^ (-s))‖ := by
  have h := graham_tail_at_zero_ge hq hχ hs hz hU hUV hVX hbudget
  rw [graham_partial_eq_dirichlet χ hUV] at h
  have he := graham_weighted_sum_split hU hUV (hUV.trans hVX) (fun n ↦ χ n * (n : ℂ) ^ (-s))
  simp only [Nat.cast_one, map_one, Complex.one_cpow, mul_one] at he
  rwa [he, add_sub_cancel_left] at h

/-- Abel summation removes a nonnegative decreasing weight of initial value
at most one. One unweighted prefix reaches the norm of the full weighted sum. -/
theorem exists_prefix_ge_weighted (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) (hw : Antitone w)
    (hp : ∀ n, 0 ≤ w n) (h₀ : w 0 ≤ 1) :
    ∃ j ≤ N + 1, ‖∑ n ∈ Finset.range (N + 1), w n • a n‖ ≤ ‖∑ n ∈ Finset.range j, a n‖ := by
  let P (j : ℕ) := ∑ n ∈ Finset.range j, a n
  obtain ⟨j, hj, hmax⟩ :=
    (Finset.range (N + 2)).exists_max_image (fun j ↦ ‖P j‖)
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  refine ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), ?_⟩
  rw [Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp N)]
  have hn := hmax (N + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have ht : ‖∑ i ∈ Finset.range N, (w (i + 1) - w i) • P (i + 1)‖ ≤ (w 0 - w N) * ‖P j‖ := by
    apply (norm_sum_le _ _).trans
    rw [← Finset.sum_range_sub' w N, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ i))), neg_sub]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hw (Nat.le_succ i)))
    exact
      hmax _
        (Finset.mem_range.mpr
          (Nat.succ_lt_succ ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self N))))
  change w N * ‖P (N + 1)‖ + _ ≤ ‖P j‖
  linarith only [mul_le_mul_of_nonneg_left hn (hp N), ht,
    mul_le_of_le_one_left (norm_nonneg (P j)) h₀]

/-- Lowering the real part of a finite Dirichlet polynomial preserves its
attained norm on some prefix of the same support, without changing height.
Abel summation absorbs the excess real part in a decreasing real weight. -/
theorem exists_dirichlet_prefix_ge (a : ℕ → ℂ) (U X : ℕ) (s : ℂ) {σ : ℝ} (hs : σ ≤ s.re) :
    ∃ j ≤ X + 1,
      ‖∑ n ∈ Finset.Ioc U X, a n * (n : ℂ) ^ (-s)‖ ≤
        ‖∑ n ∈ (Finset.range j).filter (fun n ↦ U < n), a n * (n : ℂ) ^ (-(⟨σ, s.im⟩ : ℂ))‖ := by
  let w (n : ℕ) := (max 1 (n : ℝ)) ^ (σ - s.re)
  let b (n : ℕ) := if U < n then a n * (n : ℂ) ^ (-(⟨σ, s.im⟩ : ℂ)) else 0
  have hw : Antitone w := fun i j hij ↦
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (le_max_left _ _))
      (max_le_max_left 1 (Nat.cast_le.mpr hij)) (sub_nonpos.mpr hs)
  have h₀ : w 0 ≤ 1 := by
    simp only [w, Nat.cast_zero, max_eq_left zero_le_one, Real.one_rpow, le_refl]
  obtain ⟨j, hj, hb⟩ :=
    exists_prefix_ge_weighted b w X hw
      (fun n ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _) h₀
  refine ⟨j, hj, ?_⟩
  have hterm (n : ℕ) : w n • b n = if U < n then a n * (n : ℂ) ^ (-s) else 0 := by
    by_cases hn : U < n
    · have hp := Nat.zero_lt_of_lt hn
      dsimp only [b, w]
      rw [ite_eq_left hn, ite_eq_left hn, Complex.real_smul, max_eq_right (Nat.one_le_cast.mpr hp),
        Complex.ofReal_cpow (Nat.cast_nonneg _) _, Complex.ofReal_natCast]
      have he : ((σ - s.re : ℝ) : ℂ) + (-(⟨σ, s.im⟩ : ℂ)) = -s := by
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.neg_re, Complex.neg_im, zero_add]
        ring
      rw [← he, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne')]
      ring
    · simp only [b, hn, ite_false, smul_zero]
  have heq : (Finset.range (X + 1)).filter (fun n ↦ U < n) = Finset.Ioc U X := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Ioc, and_comm]
  simpa only [hterm, ← Finset.sum_filter, heq, b] using hb

/-- At every detected zero above a fixed real part, a prefix on that vertical
line reaches half the logarithmic cutoff width. Its coefficients are the same
Graham divisor weights for every zero and the ordinate is unchanged. -/
theorem graham_fixed_prefix_at_zero {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) {σ : ℝ} (hσ : σ ≤ s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) (hU : 0 < U) (hUV : U ≤ V) (hVX : V ≤ X)
    (hbudget :
      (q * (1 + ‖s‖ / s.re)) * (V * ((X : ℝ) / 2) ^ (-s.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    ∃ j ≤ X + 1,
      Real.log ((V : ℝ) / U) / 2 ≤
        ‖∑ n ∈ (Finset.range j).filter (fun n ↦ U < n),
            ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) *
              (χ n * (n : ℂ) ^ (-(⟨σ, s.im⟩ : ℂ)))‖ := by
  obtain ⟨j, hj, hb⟩ :=
    exists_dirichlet_prefix_ge
      (fun n ↦ ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n) U X s hσ
  simp only [mul_assoc] at hb
  exact ⟨j, hj, (graham_dirichlet_at_zero_ge hq hχ hs hz hU hUV hVX hbudget).trans hb⟩

/-- A prefix of an aligned dyadic interval of length `2^k` has a block whose
norm is at least the prefix norm divided by `k+1`. Split at the midpoint and
retain the larger of the completed half and the block from the residual prefix. -/
theorem exists_dyadic_block_ge (f : ℕ → ℂ) (k A j : ℕ) (ha : 2 ^ k ∣ A) (hj : j ≤ 2 ^ k) :
    ∃ l ≤ k,
      ∃ b : ℕ,
        2 ^ l ∣ b ∧
          A ≤ b ∧
          b + 2 ^ l ≤ A + 2 ^ k ∧
          ‖∑ n ∈ Finset.Ico A (A + j), f n‖ ≤
            ((k : ℝ) + 1) * ‖∑ n ∈ Finset.Ico b (b + 2 ^ l), f n‖ := by
  induction k generalizing A j with
  | zero =>
    refine ⟨0, le_rfl, A, ha, le_rfl, le_rfl, ?_⟩
    simp only [pow_zero] at hj ⊢
    interval_cases j <;>
      simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, norm_zero, Nat.cast_zero,
        zero_add, one_mul, norm_nonneg, le_refl]
  | succ k ih =>
    let p := 2 ^ k
    have he : 2 ^ (k + 1) = p + p := by rw [pow_succ, Nat.mul_two]
    have hp : p ∣ A := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) ha
    have hright : A + p + p = A + 2 ^ (k + 1) := by rw [he, Nat.add_assoc]
    by_cases h : j ≤ p
    · obtain ⟨l, hl, b, hb, hab, hend, hnorm⟩ := ih A j hp h
      refine ⟨l, hl.trans (Nat.le_succ k), b, hb, hab, hend.trans ?_, ?_⟩
      · rw [he]
        exact Nat.add_le_add_left (Nat.le_add_right p p) A
      · rw [Nat.cast_succ]
        linarith only [hnorm, norm_nonneg (∑ n ∈ Finset.Ico b (b + 2 ^ l), f n)]
    · have hpj := Nat.le_of_lt (Nat.lt_of_not_ge h)
      have hh : j - p ≤ p := Nat.sub_le_iff_le_add.mpr (hj.trans_eq he)
      obtain ⟨l, hl, b, hb, hab, hend, hnorm⟩ := ih (A + p) (j - p) (dvd_add hp dvd_rfl) hh
      have heq : A + p + (j - p) = A + j := by rw [Nat.add_assoc, Nat.add_sub_of_le hpj]
      rw [heq] at hnorm
      let L := ∑ n ∈ Finset.Ico A (A + p), f n
      let R := ∑ n ∈ Finset.Ico (A + p) (A + j), f n
      let B := ‖∑ n ∈ Finset.Ico b (b + 2 ^ l), f n‖
      have hsum : L + R = ∑ n ∈ Finset.Ico A (A + j), f n :=
        Finset.sum_Ico_consecutive f (Nat.le_add_right A p) (Nat.add_le_add_left hpj A)
      change ‖R‖ ≤ ((k : ℝ) + 1) * B at hnorm
      rw [← hsum]
      by_cases hLB : ‖L‖ ≤ B
      · refine
          ⟨l, hl.trans (Nat.le_succ k), b, hb, (Nat.le_add_right A p).trans hab,
            hend.trans_eq hright, ?_⟩
        change ‖L + R‖ ≤ ((↑(k + 1) : ℝ) + 1) * B
        rw [Nat.cast_succ]
        linarith only [norm_add_le L R, hnorm, hLB]
      · refine ⟨k, Nat.le_succ k, A, hp, le_rfl, ?_, ?_⟩
        · rw [he]
          exact Nat.add_le_add_left (Nat.le_add_right p p) A
        · change ‖L + R‖ ≤ ((↑(k + 1) : ℝ) + 1) * ‖L‖
          rw [Nat.cast_succ]
          have hmul :=
            mul_le_mul_of_nonneg_left (le_of_not_ge hLB)
              (show 0 ≤ (k : ℝ) + 1 from (Nat.cast_add_one_pos k).le)
          linarith only [norm_add_le L R, hnorm, hmul]

/-- Every finite Dirichlet tail at a real part at least σ is dominated by
one dyadic block on the common line σ, with loss k+1. The coefficients may
already include a smoothing weight or a character twist. -/
theorem dirichlet_tail_dyadic_le (c : ℕ → ℂ) (U X k : ℕ) (ρ : ℂ) {σ : ℝ} (hσ : σ ≤ ρ.re)
    (hk : X + 1 ≤ 2 ^ k) :
    ∃ l ≤ k,
      ∃ b : ℕ,
        2 ^ l ∣ b ∧
          b + 2 ^ l ≤ 2 ^ k ∧
          ‖∑ n ∈ Finset.Ioc U X, c n * (n : ℂ) ^ (-ρ)‖ ≤
            ((k : ℝ) + 1) *
              ‖∑ n ∈ (Finset.Ico b (b + 2 ^ l)).filter (fun n ↦ U < n ∧ n ≤ X),
                  c n * (n : ℂ) ^ (-(⟨σ, ρ.im⟩ : ℂ))‖ := by
  obtain ⟨j, hj, hdet⟩ := exists_dirichlet_prefix_ge c U X ρ hσ
  let f := fun n : ℕ ↦ c n * (n : ℂ) ^ (-(⟨σ, ρ.im⟩ : ℂ))
  obtain ⟨l, hl, b, hb, _, hend, hn⟩ :=
    exists_dyadic_block_ge (fun n ↦ if U < n ∧ n ≤ X then f n else 0) k 0 j (dvd_zero _)
      (hj.trans hk)
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range, ← Finset.sum_filter] at hn hend
  have he :
    (Finset.range j).filter (fun n ↦ U < n ∧ n ≤ X) = (Finset.range j).filter (fun n ↦ U < n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Nat.le_of_lt_succ (h.1.trans_le hj)⟩⟩
  rw [he] at hn
  exact ⟨l, hl, b, hb, hend, hdet.trans hn⟩

/-- With a power-of-two cover of the summation range, each detected zero has a
large fixed-line polynomial on one aligned dyadic block. The support is clipped
to the original interval, so padding the last block adds no coefficient energy. -/
theorem graham_dyadic_at_zero {q U V X k : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) {σ : ℝ} (hσ : σ ≤ s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) (hU : 0 < U) (hUV : U ≤ V) (hVX : V ≤ X)
    (hk : X + 1 ≤ 2 ^ k)
    (hbudget :
      (q * (1 + ‖s‖ / s.re)) * (V * ((X : ℝ) / 2) ^ (-s.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    ∃ l ≤ k,
      ∃ b : ℕ,
        2 ^ l ∣ b ∧
          b + 2 ^ l ≤ 2 ^ k ∧
          Real.log ((V : ℝ) / U) / 2 ≤
            ((k : ℝ) + 1) *
              ‖∑ n ∈ (Finset.Ico b (b + 2 ^ l)).filter (fun n ↦ U < n ∧ n ≤ X),
                  ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) *
                    (χ n * (n : ℂ) ^ (-(⟨σ, s.im⟩ : ℂ)))‖ := by
  obtain ⟨l, hl, b, hb, hend, hn⟩ :=
    dirichlet_tail_dyadic_le
      (fun n : ℕ ↦ ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n) U X k s hσ hk
  simp only [mul_assoc] at hn
  exact ⟨l, hl, b, hb, hend, (graham_dirichlet_at_zero_ge hq hχ hs hz hU hUV hVX hbudget).trans hn⟩

/-- Sum the disk-based fixed-level estimates over the detecting supports. -/
theorem fixed_level_family_disk_le {ι : Type*} {q X : ℕ} [NeZero q] (hq : 1 < q) (J : Finset ι)
    (S : ι → Finset ℕ) (hS : ∀ i ∈ J, S i ⊆ Finset.Ioc 0 X) (T r σ threshold : ℝ) (hT : 1 ≤ T)
    (hr : 0 < r) (hg : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hhi : σ ≤ 1) (hp : 0 ≤ threshold)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (a : ℕ → ℂ)
    (hdet :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          ∃ i ∈ J,
            threshold ≤ ‖hybridDirichletPoly (S i) (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let w (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
    r * ((∑ χ, ∑ ρ ∈ Z χ, w χ ρ) * threshold) ≤
      ∑ i ∈ J,
        (B * (C * ∑ n ∈ S i, ‖a n‖ ^ 2) +
          2 * r ^ 2 * (B * (C * ∑ n ∈ S i, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  classical
  intro B C w
  let P (i : ι) (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
    threshold ≤ ‖hybridDirichletPoly (S i) (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2
  let F (i : ι) (χ : DirichletCharacter ℂ q) := (Z χ).filter (P i χ)
  have hcov (χ : DirichletCharacter ℂ q) : (∑ ρ ∈ Z χ, w χ ρ) ≤ ∑ i ∈ J, ∑ ρ ∈ F i χ, w χ ρ := by
    simp only [F, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    obtain ⟨i, hi, h⟩ := hdet χ ρ hρ
    have hb :=
      Finset.single_le_sum (f := fun i ↦ if P i χ ρ then w χ ρ else 0)
        (fun j _ ↦ ite_nonneg (Nat.cast_nonneg _) le_rfl) hi
    simpa only [ite_eq_left (show P i χ ρ from h)] using hb
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun χ _ ↦ hcov χ)
  rw [Finset.sum_comm (s := Finset.univ) (t := J)] at hm
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hp) hr.le).trans
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  apply
    fixed_level_detected_disk_le hq (S i) (hS i hi) T r σ threshold hT hr hg hhi (F i)
      (by simp only [F, hprincipal, Finset.filter_empty])
      (fun χ ρ hρ ↦ hZ χ ρ (Finset.mem_filter.mp hρ).1) a
  exact fun χ ρ hρ ↦ (Finset.mem_filter.mp hρ).2

/-- A finite family of polynomials may detect different zeros at one level.
Cover the zeros by the threshold sets and sum their individual estimates.
Overlapping sets are allowed because analytic orders are nonnegative. -/
theorem fixed_level_family_order_le {ι : Type*} {q X : ℕ} [NeZero q] (hq : 1 < q) (J : Finset ι)
    (S : ι → Finset ℕ) (hS : ∀ i ∈ J, S i ⊆ Finset.Ioc 0 X) (T r σ threshold : ℝ) (hT : 1 ≤ T)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hp : 0 ≤ threshold)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (a : ℕ → ℂ)
    (hdet :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          ∃ i ∈ J,
            threshold ≤ ‖hybridDirichletPoly (S i) (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let w (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
    r * ((∑ χ, ∑ ρ ∈ Z χ, w χ ρ) * threshold) ≤
      ∑ i ∈ J,
        (B * (C * ∑ n ∈ S i, ‖a n‖ ^ 2) +
          2 * r ^ 2 * (B * (C * ∑ n ∈ S i, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  apply fixed_level_family_disk_le hq J S hS T r σ threshold hT hr _ hhi hp Z hprincipal hZ a hdet
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hr.le hr' 2
  linarith only [h₁, h₂]

/-- At each scale the quotient by the block width partitions the support.
Summing coefficient energy over all blocks up to depth `k` therefore costs
exactly `k+1` copies of the original energy, independently of the prefix length. -/
theorem dyadic_sum_energy (S : Finset ℕ) {X : ℕ} (hS : S ⊆ Finset.Ioc 0 X) (k : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ (Finset.range (k + 1)) ×ˢ (Finset.range (X + 1)), ∑ n ∈ S with n / 2 ^ p.1 = p.2, f n) =
      ((k : ℝ) + 1) * ∑ n ∈ S, f n := by
  have he (l : ℕ) : (∑ j ∈ Finset.range (X + 1), ∑ n ∈ S with n / 2 ^ l = j, f n) = ∑ n ∈ S, f n :=
    Finset.sum_fiberwise_of_maps_to
      (fun n hn ↦
        Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Nat.div_le_self n _).trans (Finset.mem_Ioc.mp (hS hn)).2)))
      f
  rw [Finset.sum_product]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Sum the disk-based estimates over dyadic blocks, with one energy term per scale. -/
theorem fixed_level_dyadic_disk_le {q X : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 X) (k : ℕ) (T r σ threshold : ℝ) (hT : 1 ≤ T) (hr : 0 < r)
    (hg : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hhi : σ ≤ 1) (hp : 0 ≤ threshold)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (a : ℕ → ℂ)
    (hdet :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          ∃ l ≤ k,
            ∃ j ≤ X,
              threshold ≤
                ‖hybridDirichletPoly (S.filter (fun n ↦ n / 2 ^ l = j))
                      (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^
                  2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let w (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
    r * ((∑ χ, ∑ ρ ∈ Z χ, w χ ρ) * threshold) ≤
      ((k : ℝ) + 1) *
        (B * (C * ∑ n ∈ S, ‖a n‖ ^ 2) +
          2 * r ^ 2 * (B * (C * ∑ n ∈ S, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  intro B C w
  let J := (Finset.range (k + 1)) ×ˢ (Finset.range (X + 1))
  let D (p : ℕ × ℕ) := S.filter (fun n ↦ n / 2 ^ p.1 = p.2)
  apply
    (fixed_level_family_disk_le hq J D (fun p _ ↦ (Finset.filter_subset _ _).trans hS) T r σ
        threshold hT hr hg hhi hp Z hprincipal hZ a (fun χ ρ hρ ↦ ?_)).trans_eq
  · dsimp only [D, J]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dyadic_sum_energy S hS k]
    ring
  · obtain ⟨l, hl, j, hj, he⟩ := hdet χ ρ hρ
    exact
      ⟨(l, j),
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
            Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩,
        he⟩

/-- If every zero is detected on one dyadic block, summing the fixed-level
bounds costs only one factor per scale in the two coefficient energies. -/
theorem fixed_level_dyadic_order_le {q X : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 X) (k : ℕ) (T r σ threshold : ℝ) (hT : 1 ≤ T) (hr : 0 < r)
    (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hp : 0 ≤ threshold)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (a : ℕ → ℂ)
    (hdet :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          ∃ l ≤ k,
            ∃ j ≤ X,
              threshold ≤
                ‖hybridDirichletPoly (S.filter (fun n ↦ n / 2 ^ l = j))
                      (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^
                  2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let w (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
    r * ((∑ χ, ∑ ρ ∈ Z χ, w χ ρ) * threshold) ≤
      ((k : ℝ) + 1) *
        (B * (C * ∑ n ∈ S, ‖a n‖ ^ 2) +
          2 * r ^ 2 * (B * (C * ∑ n ∈ S, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  apply fixed_level_dyadic_disk_le hq S hS k T r σ threshold hT hr _ hhi hp Z hprincipal hZ a hdet
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hr.le hr' 2
  linarith only [h₁, h₂]

/-- The coefficient of the fixed-line Graham detector consists of the divisor
sum times the real-part Dirichlet weight. Its imaginary phase is supplied by
the hybrid polynomial at the sampled ordinate. -/
noncomputable def grahamLineCoeff (U V : ℕ) (σ : ℝ) (n : ℕ) : ℂ :=
  ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * (n : ℂ) ^ (-(σ : ℂ))

/-- On positive indices the fixed-line Dirichlet sum is exactly the hybrid
polynomial used for sampling, by splitting the complex power into its two factors. -/
theorem graham_line_eq_hybrid {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (U V : ℕ) (σ t : ℝ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S,
        ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) *
          (χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ)))) =
      hybridDirichletPoly S (fun n ↦ grahamLineCoeff U V σ n * χ n) t := by
  unfold hybridDirichletPoly
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS n hn).ne'
  have he : -(⟨σ, t⟩ : ℂ) = -(σ : ℂ) + (-(t : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
        mul_zero, mul_one, sub_zero, zero_add, add_zero]
  rw [he, Complex.cpow_add _ _ hz, Complex.cpow_def_of_ne_zero hz (-(t : ℂ) * Complex.I), ←
    Complex.natCast_log]
  simp only [grahamLineCoeff, Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf

/-- Intersect a dyadic block with the detection window by fixing the quotient.
The two division inequalities keep the upper endpoint of the block open. -/
private theorem dyadic_filter_eq (A X l j : ℕ) :
    (Finset.Ico (2 ^ l * j) (2 ^ l * j + 2 ^ l)).filter (fun n ↦ A < n ∧ n ≤ X) =
      (Finset.Ioc A X).filter (fun n ↦ n / 2 ^ l = j) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
  have hp := Nat.two_pow_pos l
  rw [le_antisymm_iff (a := n / 2 ^ l), ← Nat.lt_succ_iff (m := n / 2 ^ l),
    Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, Nat.succ_mul, Nat.mul_comm j, and_comm]
  exact and_congr Iff.rfl and_comm

/-- A positive detection threshold forces the quotient block to contain an index at most X.
Divide by the positive depth factor and square to obtain the sampling bound for either weight. -/
private theorem detected_block_bound {A X l j k : ℕ} {u t : ℝ} {a : ℕ → ℂ} (hu : 0 < u)
    (hb :
      u ≤
        ((k : ℝ) + 1) *
          ‖hybridDirichletPoly ((Finset.Ioc A X).filter (fun n ↦ n / 2 ^ l = j)) a t‖) :
    j ≤ X ∧
      (u / ((k : ℝ) + 1)) ^ 2 ≤
        ‖hybridDirichletPoly ((Finset.Ioc A X).filter (fun n ↦ n / 2 ^ l = j)) a t‖ ^ 2 := by
  have hn : ((Finset.Ioc A X).filter (fun n ↦ n / 2 ^ l = j)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, hybridDirichletPoly, Finset.sum_empty, norm_zero,
      mul_zero] at hb
    exact hu.not_ge hb
  obtain ⟨n, hn⟩ := hn
  obtain ⟨hnX, hj⟩ := Finset.mem_filter.mp hn
  have hk : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  refine ⟨hj ▸ (Nat.div_le_self n _).trans (Finset.mem_Ioc.mp hnX).2, ?_⟩
  exact
    pow_le_pow_left₀ (div_nonneg hu.le hk.le) ((div_le_iff₀ hk).mpr (hb.trans_eq (mul_comm _ _))) _

/-- Every zero satisfying the truncation budget is detected by a quotient-indexed
block on the common fixed line, at the squared threshold used for multiplicity counting. -/
theorem graham_hybrid_block_at_zero {q U V X k : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) {σ : ℝ} (hσ : σ ≤ s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) (hU : 0 < U) (hUV : U < V) (hVX : V ≤ X)
    (hk : X + 1 ≤ 2 ^ k)
    (hbudget :
      (q * (1 + ‖s‖ / s.re)) * (V * ((X : ℝ) / 2) ^ (-s.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    ∃ l ≤ k,
      ∃ j ≤ X,
        (Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)) ^ 2 ≤
          ‖hybridDirichletPoly ((Finset.Ioc U X).filter (fun n ↦ n / 2 ^ l = j))
                (fun n ↦ grahamLineCoeff U V σ n * χ n) s.im‖ ^
            2 := by
  obtain ⟨l, hl, b, ⟨j, rfl⟩, _, hb⟩ :=
    graham_dyadic_at_zero hq hχ hs hσ hz hU hUV.le hVX hk hbudget
  let D := (Finset.Ioc U X).filter (fun n ↦ n / 2 ^ l = j)
  rw [dyadic_filter_eq U X l j,
    graham_line_eq_hybrid χ U V σ s.im D
      (fun n hn ↦ hU.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1)] at hb
  have hL := Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hU)).mpr (Nat.cast_lt.mpr hUV))
  exact ⟨l, hl, j, detected_block_bound (k := k) (half_pos hL) hb⟩

/-- The explicit Abel budget alone suffices to count a finite family of completed
zeros at one level using the Graham coefficient energy and its height derivative. -/
theorem graham_fixed_level_order_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U < V) (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r)
    (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (hbudget :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          (q * (1 + ‖ρ‖ / ρ.re)) * (V * ((X : ℝ) / 2) ^ (-ρ.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let a := grahamLineCoeff U V σ
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) *
        (B * (C * ∑ n ∈ Finset.Ioc U X, ‖a n‖ ^ 2) +
          2 * r ^ 2 *
            (B * (C * ∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  apply
    fixed_level_dyadic_order_le hq (Finset.Ioc U X) (Finset.Ioc_subset_Ioc_left hU.le) k T r σ _ hT
      hr hr' hlo hhi (sq_nonneg _) Z hprincipal hZ
  intro χ ρ hρ
  have hχ : χ ≠ 1 := fun he ↦ (Finset.notMem_empty ρ) (hprincipal ▸ he ▸ hρ)
  obtain ⟨hσ, _, _, hz⟩ := hZ χ ρ hρ
  have hp := (show (0 : ℝ) < 73 / 125 by norm_num only).trans_le (hlo.trans hσ)
  have hL : DirichletCharacter.LFunction χ ρ = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ
        (Or.inl (fun he ↦ hp.ne' (congrArg Complex.re he))),
      hz, zero_div]
  exact graham_hybrid_block_at_zero hq hχ hp hσ hL hU hUV hVX hk (hbudget χ ρ hρ)

/-- Partial summation transfers a linear prefix bound to a decreasing weight
on a tail. The additive error is charged once at the lower endpoint. -/
private theorem weighted_tail_of_prefix (f w : ℕ → ℝ) (U : ℕ) (A B : ℝ)
    (hw : ∀ n, U ≤ n → w (n + 1) ≤ w n) (hp : ∀ n, 0 ≤ w n) (hf : ∀ n, 0 ≤ f n)
    (hF : ∀ n, (∑ j ∈ Finset.Ioc 0 n, f j) ≤ A * n + B) (X : ℕ) (hUX : U ≤ X) :
    (∑ n ∈ Finset.Ioc U X, f n * w n) ≤ (A * U + B) * w U + A * ∑ n ∈ Finset.Ioc U X, w n := by
  let E (n : ℕ) := A * n + B - ∑ j ∈ Finset.Ioc 0 n, f j
  have hE (n : ℕ) : 0 ≤ E n := sub_nonneg.mpr (hF n)
  suffices h :
    (∑ n ∈ Finset.Ioc U X, f n * w n) + E X * w X ≤
      (A * U + B) * w U + A * ∑ n ∈ Finset.Ioc U X, w n
    by linarith only [h, mul_nonneg (hE X) (hp X)]
  induction X, hUX using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.sum_empty, zero_add, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Finset.sum_nonneg fun j _ ↦ hf j)) (hp U)
  | succ n hn
    ih =>
    have he : E (n + 1) = E n + A - f (n + 1) := by
      simp only [E, Nat.cast_succ, Finset.sum_Ioc_succ_top (Nat.zero_le n)]
      ring
    simp only [Finset.sum_Ioc_succ_top hn, he]
    linarith only [ih, mul_le_mul_of_nonneg_left (hw n hn) (hE n)]

/-- Bounding each supported Graham coefficient by the logarithmic cutoff width
gives a linear prefix estimate with no additive floor error, at the cost of
the cube of the harmonic sum up to the upper cutoff. -/
theorem graham_harmonic_prefix_le {U V : ℕ} (hU : 0 < U) (hUV : U ≤ V) (X : ℕ) :
    let L := Real.log ((V : ℝ) / U)
    let H := ∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d) ^ 2) ≤
      (L ^ 2 * H ^ 3) * X := by
  intro L H
  let D (n : ℕ) := (Finset.Icc 1 V).filter (fun d ↦ d ∣ n)
  have hb (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) :
    (∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d) ^ 2 ≤ L ^ 2 * (D n).card ^ 2 := by
    rw [Arithmetic.graham_sum_eq_filtered hUV (Finset.mem_Ioc.mp hn).1, ← sq_abs]
    have ha : |∑ d ∈ D n, Arithmetic.grahamWeight U V d| ≤ (D n).card * L := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      obtain ⟨hd₀, hdV⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      exact Arithmetic.abs_grahamWeight_le hU hUV hd₀ hdV
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans_eq (by rw [mul_pow, mul_comm])
  apply (Finset.sum_le_sum hb).trans
  rw [← Finset.mul_sum]
  exact
    (mul_le_mul_of_nonneg_left (Arithmetic.short_divisor_count_square_le X V)
          (sq_nonneg L)).trans_eq
      (by
        dsimp only [H]; ring)

/-- A linear prefix bound with an additive error transfers by partial summation
to a fixed-line energy bound for every real part above one half. -/
private theorem graham_energy_of_prefix {U V X : ℕ} (hU : 0 < U) (hUX : U ≤ X) {σ A B : ℝ}
    (hs : 1 / 2 < σ) (ha : 0 ≤ A)
    (hF :
      ∀ n : ℕ,
        (∑ j ∈ Finset.Ioc 0 n, (∑ d ∈ j.divisors, Arithmetic.grahamWeight U V d) ^ 2) ≤ A * n + B) :
    (∑ n ∈ Finset.Ioc U X, ‖grahamLineCoeff U V σ n‖ ^ 2) ≤
      (A * U + B) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  let f (n : ℕ) := (∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d) ^ 2
  let w (n : ℕ) := (n : ℝ) ^ (-2 * σ)
  have hu := Nat.cast_pos (α := ℝ).mpr hU
  have hex : -2 * σ < -1 := by linarith only [hs]
  have hpow {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : y ^ (-2 * σ) ≤ x ^ (-2 * σ) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith only [hex])
  have hsum :=
    weighted_tail_of_prefix f w U A B
      (fun n hn ↦ hpow (hu.trans_le (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr (Nat.le_succ n)))
      (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun n ↦ sq_nonneg _) hF X hUX
  have he (n : ℕ) (hn : n ∈ Finset.Ioc U X) : ‖grahamLineCoeff U V σ n‖ ^ 2 = f n * w n := by
    have hn₀ := Nat.cast_pos (α := ℝ).mpr (hU.trans (Finset.mem_Ioc.mp hn).1)
    rw [grahamLineCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm := Complex.norm_cpow_eq_rpow_re_of_pos hn₀ (-(σ : ℂ))
    simp only [Complex.ofReal_natCast, Complex.neg_re, Complex.ofReal_re] at hnorm
    rw [hnorm, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    simp only [f, w, Nat.cast_ofNat, neg_mul, mul_comm σ]
  rw [Finset.sum_congr rfl he]
  apply hsum.trans
  apply add_le_add_right (mul_le_mul_of_nonneg_left _ ha)
  have hm : AntitoneOn (fun x : ℝ ↦ x ^ (-2 * σ)) (Set.Icc (U : ℝ) X) := fun _ hx _ _ hxy ↦
    hpow (hu.trans_le hx.1) hxy
  have hi :=
    hm.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt hex hu)
      (fun x hx ↦ Real.rpow_nonneg (hu.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt hex hu, show -2 * σ + 1 = 1 - 2 * σ by ring,
    show 1 - 2 * σ = -(2 * σ - 1) by ring, neg_div_neg_eq] at hi
  simpa only [Finset.sum_Ico_add' (fun n ↦ w n), Finset.Ico_add_one_add_one_eq_Ioc, w,
    neg_sub] using hi

/-- For real part above one half the fixed-line Graham energy is uniformly
bounded in the upper summation length. Abel summation charges the floor error
only at the lower cutoff and integrates the remaining negative power. -/
theorem graham_line_energy_le {U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hUX : U ≤ X) {σ : ℝ}
    (hs : 1 / 2 < σ) :
    let A := 100 * (9 + 8 * Real.log V / Real.log 2)
    (∑ n ∈ Finset.Ioc U X, ‖grahamLineCoeff U V σ n‖ ^ 2) ≤
      (A * U + (V : ℝ) ^ 2) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  intro A
  have ha : 0 ≤ A := by
    have hv := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
    dsimp only [A]
    exact
      mul_nonneg (by norm_num only)
        (add_nonneg (by norm_num only)
          (div_nonneg (mul_nonneg (by norm_num only) hv) (Real.log_nonneg (by norm_num only))))
  exact
    graham_energy_of_prefix hU hUX hs ha
      (fun n ↦ by
        simpa only [A, mul_right_comm (100 : ℝ)] using
          Arithmetic.graham_mean_square_log_le hU hUV n)

/-- The harmonic sum over the first `n` integers is nonnegative term by term.
This supplies the signs for the cubic and fourth moment coefficient bounds. -/
private theorem fixed_harmonic_nonneg (n : ℕ) : 0 ≤ ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) := by
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Using the harmonic prefix bound removes the additive upper-cutoff square
from the fixed-line energy. The price is only logarithmic in the upper cutoff. -/
theorem graham_line_harmonic_le {U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hUX : U ≤ X) {σ : ℝ}
    (hs : 1 / 2 < σ) :
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    (∑ n ∈ Finset.Ioc U X, ‖grahamLineCoeff U V σ n‖ ^ 2) ≤
      (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  intro A
  have ha : 0 ≤ A := by exact mul_nonneg (sq_nonneg _) (pow_nonneg (fixed_harmonic_nonneg V) _)
  exact
    add_zero (A * U) ▸
      graham_energy_of_prefix (B := 0) hU hUX hs ha
        (fun n ↦ (graham_harmonic_prefix_le hU hUV n).trans_eq (add_zero _).symm)

/-- At nonnegative height the fixed level sieve constant is nonnegative.
Its length and height terms are products of natural casts and positive constants,
so it can multiply either coefficient energy bound. -/
private theorem fixed_sieve_nonneg (q X : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ 8 * Real.pi * (6 * (X : ℝ) + 4 * (2 + (q : ℝ)) * T) := by
  exact
    mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
      (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_four (add_nonneg zero_le_two (Nat.cast_nonneg _))) hT))

/-- A coefficient energy bound controls the detected order and the height derivative. -/
private theorem graham_order_of_energy {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U < V) (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r)
    (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (hbudget :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          (q * (1 + ‖ρ‖ / ρ.re)) * (V * ((X : ℝ) / 2) ^ (-ρ.re)) ≤ Real.log ((V : ℝ) / U) / 2)
    {E : ℝ} (he : (∑ n ∈ Finset.Ioc U X, ‖grahamLineCoeff U V σ n‖ ^ 2) ≤ E) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) * (B * (C * E) + 2 * r ^ 2 * (B * (C * (Real.log X ^ 2 * E)))) := by
  intro B C
  let a := grahamLineCoeff U V σ
  have hd :
    (∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2) ≤ Real.log X ^ 2 * E := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨hnU, hnX⟩ := Finset.mem_Ioc.mp hn
    have hl := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans hnU))
    simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl, one_mul, mul_pow]
    exact
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hl
          (Real.log_le_log (Nat.cast_pos.mpr (hU.trans hnU)) (Nat.cast_le.mpr hnX)) 2)
        (sq_nonneg _)
  have hB : 0 ≤ B := by
    apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
    linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]
  have hC : 0 ≤ C := by
    dsimp only [C]; exact fixed_sieve_nonneg q X (zero_le_one.trans hT)
  have h :=
    graham_fixed_level_order_le hq hU hUV hVX hk T r σ hT hr hr' hlo hhi Z hprincipal hZ hbudget
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ ((Nat.cast_add_one_pos k).le)
  exact
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC) hB)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC) hB)
        (mul_nonneg zero_le_two (sq_nonneg _)))

/-- The fixed-level detected order bound with both coefficient energies replaced
by elementary cutoff expressions. The derivative contributes at most log-squared
of the polynomial length times the undifferentiated energy. -/
theorem graham_order_cutoff_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (hbudget :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          (q * (1 + ‖ρ‖ / ρ.re)) * (V * ((X : ℝ) / 2) ^ (-ρ.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let A := 100 * (9 + 8 * Real.log V / Real.log 2)
    let E := (A * U + (V : ℝ) ^ 2) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) * (B * (C * E) + 2 * r ^ 2 * (B * (C * (Real.log X ^ 2 * E)))) := by
  intro B C A E
  apply graham_order_of_energy hq hU hUV hVX hk T r σ hT hr hr' hlo hhi Z hprincipal hZ hbudget
  exact graham_line_energy_le hU hUV.le (hUV.le.trans hVX) (by linarith only [hlo])

/-- The fixed-level multiplicity estimate using the floor-error-free harmonic prefix bound. -/
theorem graham_order_harmonic_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (hbudget :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          (q * (1 + ‖ρ‖ / ρ.re)) * (V * ((X : ℝ) / 2) ^ (-ρ.re)) ≤ Real.log ((V : ℝ) / U) / 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let E := (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) * (B * (C * E) + 2 * r ^ 2 * (B * (C * (Real.log X ^ 2 * E)))) := by
  intro B C A E
  apply graham_order_of_energy hq hU hUV hVX hk T r σ hT hr hr' hlo hhi Z hprincipal hZ hbudget
  exact graham_line_harmonic_le hU hUV.le (hUV.le.trans hVX) (by linarith only [hlo])

/-- The elementary Abel budget forces a lower bound on the length factor in the
harmonic energy estimate. For real parts at most one it costs at least four
times the conductor-height factor, for every admissible choice of cutoffs. -/
theorem abel_budget_length_lower {U V X H β σ : ℝ} (hU : 1 ≤ U) (hV : 0 < V) (hX : 2 ≤ X)
    (hβ : β ≤ 1) (hσ : σ ≤ 1) (hb : H * (V * (X / 2) ^ (-β)) ≤ Real.log (V / U) / 2) :
    4 * H ≤ X * U ^ (1 - 2 * σ) := by
  have hu := zero_lt_one.trans_le hU
  have hx : 1 ≤ X / 2 := by linarith only [hX]
  have hk := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) β
  have hl := Real.log_le_self (div_nonneg hV.le hu.le)
  rw [Real.rpow_neg (zero_le_one.trans hx), ← div_eq_mul_inv] at hb
  have he : H * V / (X / 2) ^ β ≤ V / U / 2 := by
    rw [mul_div_assoc]
    linarith only [hb, hl]
  have hh := (div_le_iff₀ hk).mp he
  have hc : 2 * (H * U) ≤ (X / 2) ^ β := by
    apply (mul_le_mul_iff_of_pos_right hV).mp
    have h := mul_le_mul_of_nonneg_right hh hu.le
    have heq : V / U / 2 * (X / 2) ^ β * U = V * (X / 2) ^ β / 2 := by
      rw [div_eq_mul_inv V U]
      linear_combination (V * (X / 2) ^ β / 2) * inv_mul_cancel₀ hu.ne'
    rw [heq] at h
    linarith only [h]
  have hp := Real.rpow_le_rpow_of_exponent_le hx hβ
  rw [Real.rpow_one] at hp
  have hu' : U⁻¹ ≤ U ^ (1 - 2 * σ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith only [hσ])
  calc
    4 * H ≤ X / U := (le_div_iff₀ hu).mpr (by linarith only [hc, hp])
    _ ≤ _ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hu' (by linarith only [hX])

/-- At the left endpoint of the density strip, even after allowing any fixed
constant, the elementary Abel length factor eventually exceeds the target power.
This quantifies the loss in the truncation estimate itself. -/
theorem abel_length_exceeds_density (C : ℝ) :
    ∀ᶠ H : ℝ in Filter.atTop,
      ∀ U V X β : ℝ,
        1 ≤ U →
          0 < V →
          2 ≤ X →
          β ≤ 1 →
          H * (V * (X / 2) ^ (-β)) ≤ Real.log (V / U) / 2 →
          C * H ^ ((2401 / 1000 : ℝ) * (1 - 73 / 125)) < X * U ^ (1 - 2 * (73 / 125 : ℝ)) := by
  let α : ℝ := 2401 / 1000 * (1 - 73 / 125)
  have hα : 0 < 1 - α := by norm_num only [α]
  filter_upwards [(tendsto_rpow_atTop hα).eventually (Filter.eventually_gt_atTop C),
    Filter.eventually_gt_atTop (0 : ℝ)] with H hpow hH
  intro U V X β hU hV hX hβ hb
  have h := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hH α)
  change C * H ^ α < H ^ (1 - α) * H ^ α at h
  rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one] at h
  exact
    h.trans_le
      ((show H ≤ 4 * H by linarith only [hH]).trans
        (abel_budget_length_lower hU hV hX hβ (by norm_num only : (73 / 125 : ℝ) ≤ 1) hb))

/-- At a zero of a nonprincipal character, the linearly smoothed Mellin integrand
with an entire multiplier extends holomorphically across the origin. The divided
difference removes the zero denominator; only the kernel pole at minus one remains
excluded. This permits contour shifts through zero without a residue there. -/
theorem exists_regular_smoothed_detector {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (M : ℂ → ℂ) (hM : Differentiable ℂ M) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {s | s ≠ -1} ∧
        ∀ s : ℂ, s ≠ 0 → F s = χ.LFunction (ρ + s) * M s / (s * (s + 1)) := by
  let f : ℂ → ℂ := fun s ↦ χ.LFunction (ρ + s)
  have hf : Differentiable ℂ f :=
    (χ.differentiable_LFunction hχ).comp (differentiable_id.const_add ρ)
  have hd : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
  refine ⟨fun s ↦ dslope f 0 s * M s / (s + 1), ?_, ?_⟩
  · intro s hs
    exact
      (((hd s).mul (hM s)).div ((differentiableAt_id).add_const 1)
          (fun h ↦ hs (eq_neg_of_add_eq_zero_left h))).differentiableWithinAt
  · intro s hs
    change dslope f 0 s * M s / (s + 1) = _
    rw [dslope_of_ne _ hs, slope_def_module]
    simp only [f, add_zero, hρ, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring

/-- For a nonprincipal character zero and an entire multiplier, the two finite
vertical detector integrals differ exactly by the horizontal edges. The rectangle
crosses zero and stays to the right of the kernel pole at minus one. -/
theorem smoothed_detector_rectangle {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (M : ℂ → ℂ) (hM : Differentiable ℂ M) (z w : ℂ)
    (hz : -1 < z.re) (hl : z.re < 0) (hr : 0 < w.re) (hb : z.im < 0) (ht : 0 < w.im) :
    let G := fun s : ℂ ↦ χ.LFunction (ρ + s) * M s / (s * (s + 1))
    (∫ x : ℝ in z.re..w.re, G (x + z.im * Complex.I)) -
            (∫ x : ℝ in z.re..w.re, G (x + w.im * Complex.I)) +
          Complex.I • (∫ y : ℝ in z.im..w.im, G (w.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in z.im..w.im, G (z.re + y * Complex.I)) =
      0 := by
  obtain ⟨F, hd, he⟩ := exists_regular_smoothed_detector χ hχ hρ M hM
  have hrect :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w
      (hd.mono
        (fun s hs ↦ by
          have hx := hs.1.1
          rw [min_eq_left (hl.le.trans hr.le)] at hx
          intro h
          rw [h, Complex.neg_re, Complex.one_re] at hx
          exact hz.not_ge hx))
  have hh (b : ℝ) (h : b ≠ 0) (x : ℝ) : F (x + b * Complex.I) = _ :=
    he _
      (fun e ↦
        h
          (by
            simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, zero_mul, add_zero, zero_add, Complex.zero_im] using
              congrArg Complex.im e))
  have hv (a : ℝ) (h : a ≠ 0) (y : ℝ) : F (a + y * Complex.I) = _ :=
    he _
      (fun e ↦
        h
          (by
            simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re] using
              congrArg Complex.re e))
  simpa only [hh _ hb.ne, hh _ ht.ne', hv _ hr.ne', hv _ hl.ne] using hrect

/-- Above unit absolute height, an Abel bound for the nonprincipal L-function
and the two kernel denominators give reciprocal height decay, uniform wherever
the shifted real part is bounded below and the multiplier is bounded. -/
theorem smoothed_detector_norm_le {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (ρ s m : ℂ) {δ B : ℝ} (hδ : 0 < δ) (hre : δ ≤ (ρ + s).re) (hm : ‖m‖ ≤ B)
    (ht : 1 ≤ |s.im|) :
    ‖χ.LFunction (ρ + s) * m / (s * (s + 1))‖ ≤ (q : ℝ) * (‖ρ‖ + 1) * B / (δ * |s.im|) := by
  have hs := ht.trans (Complex.abs_im_le_norm s)
  have ht' : |s.im| ≤ ‖s + 1‖ := by
    simpa only [Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (s + 1)
  have hsum : ‖ρ + s‖ ≤ (‖ρ‖ + 1) * ‖s‖ :=
    (norm_add_le ρ s).trans (by nlinarith only [mul_le_mul_of_nonneg_left hs (norm_nonneg ρ)])
  have hL :=
    (le_div_iff₀ (hδ.trans_le hre)).mp (DirichletL.norm_lFunction_le hq hχ (hδ.trans_le hre))
  have hnum :=
    (mul_le_mul_of_nonneg_left hre (norm_nonneg (χ.LFunction (ρ + s)))).trans
      (hL.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg q)))
  have hfac := mul_le_mul_of_nonneg_right hnum (norm_nonneg m)
  have hB := (norm_nonneg m).trans hm
  have hpos := zero_lt_one.trans_le ht
  rw [norm_div, norm_mul, norm_mul,
    div_le_div_iff₀ (mul_pos (zero_lt_one.trans_le hs) (hpos.trans_le ht')) (mul_pos hδ hpos)]
  calc
    _ ≤ ((q : ℝ) * ((‖ρ‖ + 1) * ‖s‖) * ‖m‖) * |s.im| := by
      convert mul_le_mul_of_nonneg_right hfac hpos.le using 1
      ring
    _ ≤ ((q : ℝ) * ((‖ρ‖ + 1) * ‖s‖) * B) * ‖s + 1‖ := by gcongr
    _ = _ := by ring

/-- The shifted Graham mollifier is entire for every shift and both cutoffs.
Its finite sum involves only positive bases, so each complex power is entire
in the contour variable. This verifies the multiplier premise for shifting
the smoothed detector through a zero. -/
theorem differentiable_graham_mollifier {q : ℕ} (χ : DirichletCharacter ℂ q) (U V : ℕ) (ρ : ℂ) :
    Differentiable ℂ
      (fun s : ℂ ↦
        ∑ d ∈ Finset.Icc 1 V,
          (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + s))) := by
  apply Differentiable.fun_sum
  intro d hd
  have hd₀ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)
  exact (((differentiable_id.const_add ρ).neg.const_cpow (Or.inl hd₀)).const_mul _)

/-- The Graham mollifier has norm at most its upper cutoff throughout the
closed right half-plane. Each character twist and each power has norm at most
one, so the absolute mass of the Graham weights bounds the entire sum. -/
theorem graham_mollifier_norm_le {q U V : ℕ} (χ : DirichletCharacter ℂ q) (hU : 0 < U) (hUV : U ≤ V)
    (z : ℂ) (hz : 0 ≤ z.re) :
    ‖∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)‖ ≤
      (V : ℝ) := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum _).trans (Arithmetic.graham_abs_mass_le hU hUV)
  intro d hd
  have hd₁ := (Finset.mem_Icc.mp hd).1
  have hn : ‖(d : ℂ) ^ (-z)‖ = (d : ℝ) ^ (-z.re) := by
    simpa only [Complex.ofReal_natCast, Complex.neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hd₁) (-z)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hn]
  apply
    (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd₁) (neg_nonpos.mpr hz))).trans
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

/-- For the Graham mollifier of length V at a shifted argument with real part
at least δ > 0, the linear smoothing kernel gives uniform reciprocal-height
decay with explicit constant q (‖ρ‖ + 1) V / δ on horizontal edges. -/
theorem graham_smoothed_detector_norm_le {q U V : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (ρ s : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hre : δ ≤ (ρ + s).re) (ht : 1 ≤ |s.im|) :
    ‖χ.LFunction (ρ + s) *
            (∑ d ∈ Finset.Icc 1 V,
              (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + s))) /
          (s * (s + 1))‖ ≤
      (q : ℝ) * (‖ρ‖ + 1) * V / (δ * |s.im|) := by
  exact
    smoothed_detector_norm_le hq hχ ρ s _ hδ hre
      (graham_mollifier_norm_le χ hU hUV _ (hδ.le.trans hre)) ht

/-- Integrating the explicit Graham detector bound across a horizontal segment
of width b - a costs only that width. Both signs of the height are allowed,
so the estimate applies to both horizontal sides of the contour. -/
theorem graham_horizontal_integral_le {q U V : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (ρ : ℂ) {a b t δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (ha : δ ≤ ρ.re + a) (ht : 1 ≤ |t|) :
    ‖∫ x : ℝ in a..b,
          let s : ℂ := x + t * Complex.I
          χ.LFunction (ρ + s) *
              (∑ d ∈ Finset.Icc 1 V,
                (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + s))) /
            (s * (s + 1))‖ ≤
      (q : ℝ) * (‖ρ‖ + 1) * V / (δ * |t|) * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  let s : ℂ := x + t * Complex.I
  have hs : s.im = t := by
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  have hr : δ ≤ (ρ + s).re := by
    simpa only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] using
      ha.trans (add_le_add_right hx.1.le ρ.re)
  simpa only [hs] using graham_smoothed_detector_norm_le hq hχ hU hUV ρ s hδ hr (hs ▸ ht)

/-- For a measurable function bounded by C/t above R > 0, its squared norm
is integrable there and the tail integral is at most C²/R. Integrating the
inverse-square majorant gives an explicit remainder for vertical estimates. -/
private theorem square_tail_of_reciprocal {f : ℝ → ℂ} (hf : Measurable f) {C R : ℝ} (hR : 0 < R)
    (h : ∀ t ∈ Set.Ioi R, ‖f t‖ ≤ C / t) :
    MeasureTheory.IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Ioi R) ∧
      (∫ t in Set.Ioi R, ‖f t‖ ^ 2) ≤ C ^ 2 / R := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num only : (-2 : ℝ) < -1) hR).const_mul (C ^ 2)
  have hm : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi R), ‖f t‖ ^ 2 ≤ C ^ 2 * t ^ (-2 : ℝ) := by
    apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
    exact
      Filter.Eventually.of_forall fun t ht ↦ by
        have hp := pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2
        simpa only [div_pow, Real.rpow_neg (hR.trans ht).le, Real.rpow_two, div_eq_mul_inv, mul_pow,
          inv_pow] using hp
  have hj :=
    hi.mono' (hf.norm.pow_const 2).aestronglyMeasurable
      (hm.mono fun t ht ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f t‖)] using ht)
  refine ⟨hj, (MeasureTheory.integral_mono_ae hj hi hm).trans_eq ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num only) hR]
  norm_num only
  rw [Real.rpow_neg_one]
  ring

/-- On either vertical ray above absolute height R ≥ 1, the squared Graham
detector has integral at most (q (‖ρ‖ + 1) V / δ)² / R. The sign parameter
parametrizes both rays with positive integration variable. -/
theorem graham_vertical_square_tail {q U V : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (ρ : ℂ) {a δ R ε : ℝ} (ha : δ ≤ ρ.re + a) (hδ : 0 < δ)
    (hR : 1 ≤ R) (hε : |ε| = 1) :
    let s := fun t : ℝ ↦ (a : ℂ) + (ε * t : ℝ) * Complex.I
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + z))
    let G := fun t ↦ χ.LFunction (ρ + s t) * M (s t) / (s t * (s t + 1))
    MeasureTheory.IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Set.Ioi R) ∧
      (∫ t in Set.Ioi R, ‖G t‖ ^ 2) ≤ ((q : ℝ) * (‖ρ‖ + 1) * V / δ) ^ 2 / R := by
  intro s M G
  have hs : Continuous s := by
    dsimp only [s]; fun_prop
  have hM : Continuous M := (differentiable_graham_mollifier χ U V ρ).continuous
  have hL : Continuous (fun t ↦ χ.LFunction (ρ + s t)) :=
    (χ.differentiable_LFunction hχ).continuous.comp (continuous_const.add hs)
  apply
    square_tail_of_reciprocal
      ((hL.mul (hM.comp hs)).measurable.div (hs.mul (hs.add continuous_const)).measurable)
      (zero_lt_one.trans_le hR)
  intro t ht
  have ht₁ := hR.trans (Set.mem_Ioi.mp ht).le
  have him : |(s t).im| = t := by
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, zero_mul, add_zero, zero_add, abs_mul, hε, one_mul,
      abs_of_nonneg (zero_le_one.trans ht₁)]
  have hre : δ ≤ (ρ + s t).re := by
    simpa only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] using ha
  change ‖G t‖ ≤ _
  simpa only [G, M, him, div_div] using
    graham_smoothed_detector_norm_le hq hχ hU hUV ρ (s t) hδ hre (him.ge.trans' ht₁)

/-- A Graham mollifier on a vertical line is the hybrid polynomial with the
real part absorbed into its coefficients. The complex power splits on positive
indices, giving access to the fixed-modulus mean-square estimate. -/
theorem graham_mollifier_eq_hybrid {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (U V : ℕ)
    (σ t : ℝ) :
    (∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))) =
      hybridDirichletPoly (Finset.Icc 1 V)
        (fun n ↦ (Arithmetic.grahamWeight U V n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * χ n) t := by
  unfold hybridDirichletPoly
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
  have he : -(⟨σ, t⟩ : ℂ) = -(σ : ℂ) + (-(t : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
        mul_zero, mul_one, sub_zero, zero_add, add_zero]
  rw [he, Complex.cpow_add _ _ hz, Complex.cpow_def_of_ne_zero hz (-(t : ℂ) * Complex.I), ←
    Complex.natCast_log]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf

/-- Summing the mollifier's finite-height mean square over every character
of one modulus costs the hybrid length factor times the weighted coefficient
energy. The estimate retains the damping from the real part of the line. -/
theorem graham_mollifier_mean_square {q : ℕ} [NeZero q] (U V : ℕ) (σ T : ℝ) (hT : 1 ≤ T) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 V,
                (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))‖ ^
            2) ≤
      8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
        ∑ n ∈ Finset.Icc 1 V, ‖(Arithmetic.grahamWeight U V n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 := by
  simp only [graham_mollifier_eq_hybrid]
  exact fixed_level_hybrid_le _ (fun n hn ↦ Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hn)) T hT _

/-- On and to the right of the critical line, the mollifier's coefficient
energy costs at most the squared logarithmic width times a harmonic sum.
This removes any power of the cutoff from the energy factor. -/
theorem graham_mollifier_energy_le {U V : ℕ} (hU : 0 < U) (hUV : U ≤ V) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (∑ n ∈ Finset.Icc 1 V, ‖(Arithmetic.grahamWeight U V n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) ≤
      Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V) := by
  have hh := harmonic_le_one_add_log V
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  obtain ⟨hn₁, hnV⟩ := Finset.mem_Icc.mp hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
  have he :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁ : (1 : ℝ) ≤ n)
      (show -σ * 2 ≤ -1 by linarith only [hσ])
  rw [Real.rpow_neg_one] at he
  have hnrm := Complex.norm_cpow_eq_rpow_re_of_pos hp (-(σ : ℂ))
  simp only [Complex.ofReal_natCast, Complex.neg_re, Complex.ofReal_re] at hnrm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnrm, mul_pow, ← Real.rpow_mul_natCast hp.le]
  exact
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (Arithmetic.abs_grahamWeight_le hU hUV hn₁ hnV) 2)
      (by simpa only [Nat.cast_ofNat] using he) (Real.rpow_nonneg hp.le _) (sq_nonneg _)

/-- For σ ≥ 1/2 and T ≥ 1, the finite-height second moment of all Graham
mollifiers at one modulus is bounded by the hybrid length factor times only
logarithmic losses in V and V/U. This is the mollifier factor of the
shifted-line detector estimate. -/
theorem graham_mollifier_hybrid_le {q U V : ℕ} [NeZero q] (hU : 0 < U) (hUV : U ≤ V) {σ T : ℝ}
    (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc 1 V,
                (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))‖ ^
            2) ≤
      8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)) := by
  have ht := zero_le_one.trans hT
  exact
    (graham_mollifier_mean_square U V σ T hT).trans
      (mul_le_mul_of_nonneg_left (graham_mollifier_energy_le hU hUV hσ) (fixed_sieve_nonneg q V ht))

/-- A uniform bound B for L on a selected finite family and height window
transfers the hybrid mollifier estimate to the product, at cost B².
The nonprincipal condition ensures continuity on the entire window. -/
theorem graham_product_hybrid_le {q U V : ℕ} [NeZero q] (hU : 0 < U) (hUV : U ≤ V) {σ T B : ℝ}
    (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1)
    (hB : ∀ χ ∈ S, ∀ t ∈ Set.Icc (-T) T, ‖χ.LFunction ⟨σ, t⟩‖ ≤ B) :
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨σ, t⟩ * M χ t‖ ^ 2) ≤
      B ^ 2 *
        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))) := by
  intro M
  have hab : -T ≤ T := by linarith only [hT]
  have hz : Continuous (fun t : ℝ ↦ (⟨σ, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨σ, t⟩ : ℂ))
  have hm (χ : DirichletCharacter ℂ q) : Continuous (M χ) := by
    have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
    simpa only [Function.comp_def, zero_add, M] using hc
  have hsum (χ) (hχ : χ ∈ S) :
    (∫ t in (-T)..T, ‖χ.LFunction ⟨σ, t⟩ * M χ t‖ ^ 2) ≤ B ^ 2 * ∫ t in (-T)..T, ‖M χ t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hc := (χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz
    apply
      intervalIntegral.integral_mono_on hab (((hc.mul (hm χ)).norm.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul ((hm χ).norm.pow 2)).intervalIntegrable _ _)
    intro t ht
    change ‖χ.LFunction ⟨σ, t⟩ * M χ t‖ ^ 2 ≤ B ^ 2 * ‖M χ t‖ ^ 2
    rw [norm_mul, mul_pow]
    exact
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB χ hχ t ht) 2) (sq_nonneg _)
  apply (Finset.sum_le_sum hsum).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
  apply le_trans _ (graham_mollifier_hybrid_le hU hUV hσ hT (q := q))
  exact
    Finset.sum_le_univ_sum_of_nonneg fun χ ↦
      intervalIntegral.integral_nonneg hab (fun t _ ↦ sq_nonneg _)

/-- For all nonprincipal characters of modulus q > 1, the positive-half-plane
Abel estimate supplies an unconditional product moment on the finite window.
The explicit squared factor records the loss from bounding L pointwise. -/
theorem graham_product_abel_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨σ, t⟩ * M χ t‖ ^ 2) ≤
      (2 * q * (σ + T)) ^ 2 *
        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))) := by
  classical
  apply graham_product_hybrid_le hU hUV hσ hT _ (fun χ hχ ↦ (Finset.mem_erase.mp hχ).1)
  intro χ hχ t ht
  apply (DirichletL.norm_lFunction_le_two_mul hq (Finset.mem_erase.mp hχ).1 (s := ⟨σ, t⟩) hσ).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |σ| + |t| ≤ σ + T
  rw [abs_of_nonneg (by linarith only [hσ] : 0 ≤ σ)]
  exact add_le_add_right (abs_le.mpr ht) σ

/-- On the closed half-plane Re(s) ≥ 1/2 the first M character terms have
norm at most twice the square root of M. Successive square-root differences
majorize the absolute terms, including the first one. -/
private theorem partial_norm_le_two_sqrt {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, χ n * (n : ℂ) ^ (-s)‖ ≤ 2 * Real.sqrt M := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty, norm_zero, le_refl]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
    have hp : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
    have hu :=
      Real.rpow_le_rpow_of_exponent_le
        (by linarith only [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 1) (neg_le_neg hs)
    have hn := Complex.norm_cpow_eq_rpow_re_of_pos hp (-s)
    rw [Complex.neg_re] at hn
    rw [Real.rpow_neg hp.le (1 / 2), ← Real.sqrt_eq_rpow] at hu
    have hterm : ‖χ (n + 1 : ℕ) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ (Real.sqrt (n + 1))⁻¹ := by
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      simpa only [Nat.cast_succ, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.neg_re] using hn.le.trans hu
    have hdiff : (Real.sqrt (n + 1))⁻¹ ≤ 2 * (Real.sqrt (n + 1) - Real.sqrt n) := by
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hp)]
      have hsq := Real.sq_sqrt hp.le
      have hprev := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [hsq, hprev, sq_nonneg (Real.sqrt (n + 1) - Real.sqrt n)]
    simp only [Nat.cast_succ] at hterm ⊢
    exact (norm_add_le _ _).trans (by linarith only [ih, hterm, hdiff])

/-- If M covers the Abel conductor-height factor, the nonprincipal L-value
on or to the right of the critical line is at most 3 sqrt M. The initial
sum costs 2 sqrt M and the Abel remainder costs at most sqrt M. -/
theorem norm_LFunction_le_three_sqrt {q M : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) (hM : 0 < M) (hsize : q * (1 + ‖s‖ / s.re) ≤ (M : ℝ)) :
    ‖χ.LFunction s‖ ≤ 3 * Real.sqrt M := by
  let P := ∑ n ∈ Finset.Icc 1 M, χ n * (n : ℂ) ^ (-s)
  have h := norm_partial_sub_LFunction_le hq hχ (by linarith only [hs]) hM
  have hp := Nat.cast_pos (α := ℝ).mpr hM
  have he := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) (neg_le_neg hs)
  rw [Real.rpow_neg hp.le (1 / 2), ← Real.sqrt_eq_rpow] at he
  have hr : ‖P - χ.LFunction s‖ ≤ Real.sqrt M := by
    apply h.trans
    rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hp.le _)).trans
    apply (mul_le_mul_of_nonneg_left he hp.le).trans
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hp), ← sq, Real.sq_sqrt hp.le]
  have htri := norm_sub_le P (P - χ.LFunction s)
  rw [sub_sub_cancel] at htri
  have hP : ‖P‖ ≤ 2 * Real.sqrt M := partial_norm_le_two_sqrt χ hs M
  linarith only [htri, hr, hP]

/-- At height T choose the integer cutoff just above the largest Abel
conductor-height factor on the window. The L-value costs at most three
square roots of the cutoff, leaving a linear loss in the product moment. -/
theorem graham_product_cutoff_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) :
    let N := ⌈(q : ℝ) * (1 + (σ + T) / σ)⌉₊
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨σ, t⟩ * M χ t‖ ^ 2) ≤
      (3 * Real.sqrt N) ^ 2 *
        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))) := by
  classical
  intro N
  have hp : 0 < σ := by linarith only [hσ]
  have hpos : 0 < (q : ℝ) * (1 + (σ + T) / σ) :=
    fixed_partial_factor_nonneg hq (add_nonneg hp.le (zero_le_one.trans hT)) hp
  apply graham_product_hybrid_le hU hUV hσ hT _ (fun χ hχ ↦ (Finset.mem_erase.mp hχ).1)
  intro χ hχ t ht
  apply norm_LFunction_le_three_sqrt hq (Finset.mem_erase.mp hχ).1 hσ (Nat.ceil_pos.mpr hpos)
  apply le_trans _ (Nat.le_ceil _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hp.le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |σ| + |t| ≤ σ + T
  rw [abs_of_nonneg hp.le]
  exact add_le_add_right (abs_le.mpr ht) σ

/-- For real part in (0,1], truncating at M above the conductor-height
factor bounds the L-value by M^(1-Re s) times a logarithm. In the finite
sum factor out M^(1-Re s) and sum reciprocals; Abel bounds the remainder. -/
theorem norm_LFunction_le_cutoff_power {q M : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hs' : s.re ≤ 1) (hM : 0 < M)
    (hsize : q * (1 + ‖s‖ / s.re) ≤ (M : ℝ)) :
    ‖χ.LFunction s‖ ≤ (M : ℝ) ^ (1 - s.re) * (2 + Real.log M) := by
  let P := ∑ n ∈ Finset.Icc 1 M, χ n * (n : ℂ) ^ (-s)
  have hp := Nat.cast_pos (α := ℝ).mpr hM
  have hh := harmonic_le_one_add_log M
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hP : ‖P‖ ≤ (M : ℝ) ^ (1 - s.re) * (1 + Real.log M) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨hn₁, hnM⟩ := Finset.mem_Icc.mp hn
    have hn₀ := Nat.cast_pos (α := ℝ).mpr hn₁
    have hnrm := Complex.norm_cpow_eq_rpow_re_of_pos hn₀ (-s)
    simp only [Complex.ofReal_natCast, Complex.neg_re] at hnrm
    rw [norm_mul, hnrm]
    apply (mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _) (χ.norm_le_one _)).trans
    rw [← div_eq_mul_inv, le_div_iff₀ hn₀]
    have he : (n : ℝ) ^ (-s.re) * n = (n : ℝ) ^ (1 - s.re) := by
      rw [sub_eq_add_neg, Real.rpow_add hn₀, Real.rpow_one, mul_comm]
    rw [he]
    exact Real.rpow_le_rpow hn₀.le (Nat.cast_le.mpr hnM) (sub_nonneg.mpr hs')
  have hr : ‖P - χ.LFunction s‖ ≤ (M : ℝ) ^ (1 - s.re) := by
    apply (norm_partial_sub_LFunction_le hq hχ hs hM).trans
    rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hp.le _)).trans_eq
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  have htri := norm_sub_le P (P - χ.LFunction s)
  rw [sub_sub_cancel] at htri
  linarith only [htri, hP, hr]

/-- For real parts between one half and one, the Abel cutoff costs only
N^(2(1-σ)) times a squared logarithm in the product moment. -/
theorem graham_product_power_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 1) (hT : 1 ≤ T) :
    let N := ⌈(q : ℝ) * (1 + (σ + T) / σ)⌉₊
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨σ, t⟩ * M χ t‖ ^ 2) ≤
      ((N : ℝ) ^ (1 - σ) * (2 + Real.log N)) ^ 2 *
        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))) := by
  classical
  intro N
  have hp : 0 < σ := by linarith only [hσ]
  have hpos : 0 < (q : ℝ) * (1 + (σ + T) / σ) :=
    fixed_partial_factor_nonneg hq (add_nonneg hp.le (zero_le_one.trans hT)) hp
  apply graham_product_hybrid_le hU hUV hσ hT _ (fun χ hχ ↦ (Finset.mem_erase.mp hχ).1)
  intro χ hχ t ht
  apply norm_LFunction_le_cutoff_power hq (Finset.mem_erase.mp hχ).1 hp hσ' (Nat.ceil_pos.mpr hpos)
  apply le_trans _ (Nat.le_ceil _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hp.le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |σ| + |t| ≤ σ + T
  rw [abs_of_nonneg hp.le]
  exact add_le_add_right (abs_le.mpr ht) σ

/-- Below real part one the decreasing power is integrable at zero.
Comparison with its integral controls the full finite prefix without a logarithm. -/
private theorem prefix_rpow_le_integral (M : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hr : -1 < -σ := neg_lt_neg hσ'
  have ha : AntitoneOn (fun x : ℝ ↦ x ^ (-σ)) (Set.Ioc 0 (0 + (M : ℝ))) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos hx.1 hxy (neg_nonpos.mpr hσ)
  have hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg (α := ℝ) M)).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  have h := ha.sum_le_integral_of_integrableOn (by simpa only [zero_add] using hi)
  simp only [zero_add, integral_rpow (Or.inl hr), neg_add_eq_sub,
    Real.zero_rpow (sub_pos.mpr hσ').ne', sub_zero] at h
  have he := Finset.sum_Ico_add (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) 0 M 1
  simp only [Nat.Ico_zero_eq_range, zero_add, Finset.Ico_add_one_right_eq_Icc, Nat.add_comm 1] at he
  exact he ▸ h

/-- For 0 < Re(s) < 1 and a cutoff above the Abel conductor-height factor,
integrating the finite power sum removes the logarithmic loss. -/
theorem norm_LFunction_le_cutoff_strip {q M : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (hM : 0 < M)
    (hsize : q * (1 + ‖s‖ / s.re) ≤ (M : ℝ)) :
    ‖χ.LFunction s‖ ≤ (M : ℝ) ^ (1 - s.re) * (1 + (1 - s.re)⁻¹) := by
  let P := ∑ n ∈ Finset.Icc 1 M, χ n * (n : ℂ) ^ (-s)
  have hp := Nat.cast_pos (α := ℝ).mpr hM
  have hP : ‖P‖ ≤ (M : ℝ) ^ (1 - s.re) / (1 - s.re) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (prefix_rpow_le_integral M hs.le hs')
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn₀ := Nat.cast_pos (α := ℝ).mpr (Finset.mem_Icc.mp hn).1
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    simpa only [Complex.ofReal_natCast, Complex.neg_re] using
      (Complex.norm_cpow_eq_rpow_re_of_pos hn₀ (-s)).le
  have hr : ‖P - χ.LFunction s‖ ≤ (M : ℝ) ^ (1 - s.re) := by
    apply (norm_partial_sub_LFunction_le hq hχ hs hM).trans
    rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hp.le _)).trans_eq
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  have htri := norm_sub_le P (P - χ.LFunction s)
  rw [sub_sub_cancel] at htri
  rw [div_eq_mul_inv] at hP
  linarith only [htri, hP, hr]

/-- On a fixed line below one, the L-factor contributes N^(2(1-σ))
to the hybrid moment, with a constant depending only on the real part. -/
theorem graham_product_strip_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hσ' : σ < 1) (hT : 1 ≤ T) :
    let N := ⌈(q : ℝ) * (1 + (σ + T) / σ)⌉₊
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨σ, t⟩ * M χ t‖ ^ 2) ≤
      ((N : ℝ) ^ (1 - σ) * (1 + (1 - σ)⁻¹)) ^ 2 *
        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))) := by
  classical
  intro N
  have hp : 0 < σ := by linarith only [hσ]
  have hpos : 0 < (q : ℝ) * (1 + (σ + T) / σ) :=
    fixed_partial_factor_nonneg hq (add_nonneg hp.le (zero_le_one.trans hT)) hp
  apply graham_product_hybrid_le hU hUV hσ hT _ (fun χ hχ ↦ (Finset.mem_erase.mp hχ).1)
  intro χ hχ t ht
  apply norm_LFunction_le_cutoff_strip hq (Finset.mem_erase.mp hχ).1 hp hσ' (Nat.ceil_pos.mpr hpos)
  apply le_trans _ (Nat.le_ceil _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hp.le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |σ| + |t| ≤ σ + T
  rw [abs_of_nonneg hp.le]
  exact add_le_add_right (abs_le.mpr ht) σ

/-- If each selected zero contributes a threshold of local integral energy,
its multiplicity is paid for by the full finite-height integral. Jensen's
bound on quarter-window multiplicity accounts for overlapping windows. -/
theorem zero_window_energy_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset (DirichletCharacter ℂ q))
    (hS : ∀ χ ∈ S, χ ≠ 1) (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r D : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hT : 0 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0)
    (f : DirichletCharacter ℂ q → ℝ → ℝ) (hf : ∀ χ ∈ S, Continuous (f χ))
    (hp : ∀ χ ∈ S, ∀ t, 0 ≤ f χ t)
    (hd : ∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ∫ t in (ρ.im - r)..(ρ.im + r), f χ t) :
    (∑ χ ∈ S, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) * D ≤
      (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)) *
        ∑ χ ∈ S, ∫ t in (-T)..T, f χ t := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.sum_mul]
  apply
    le_trans _
      (weighted_window_integrals_le (Z χ) Complex.im
        (fun ρ ↦ (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) hr hT
        (fun _ _ ↦ Nat.cast_nonneg _) (fun ρ hρ ↦ (hZ χ hχ ρ hρ).2.2.1)
        (quarter_window_order_le hq (hS χ hχ) (Z χ) hlo hhi hr.le hr' (hZ χ hχ)) (f χ) (hf χ hχ)
        (hp χ hχ))
  exact Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hd χ hχ ρ hρ) (Nat.cast_nonneg _)

/-- On a common integration line a in [1/2,1), any family of zeros detected
by local product energy has total multiplicity bounded by the strip moment
times the explicit Jensen overlap. The integration line and zero threshold
are independent, allowing the contour to pass to the left of the zeros. -/
theorem graham_window_order_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {a σ T r D : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ∫ t in (ρ.im - r)..(ρ.im + r), f χ t) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) * D ≤
        B *
          ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
            (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
              (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)))) := by
  classical
  intro S M f N B hZ hd
  have hS (χ) (hχ : χ ∈ S) : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hf (χ) (hχ : χ ∈ S) : Continuous (f χ) := by
    have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
    have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
    exact ((((χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz).mul hm).norm.pow 2)
  apply
    (zero_window_energy_le hq S hS Z hlo hhi (zero_le_one.trans hT) hr hr' hZ f hf
        (fun _ _ _ ↦ sq_nonneg _) hd).trans
  apply mul_le_mul_of_nonneg_left (graham_product_strip_le (q := q) hq hU hUV ha ha' hT)
  apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
  linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]

/-- On a vertical line a with shifted real part at least one half, a cutoff
linear in absolute height bounds the L-value by a constant times its square
root. The constant is uniform on both rays beyond unit height. -/
private theorem shifted_L_sqrt_height {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (ρ : ℂ) (a t : ℝ) (ha : 1 / 2 ≤ ρ.re + a) (ht : 1 ≤ |t|) :
    let K := (q : ℝ) * (1 + 2 * (‖ρ‖ + |a| + 1)) + 1
    ‖χ.LFunction (ρ + ⟨a, t⟩)‖ ≤ 3 * Real.sqrt K * Real.sqrt |t| := by
  intro K
  let z := ρ + (⟨a, t⟩ : ℂ)
  have hz : 1 / 2 ≤ z.re := ha
  have hp : 0 < z.re := by linarith only [hz]
  have hn : ‖z‖ ≤ ‖ρ‖ + (|a| + |t|) :=
    (norm_add_le _ _).trans (add_le_add_right (Complex.norm_le_abs_re_add_abs_im _) _)
  have hdiv : ‖z‖ / z.re ≤ 2 * ‖z‖ :=
    (div_le_iff₀ hp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hz (norm_nonneg z)])
  let A := (q : ℝ) * (1 + ‖z‖ / z.re)
  have hA : 0 < A := by exact fixed_partial_factor_nonneg hq (norm_nonneg z) hp
  have hsize : (⌈A⌉₊ : ℝ) ≤ K * |t| := by
    apply (Nat.ceil_lt_add_one hA.le).le.trans
    have hb : 1 + ‖z‖ / z.re ≤ (1 + 2 * (‖ρ‖ + |a| + 1)) * |t| := by
      nlinarith only [hn, hdiv, ht, mul_le_mul_of_nonneg_left ht (norm_nonneg ρ),
        mul_le_mul_of_nonneg_left ht (abs_nonneg a)]
    dsimp only [A, K]
    nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg q), ht]
  apply (norm_LFunction_le_three_sqrt hq hχ hz (Nat.ceil_pos.mpr hA) (Nat.le_ceil A)).trans
  rw [mul_assoc, ←
    Real.sqrt_mul
      (by
        exact
          add_nonneg
            (mul_nonneg (Nat.cast_nonneg _)
              (add_nonneg zero_le_one
                (mul_nonneg zero_le_two
                  (add_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)) zero_le_one))))
            zero_le_one)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsize) (by norm_num only)

/-- The actual mollified detector on either shifted ray has an integrable
absolute majorant of order t^(-3 / 2). Both kernel factors have modulus at least
t, whereas the L-value costs only sqrt t on the shifted half-plane. -/
theorem graham_detector_ray_decay {q U V : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (ρ : ℂ) (a t : ℝ) (ha : 1 / 2 ≤ ρ.re + a)
    (ht : 1 ≤ |t|) :
    let s : ℂ := ⟨a, t⟩
    let K := (q : ℝ) * (1 + 2 * (‖ρ‖ + |a| + 1)) + 1
    ‖χ.LFunction (ρ + s) *
            (∑ d ∈ Finset.Icc 1 V,
              (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + s))) /
          (s * (s + 1))‖ ≤
      (3 * Real.sqrt K * V) * |t| ^ (-(3 / 2) : ℝ) := by
  intro s K
  have hp := zero_lt_one.trans_le ht
  have h₁ : |t| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h₂ : |t| ≤ ‖s + 1‖ := by
    simpa only [s, Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (s + 1)
  have hz : 0 ≤ (ρ + s).re := by
    change 0 ≤ ρ.re + a; linarith only [ha]
  have h :=
    mul_le_mul (shifted_L_sqrt_height hq hχ ρ a t ha ht) (graham_mollifier_norm_le χ hU hUV _ hz)
      (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [norm_div, norm_mul, norm_mul]
  apply
    (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_pos hp hp)
        (mul_le_mul h₁ h₂ hp.le (norm_nonneg _))).trans
  apply (div_le_div_of_nonneg_right h (mul_nonneg hp.le hp.le)).trans_eq
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have he : |t| ^ (1 / 2 : ℝ) / (|t| * |t|) = |t| ^ (-(3 / 2) : ℝ) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_sub hp]
    norm_num only
  change 3 * K ^ (1 / 2 : ℝ) * |t| ^ (1 / 2 : ℝ) * V / (|t| * |t|) = _
  rw [← he]
  ring

/-- Beyond R ≥ 1 on either vertical ray, the mollified integrand is absolutely
integrable. Its L1 tail is bounded by the integral of the explicit power
majorant, so the contour remainder decreases as R^(-1/2). -/
theorem graham_detector_ray_tail {q U V : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (ρ : ℂ) (a ε R : ℝ) (ha : 1 / 2 ≤ ρ.re + a)
    (hε : |ε| = 1) (hR : 1 ≤ R) :
    let s := fun t : ℝ ↦ (⟨a, ε * t⟩ : ℂ)
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + z))
    let G := fun t ↦ χ.LFunction (ρ + s t) * M (s t) / (s t * (s t + 1))
    let K := (q : ℝ) * (1 + 2 * (‖ρ‖ + |a| + 1)) + 1
    MeasureTheory.IntegrableOn G (Set.Ioi R) ∧
      (∫ t in Set.Ioi R, ‖G t‖) ≤ 6 * Real.sqrt K * V * R ^ (-(1 / 2) : ℝ) := by
  intro s M G K
  have hp := zero_lt_one.trans_le hR
  have hs : Continuous s := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (ε * t : ℝ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (s t))
  have hm : Continuous M := (differentiable_graham_mollifier χ U V ρ).continuous
  have hl : Continuous (fun t ↦ χ.LFunction (ρ + s t)) :=
    (χ.differentiable_LFunction hχ).continuous.comp (continuous_const.add hs)
  have hi :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num only : (-(3 / 2) : ℝ) < -1) hp).const_mul
      (3 * Real.sqrt K * V)
  have hb :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi R),
      ‖G t‖ ≤ 3 * Real.sqrt K * V * t ^ (-(3 / 2) : ℝ) := by
    apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
    apply Filter.Eventually.of_forall
    intro t ht
    have he : |ε * t| = t := by rw [abs_mul, hε, one_mul, abs_of_pos (hp.trans ht)]
    simpa only [he] using
      graham_detector_ray_decay hq hχ hU hUV ρ a (ε * t) ha (he.ge.trans' (hR.trans ht.le))
  have hg : Measurable G :=
    (hl.mul (hm.comp hs)).measurable.div (hs.mul (hs.add continuous_const)).measurable
  have hj : MeasureTheory.IntegrableOn G (Set.Ioi R) := hi.mono' hg.aestronglyMeasurable hb
  refine ⟨hj, (MeasureTheory.integral_mono_ae hj.norm hi hb).trans_eq ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num only) hp]
  norm_num only
  ring

/-- For the shifted Graham divisor coefficients, absolute convergence holds
on every right line with Re(ρ)+c > 1. The absolute mass of all mollifier
coefficients uniformly bounds every divisor subsum. -/
private theorem summable_graham_shift {q U V : ℕ} (χ : DirichletCharacter ℂ q) (hU : 0 < U)
    (hUV : U ≤ V) (ρ : ℂ) {c : ℝ} (hc : 1 < ρ.re + c) :
    LSeriesSummable
      (fun n : ℕ ↦
        ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ))
      (c : ℂ) := by
  apply
    LSeriesSummable_of_le_const_mul_rpow (x := 1 - ρ.re)
      (by
        rw [Complex.ofReal_re]; linarith only [hc])
  refine ⟨(V : ℝ), fun n hn ↦ ?_⟩
  have hp := Nat.pos_of_ne_zero hn
  have hsum : |∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d| ≤ (V : ℝ) := by
    rw [Arithmetic.graham_sum_eq_filtered hUV hp]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (Arithmetic.graham_abs_mass_le hU hUV)
    exact
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)
  have hnrm := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr hp) (-ρ)
  simp only [Complex.ofReal_natCast, Complex.neg_re] at hnrm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnrm, sub_sub_cancel_left]
  exact
    mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans hsum)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- On an absolutely convergent right line the full linear Graham detector
is one normalized vertical integral. The cutoff scale appears as X^z, and
the series coefficients already contain the complex shift ρ. -/
theorem graham_linear_sum_integral {q U V X : ℕ} (χ : DirichletCharacter ℂ q) (hU : 0 < U)
    (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ) {c : ℝ} (hc : 0 < c) (hline : 1 < ρ.re + c) :
    let a := fun n : ℕ ↦
      ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    (∑ n ∈ Finset.Icc 1 X, a n * ((1 - (n : ℝ) / X : ℝ) : ℂ)) =
      (2 * Real.pi : ℝ)⁻¹ •
        ∫ t : ℝ,
          let z := (c : ℂ) + t * Complex.I
          LSeries a z * (X : ℂ) ^ z / (z * (z + 1)) := by
  intro a
  have h₀ : a 0 = 0 := by
    simp only [a, Nat.divisors_zero, Finset.sum_empty, Complex.ofReal_zero, zero_mul]
  have hx := Nat.cast_pos (α := ℝ).mpr hX
  have h :=
    General.mellinWeightOne_tsum_eq_integral_LSeries a h₀ hx hc
      (summable_graham_shift χ hU hUV ρ hline)
  rw [General.mellinWeightOne_tsum_eq_reciprocalWeightedSum a h₀ hx] at h
  have he : Finset.Ioc 0 X = Finset.Icc 1 X := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc, Nat.lt_iff_add_one_le]
  simpa only [General.reciprocalWeightedSum, Nat.floor_natCast, Complex.ofReal_natCast, he] using h

/-- Positive-index partial sums of an absolutely convergent L-series tend
to its value. Removing index zero uses the defining zero L-series term. -/
private theorem tendsto_LSeries_prefix (a : ℕ → ℂ) {s : ℂ} (hs : LSeriesSummable a s) :
    Filter.Tendsto (fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, a n * (n : ℂ) ^ (-s)) Filter.atTop
      (nhds (LSeries a s)) := by
  have h := hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  apply h.congr
  intro X
  change ∑ n ∈ Finset.range (X + 1), LSeries.term a s n = _
  rw [Nat.range_succ_eq_Icc_zero]
  have he : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Nat.zero_le, true_and]
    exact
      ⟨fun hn ↦ (Nat.eq_zero_or_pos n).imp_right (fun hp ↦ ⟨hp, hn⟩), fun hn ↦
        hn.elim (fun e ↦ e ▸ Nat.zero_le X) And.right⟩
  rw [he, Finset.sum_insert (fun h₀ ↦ Nat.not_succ_le_zero 0 (Finset.mem_Icc.mp h₀).1),
    LSeries.term_zero, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1), Complex.cpow_neg,
    div_eq_mul_inv]

/-- On the right of absolute convergence the shifted Graham divisor series
factors as the character L-function times the finite shifted mollifier.
Take the limit of the exact triangular finite convolution. -/
theorem graham_LSeries_factor {q U V : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hU : 0 < U)
    (hUV : U ≤ V) (ρ z : ℂ) (hs : 1 < (ρ + z).re) :
    let a := fun n : ℕ ↦
      ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    LSeries a z =
      χ.LFunction (ρ + z) *
        ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + z)) := by
  intro a
  let b := fun d : ℕ ↦ (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + z))
  have hχ := tendsto_LSeries_prefix _ (χ.LSeriesSummable_of_one_lt_re hs)
  rw [← χ.LFunction_eq_LSeries hs] at hχ
  have hleft :=
    tendsto_finsetSum (Finset.Icc 1 V)
      (fun d hd ↦
        (hχ.comp (Nat.tendsto_div_const_atTop (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1))).const_mul
          (b d))
  have hright :=
    tendsto_LSeries_prefix a (s := z)
      (LSeriesSummable.of_re_le_re (s := (z.re : ℂ)) le_rfl (summable_graham_shift χ hU hUV ρ hs))
  rw [mul_comm, Finset.sum_mul]
  apply tendsto_nhds_unique hright (hleft.congr _)
  intro X
  change (∑ d ∈ Finset.Icc 1 V, b d * ∑ n ∈ Finset.Icc 1 (X / d), χ n * (n : ℂ) ^ (-(ρ + z))) = _
  rw [show (∑ d ∈ Finset.Icc 1 V, b d * ∑ n ∈ Finset.Icc 1 (X / d), χ n * (n : ℂ) ^ (-(ρ + z))) = _
      from graham_partial_eq_dirichlet χ hUV X (ρ + z)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  dsimp only [a]
  rw [neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1))]
  ring

/-- The full smoothed detector is a single contour integral of the
factorized L-function and Graham mollifier on the right line. This is the
arithmetic starting value for shifting the scaled detector through a zero. -/
theorem graham_product_perron {q U V X : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hU : 0 < U)
    (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ) {c : ℝ} (hc : 0 < c) (hline : 1 < ρ.re + c) :
    (∑ n ∈ Finset.Icc 1 X,
        ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ) *
          ((1 - (n : ℝ) / X : ℝ) : ℂ)) =
      (2 * Real.pi : ℝ)⁻¹ •
        ∫ t : ℝ,
          let z := (c : ℂ) + t * Complex.I
          χ.LFunction (ρ + z) *
              (∑ d ∈ Finset.Icc 1 V,
                (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + z))) *
              (X : ℂ) ^ z /
            (z * (z + 1)) := by
  apply (graham_linear_sum_integral χ hU hUV hX ρ hc hline).trans
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have hr : 1 < (ρ + ((c : ℂ) + t * Complex.I)).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] using hline
  dsimp only
  rw [graham_LSeries_factor χ hU hUV ρ _ hr]

/-- The scaled integrand of the Graham Perron formula at shift ρ.
The power X^s carries the cutoff through contour shifts, while the two
denominator factors implement linear smoothing. -/
noncomputable def grahamPerronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (U V X : ℕ)
    (ρ s : ℂ) : ℂ :=
  χ.LFunction (ρ + s) *
      (∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + s))) *
      (X : ℂ) ^ s /
    (s * (s + 1))

/-- At a nonprincipal L-zero, the scaled Perron integrand has zero integral
around any rectangle crossing the origin to the right of minus one.
The scale factor is entire for positive X. -/
theorem graham_perron_rectangle {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (U V X : ℕ) (hX : 0 < X) (z w : ℂ) (hz : -1 < z.re) (hl : z.re < 0)
    (hr : 0 < w.re) (hb : z.im < 0) (ht : 0 < w.im) :
    let G := grahamPerronIntegrand χ U V X ρ
    (∫ x : ℝ in z.re..w.re, G (x + z.im * Complex.I)) -
            (∫ x : ℝ in z.re..w.re, G (x + w.im * Complex.I)) +
          Complex.I • (∫ y : ℝ in z.im..w.im, G (w.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in z.im..w.im, G (z.re + y * Complex.I)) =
      0 := by
  have hd :=
    (differentiable_graham_mollifier χ U V ρ).mul
      (differentiable_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hX.ne' : (X : ℂ) ≠ 0)))
  simpa only [grahamPerronIntegrand, Pi.mul_apply, id_eq, mul_assoc] using
    smoothed_detector_rectangle χ hχ hρ _ hd z w hz hl hr hb ht

/-- The scaled horizontal integral is bounded by X^b times the unscaled
pointwise majorant times the width, uniformly at either sign of the height.
This yields vanishing horizontal edges for every fixed scale. -/
theorem graham_perron_horizontal_le {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ)
    {a b t δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (ha : δ ≤ ρ.re + a) (ht : 1 ≤ |t|) :
    ‖∫ x : ℝ in a..b, grahamPerronIntegrand χ U V X ρ (x + t * Complex.I)‖ ≤
      ((q : ℝ) * (‖ρ‖ + 1) * V / (δ * |t|) * (X : ℝ) ^ b) * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  let s : ℂ := x + t * Complex.I
  have hre : s.re = x := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have him : s.im = t := by
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  have hline : δ ≤ (ρ + s).re := by
    rw [Complex.add_re, hre]; exact ha.trans (add_le_add_right hx.1.le ρ.re)
  have hg := graham_smoothed_detector_norm_le hq hχ hU hUV ρ s hδ hline (him ▸ ht)
  have hpow := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr hX) s
  simp only [Complex.ofReal_natCast, hre] at hpow
  rw [him] at hg
  change ‖grahamPerronIntegrand χ U V X ρ s‖ ≤ _
  rw [grahamPerronIntegrand, mul_div_right_comm, norm_mul, hpow]
  exact
    mul_le_mul hg (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) hx.2)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (div_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (norm_nonneg _) zero_le_one))
          (Nat.cast_nonneg _))
        (mul_nonneg hδ.le (abs_nonneg _)))

/-- Moving the scaled detector from b to a across a zero at finite height
R costs at most the sum of the two horizontal bounds. The discrepancy
between the two truncated vertical integrals therefore decays as 1/R. -/
theorem graham_perron_shift_error {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X)
    {a b R δ : ℝ} (ha : -1 < a) (ha' : a < 0) (hb : 0 < b) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hline : δ ≤ ρ.re + a) :
    let G := grahamPerronIntegrand χ U V X ρ
    ‖(∫ y : ℝ in (-R)..R, G (b + y * Complex.I)) - (∫ y : ℝ in (-R)..R, G (a + y * Complex.I))‖ ≤
      2 * (((q : ℝ) * (‖ρ‖ + 1) * V / (δ * R) * (X : ℝ) ^ b) * |b - a|) := by
  intro G
  have hp := zero_lt_one.trans_le hR
  have hrect :=
    graham_perron_rectangle χ hχ hρ U V X hX ⟨a, -R⟩ ⟨b, R⟩ ha ha' hb (neg_lt_zero.mpr hp) hp
  let H := fun t : ℝ ↦ ∫ x : ℝ in a..b, G (x + t * Complex.I)
  let J := fun x : ℝ ↦ ∫ y : ℝ in (-R)..R, G (x + y * Complex.I)
  change H (-R) - H R + Complex.I • J b - Complex.I • J a = 0 at hrect
  have he : Complex.I • (J b - J a) = H R - H (-R) := by
    rw [smul_sub]; linear_combination hrect
  have hn := congrArg norm he
  rw [norm_smul, Complex.norm_I, one_mul] at hn
  have hh (t : ℝ) (ht : |t| = R) :=
    graham_perron_horizontal_le (X := X) hq hχ hU hUV hX ρ (ha'.le.trans hb.le) hδ hline
      (ht.ge.trans' hR)
  have htop := hh R (abs_of_pos hp)
  have hbot := hh (-R) ((abs_neg R).trans (abs_of_pos hp))
  simp only [abs_neg, abs_of_pos hp] at htop hbot
  change ‖J b - J a‖ ≤ _
  rw [hn]
  exact (norm_sub_le _ _).trans (by linarith only [htop, hbot])

/-- For integrable vertical restrictions, the finite rectangle discrepancy
tends to zero, giving equality of the full scaled Perron integrals. -/
theorem graham_perron_shift {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) {a b : ℝ}
    (ha : -1 < a) (ha' : a < 0) (hb : 0 < b) (hline : 0 < ρ.re + a) :
    let G := grahamPerronIntegrand χ U V X ρ
    let F := fun (x y : ℝ) ↦ G (x + y * Complex.I)
    MeasureTheory.Integrable (F a) →
      MeasureTheory.Integrable (F b) → (∫ y : ℝ, F b y) = ∫ y : ℝ, F a y := by
  intro G F hia hib
  let J := fun (x R : ℝ) ↦ ∫ y in (-R)..R, F x y
  have hi (x : ℝ) (h : MeasureTheory.Integrable (F x)) :
    Filter.Tendsto (J x) Filter.atTop (nhds (∫ y, F x y)) :=
    MeasureTheory.intervalIntegral_tendsto_integral h Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id
  let C := 2 * ((q : ℝ) * (‖ρ‖ + 1) * V / (ρ.re + a) * (X : ℝ) ^ b * |b - a|)
  have hbound : ∀ᶠ R : ℝ in Filter.atTop, ‖J b R - J a R‖ ≤ C / R := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    apply (graham_perron_shift_error hq hχ hρ hU hUV hX ha ha' hb hR hline le_rfl).trans_eq
    dsimp only [C]
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  have hzero :=
    le_of_tendsto_of_tendsto ((hi b hib).sub (hi a hia)).norm
      ((tendsto_const_nhds (x := C)).div_atTop Filter.tendsto_id) hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- Absolute convergence of the shifted coefficients on the right contour
makes the scaled product integrable there. Factorization identifies its
restriction pointwise with the integrable reciprocal Mellin integrand. -/
theorem integrable_graham_perron_right {q U V X : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ) {b : ℝ} (hb : 0 < b) (hright : 1 < ρ.re + b) :
    MeasureTheory.Integrable (fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (b + y * Complex.I)) := by
  let a := fun n : ℕ ↦
    ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
  have h₀ : a 0 = 0 := by
    simp only [a, Nat.divisors_zero, Finset.sum_empty, Complex.ofReal_zero, zero_mul]
  apply
    (General.integrable_reciprocalMellin_LSeries a h₀ (Nat.cast_pos.mpr hX) hb
        (summable_graham_shift χ hU hUV ρ hright)).congr
  apply Filter.Eventually.of_forall
  intro t
  have hr : 1 < (ρ + ((b : ℂ) + t * Complex.I)).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] using hright
  simp only [a, grahamPerronIntegrand, graham_LSeries_factor χ hU hUV ρ _ hr,
    Complex.ofReal_natCast]

/-- At a zero of a nonprincipal character the finite linearly smoothed sum
can be evaluated on a negative contour. The right contour supplies Perron
inversion; right-line integrability follows from absolute convergence. -/
theorem graham_perron_left {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) {a b : ℝ}
    (ha : -1 < a) (ha' : a < 0) (hb : 0 < b) (hline : 0 < ρ.re + a) (hright : 1 < ρ.re + b) :
    let G := grahamPerronIntegrand χ U V X ρ
    let F := fun (x y : ℝ) ↦ G (x + y * Complex.I)
    MeasureTheory.Integrable (F a) →
      (∑ n ∈ Finset.Icc 1 X,
          ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ) *
            ((1 - (n : ℝ) / X : ℝ) : ℂ)) =
        (2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, F a y := by
  intro G F hia
  have hib := integrable_graham_perron_right χ hU hUV hX ρ hb hright
  apply (graham_product_perron χ hU hUV hX ρ hb hright).trans
  exact
    congrArg ((2 * Real.pi : ℝ)⁻¹ • ·)
      (graham_perron_shift hq hχ hρ hU hUV hX ha ha' hb hline hia hib)

/-- On a vertical line strictly between the two kernel poles, the scaled
Perron integrand is integrable when the shifted real part is at least 1/2.
The compact middle is continuous, and the two tails are absolutely integrable.
The scale has constant modulus along the line. -/
theorem integrable_graham_perron_left {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ)
    {a : ℝ} (ha : -1 < a) (ha' : a < 0) (hl : 1 / 2 ≤ ρ.re + a) :
    MeasureTheory.Integrable (fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)) := by
  let s := fun t : ℝ ↦ (⟨a, t⟩ : ℂ)
  let M := fun z : ℂ ↦
    ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + z))
  let F := fun t ↦ χ.LFunction (ρ + s t) * M (s t) / (s t * (s t + 1))
  have hs : Continuous s := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (s t))
  have hm : Continuous M := (differentiable_graham_mollifier χ U V ρ).continuous
  have hc : Continuous F := by
    apply
      (((χ.differentiable_LFunction hχ).continuous.comp (continuous_const.add hs)).mul
            (hm.comp hs)).div
        (hs.mul (hs.add continuous_const))
    intro t
    apply mul_ne_zero (fun e ↦ ha'.ne (congrArg Complex.re e))
    intro e
    have he := congrArg Complex.re e
    change a + 1 = 0 at he
    linarith only [he, ha]
  have hr : MeasureTheory.IntegrableOn F (Set.Ioi 1) := by
    simpa only [one_mul, s, F, M] using
      (graham_detector_ray_tail hq hχ hU hUV ρ a 1 1 hl abs_one le_rfl).1
  have hn : MeasureTheory.IntegrableOn (fun t ↦ F (-t)) (Set.Ioi (-(-1 : ℝ))) := by
    simpa only [neg_neg, neg_one_mul, s, F, M] using
      (graham_detector_ray_tail hq hχ hU hUV ρ a (-1) 1 hl (by norm_num only) le_rfl).1
  have hleft : MeasureTheory.IntegrableOn F (Set.Iio (-1)) := by
    simpa only [neg_neg] using hn.comp_neg_Iio
  have hcov : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact
      (lt_or_ge t (-1)).elim (fun h ↦ Or.inl (Or.inl h))
        (fun h ↦ (le_or_gt t 1).elim (fun h' ↦ Or.inl (Or.inr ⟨h, h'⟩)) Or.inr)
  have hi := (hleft.union (hc.integrableOn_Icc (a := -1) (b := 1))).union hr
  rw [hcov, MeasureTheory.integrableOn_univ] at hi
  have hx : Continuous (fun t ↦ (X : ℂ) ^ s t) :=
    hs.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hX.ne'))
  have hbound (t : ℝ) : ‖(X : ℂ) ^ s t‖ ≤ (X : ℝ) ^ a := by
    simpa only [Complex.ofReal_natCast] using
      (Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr hX) (s t)).le
  apply (hi.mul_bdd hx.aestronglyMeasurable (Filter.Eventually.of_forall hbound)).congr
  apply Filter.Eventually.of_forall
  intro t
  have he := Complex.re_add_im (s t)
  change (a : ℂ) + t * Complex.I = s t at he
  simp only [he, grahamPerronIntegrand, F, M, mul_div_right_comm]

/-- At a nonprincipal zero the full smoothed Graham sum equals its normalized
left-line integral as soon as the shifted line reaches the critical line.
Both absolute integrability conditions follow from the proved ray bounds and
right-line convergence. -/
theorem graham_perron_at_zero {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) {a : ℝ}
    (ha : -1 < a) (ha' : a < 0) (hl : 1 / 2 ≤ ρ.re + a) :
    (∑ n ∈ Finset.Icc 1 X,
        ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ) *
          ((1 - (n : ℝ) / X : ℝ) : ℂ)) =
      (2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (a + y * Complex.I) := by
  exact
    graham_perron_left (b := 2) hq hχ hρ hU hUV hX ha ha' (by norm_num only) (by linarith only [hl])
      (by linarith only [hl, ha']) (integrable_graham_perron_left hq hχ hU hUV hX ρ ha ha' hl)

/-- Every nonprincipal zero above the shifted critical line is detected either
by the left contour or by a finite polynomial supported above U. The common
threshold is half the smoothed unit coefficient, with no truncation budget. -/
theorem graham_contour_or_tail {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hU : 0 < U) (hUV : U ≤ V) (hUX : U ≤ X) {a : ℝ}
    (ha : -1 < a) (ha' : a < 0) (hl : 1 / 2 ≤ ρ.re + a) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)‖ ∨
      D ≤
        ‖∑ n ∈ Finset.Ioc U X,
            ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ) *
              ((1 - (n : ℝ) / X : ℝ) : ℂ)‖ := by
  rw [← graham_perron_at_zero hq hχ hρ hU hUV (hU.trans_le hUX) ha ha' hl]
  simpa only [mul_assoc] using graham_linear_detector_or χ hU hUV hUX ρ

/-- A zero detected by linear smoothing contributes either a scaled Perron
integral or a common-line dyadic polynomial. In the polynomial alternative
the coefficients depend only on the cutoffs and the character. -/
theorem graham_contour_or_dyadic {q U V X k : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hU : 0 < U)
    (hUV : U ≤ V) (hUX : U ≤ X) {a σ : ℝ} (hσ : σ ≤ ρ.re) (ha : -1 < a) (ha' : a < 0)
    (hl : 1 / 2 ≤ ρ.re + a) (hk : X + 1 ≤ 2 ^ k) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let c := fun n : ℕ ↦
      ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d : ℝ) : ℂ) * χ n *
        ((1 - (n : ℝ) / X : ℝ) : ℂ)
    D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)‖ ∨
      ∃ l ≤ k,
        ∃ b : ℕ,
          2 ^ l ∣ b ∧
            b + 2 ^ l ≤ 2 ^ k ∧
            D ≤
              ((k : ℝ) + 1) *
                ‖∑ n ∈ (Finset.Ico b (b + 2 ^ l)).filter (fun n ↦ U < n ∧ n ≤ X),
                    c n * (n : ℂ) ^ (-(⟨σ, ρ.im⟩ : ℂ))‖ := by
  intro D c
  refine (graham_contour_or_tail hq hχ hρ hU hUV hUX ha ha' hl).imp_right fun h ↦ ?_
  obtain ⟨l, hlk, b, hb, hend, hd⟩ := dirichlet_tail_dyadic_le c U X k ρ hσ hk
  refine ⟨l, hlk, b, hb, hend, le_trans ?_ hd⟩
  simpa only [c, mul_right_comm _ ((1 - (_ : ℝ) / X : ℝ) : ℂ) _] using h

/-- At a zero whose scaled contour lies below the smoothed unit threshold,
one quotient-indexed hybrid block detects the zero at its actual ordinate.
The smoothing multiplier stays in the common coefficient sequence. -/
theorem graham_small_contour_block {q U V X k : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hU : 0 < U)
    (hUV : U ≤ V) (hUX : U ≤ X) {a σ : ℝ} (hσ : σ ≤ ρ.re) (ha : -1 < a) (ha' : a < 0)
    (hl : 1 / 2 ≤ ρ.re + a) (hk : X + 1 ≤ 2 ^ k) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let w := fun n : ℕ ↦ ((1 - (n : ℝ) / X : ℝ) : ℂ)
    ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)‖ < D →
      ∃ l ≤ k,
        ∃ j ≤ X,
          (D / ((k : ℝ) + 1)) ^ 2 ≤
            ‖hybridDirichletPoly ((Finset.Ioc U X).filter (fun n ↦ n / 2 ^ l = j))
                  (fun n ↦ w n * grahamLineCoeff U V σ n * χ n) ρ.im‖ ^
              2 := by
  intro D w hsmall
  have hD := (norm_nonneg _).trans_lt hsmall
  obtain ⟨l, hlk, b, ⟨j, rfl⟩, _, h⟩ :=
    (graham_contour_or_dyadic hq hχ hρ hU hUV hUX hσ ha ha' hl hk).resolve_left hsmall.not_ge
  let S := (Finset.Ioc U X).filter (fun n ↦ n / 2 ^ l = j)
  have hp : 0 < (2 : ℕ) ^ l := pow_pos (by decide) _
  have he : (Finset.Ico (2 ^ l * j) (2 ^ l * j + 2 ^ l)).filter (fun n ↦ U < n ∧ n ≤ X) = S := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    have hd : n / 2 ^ l = j ↔ 2 ^ l * j ≤ n ∧ n < 2 ^ l * j + 2 ^ l := by
      rw [le_antisymm_iff, ← Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp, and_comm,
        Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, Nat.mul_comm j]
    rw [hd, and_comm]
  rw [he] at h
  have hblock :
    D ≤
      ((k : ℝ) + 1) *
        ‖hybridDirichletPoly S (fun n ↦ w n * grahamLineCoeff U V σ n * χ n) ρ.im‖ := by
    apply h.trans_eq
    apply congrArg (fun v : ℂ ↦ ((k : ℝ) + 1) * ‖v‖)
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn₀ := hU.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have ht :=
      graham_line_eq_hybrid χ U V σ ρ.im {n}
        (by
          intro m hm; exact (Finset.mem_singleton.mp hm) ▸ hn₀)
    simp only [hybridDirichletPoly, Finset.sum_singleton] at ht
    dsimp only [w]
    linear_combination ((1 - (n : ℝ) / X : ℝ) : ℂ) * ht
  have hn : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, hybridDirichletPoly, Finset.sum_empty,
      norm_zero, mul_zero] at hblock
    exact hD.not_ge hblock
  obtain ⟨n, hn⟩ := hn
  obtain ⟨hnX, hj⟩ := Finset.mem_filter.mp hn
  refine ⟨l, hlk, j, hj ▸ (Nat.div_le_self n _).trans (Finset.mem_Ioc.mp hnX).2, ?_⟩
  apply pow_le_pow_left₀ (div_nonneg hD.le ((Nat.cast_add_one_pos k).le))
  exact (div_le_iff₀ (Nat.cast_add_one_pos k)).mpr (hblock.trans_eq (mul_comm _ _))

/-- The fixed-level dyadic moment bounds the total analytic order of all
selected zeros whose left contour falls below the smoothed unit threshold.
The shift may depend on the zero, so the complementary contour family can
be transported to one common integration line. -/
theorem graham_small_contour_family_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U < V) (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r)
    (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (hsmall :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          ∃ u : ℝ,
            -1 < u ∧
              u < 0 ∧
              1 / 2 ≤ ρ.re + u ∧
              ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (u + y * Complex.I)‖ <
                Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let a := fun n : ℕ ↦ ((1 - (n : ℝ) / X : ℝ) : ℂ) * grahamLineCoeff U V σ n
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) *
        (B * (C * ∑ n ∈ Finset.Ioc U X, ‖a n‖ ^ 2) +
          2 * r ^ 2 *
            (B * (C * ∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  apply
    fixed_level_dyadic_order_le hq (Finset.Ioc U X) (Finset.Ioc_subset_Ioc_left hU.le) k T r σ _ hT
      hr hr' hlo hhi (sq_nonneg _) Z hprincipal hZ
  intro χ ρ hρ
  have hχ : χ ≠ 1 := fun he ↦ (Finset.notMem_empty ρ) (hprincipal ▸ he ▸ hρ)
  obtain ⟨hσ, _, _, hz⟩ := hZ χ ρ hρ
  have hp := (show (0 : ℝ) < 73 / 125 by norm_num only).trans_le (hlo.trans hσ)
  have hL : DirichletCharacter.LFunction χ ρ = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ
        (Or.inl (fun he ↦ hp.ne' (congrArg Complex.re he))),
      hz, zero_div]
  obtain ⟨u, hu, hu', hline, hsmallρ⟩ := hsmall χ ρ hρ
  exact graham_small_contour_block hq hχ hL hU hUV.le (hUV.le.trans hVX) hσ hu hu' hline hk hsmallρ

/-- The fixed-level dyadic moment bounds the total analytic order of all
selected zeros whose left contour falls below the smoothed unit threshold.
No elementary Abel budget is needed for this polynomial branch. -/
theorem graham_small_contour_order_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U < V) (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) (T r σ u : ℝ) (hu : -1 < u) (hu' : u < 0)
    (hline : 1 / 2 ≤ σ + u) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (Z : DirichletCharacter ℂ q → Finset ℂ) (hprincipal : Z 1 = ∅)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (hsmall :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (u + y * Complex.I)‖ <
            Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2) :
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let a := fun n : ℕ ↦ ((1 - (n : ℝ) / X : ℝ) : ℂ) * grahamLineCoeff U V σ n
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) *
        (B * (C * ∑ n ∈ Finset.Ioc U X, ‖a n‖ ^ 2) +
          2 * r ^ 2 *
            (B * (C * ∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  apply graham_small_contour_family_le hq hU hUV hVX hk T r σ hT hr hr' hlo hhi Z hprincipal hZ
  exact fun χ ρ hρ ↦ ⟨u, hu, hu', hline.trans (add_le_add_left (hZ χ ρ hρ).1 u), hsmall χ ρ hρ⟩

/-- Scaling the detector on either vertical ray costs exactly X^a in norm.
Consequently the L1 tail above absolute height R has an explicit bound that
retains the saving from moving the line to a negative real part. -/
theorem graham_perron_ray_tail {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ) (a ε R : ℝ) (ha : 1 / 2 ≤ ρ.re + a)
    (hε : |ε| = 1) (hR : 1 ≤ R) :
    let K := (q : ℝ) * (1 + 2 * (‖ρ‖ + |a| + 1)) + 1
    (∫ t in Set.Ioi R, ‖grahamPerronIntegrand χ U V X ρ (a + (ε * t : ℝ) * Complex.I)‖) ≤
      (X : ℝ) ^ a * (6 * Real.sqrt K * V * R ^ (-(1 / 2) : ℝ)) := by
  intro K
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (graham_detector_ray_tail hq hχ hU hUV ρ a ε R ha hε hR).2
        (Real.rpow_nonneg (Nat.cast_nonneg X) a))
  apply le_of_eq
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let s : ℂ := ⟨a, ε * t⟩
  have he := Complex.re_add_im s
  change (a : ℂ) + (ε * t : ℝ) * Complex.I = s at he
  have hn := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr hX) s
  simp only [Complex.ofReal_natCast] at hn
  dsimp only
  rw [he, grahamPerronIntegrand, mul_div_right_comm, norm_mul, hn, mul_comm]

/-- A lower bound on the normalized full contour forces a lower bound on
its finite central absolute integral. Subtracting both ray errors retains
the scale X^a, and is valid separately for each nonprincipal character. -/
theorem graham_contour_central_lower {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ)
    {a R D : ℝ} (ha : -1 < a) (ha' : a < 0) (hl : 1 / 2 ≤ ρ.re + a) (hR : 1 ≤ R) :
    let F := fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)
    let K := (q : ℝ) * (1 + 2 * (‖ρ‖ + |a| + 1)) + 1
    D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, F y‖ →
      (2 * Real.pi) * D - 2 * ((X : ℝ) ^ a * (6 * Real.sqrt K * V * R ^ (-(1 / 2) : ℝ))) ≤
        ∫ t in (-R)..R, ‖F t‖ := by
  intro F K hD
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hπ), ← div_eq_inv_mul] at hD
  have hfull := ((le_div_iff₀ hπ).mp hD).trans (MeasureTheory.norm_integral_le_integral_norm F)
  have hi := (integrable_graham_perron_left hq hχ hU hUV hX ρ ha ha' hl).norm
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Iic (-R)) measurableSet_Iic hi
  rw [Set.compl_Iic] at hsplit
  have hmid :=
    intervalIntegral.integral_Ioi_sub_Ioi (a := -R) hi.integrableOn
      (show -R ≤ R by linarith only [hR])
  have ht := graham_perron_ray_tail (X := X) hq hχ hU hUV hX ρ a 1 R hl abs_one hR
  have hb := graham_perron_ray_tail (X := X) hq hχ hU hUV hX ρ a (-1) R hl (by norm_num only) hR
  simp only [one_mul] at ht
  simp only [neg_one_mul] at hb
  change (∫ t in Set.Ioi R, ‖F (-t)‖) ≤ _ at hb
  rw [integral_comp_neg_Ioi R (fun t ↦ ‖F t‖)] at hb
  change (∫ t in Set.Ioi R, ‖F t‖) ≤ _ at ht
  change (∫ t in Set.Iic (-R), ‖F t‖) + (∫ t in Set.Ioi (-R), ‖F t‖) = ∫ t, ‖F t‖ at hsplit
  change (∫ t in Set.Ioi (-R), ‖F t‖) - (∫ t in Set.Ioi R, ‖F t‖) = _ at hmid
  dsimp only [K]
  linarith only [hfull, hsplit, hmid, ht, hb]

/-- Removing the Perron kernel on a fixed negative line bounds its central
integral by an unweighted local L-times-mollifier integral. The scale factor
is exactly X^a and the denominator is at least |a|(1+a) throughout. -/
theorem graham_perron_central_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ) {a R : ℝ} (ha : -1 < a)
    (ha' : a < 0) (hl : 1 / 2 ≤ ρ.re + a) (hR : 0 ≤ R) :
    let s := fun t : ℝ ↦ (a : ℂ) + t * Complex.I
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-(ρ + z))
    (∫ t in (-R)..R, ‖grahamPerronIntegrand χ U V X ρ (s t)‖) ≤
      (X : ℝ) ^ a / (|a| * (1 + a)) * ∫ t in (-R)..R, ‖χ.LFunction (ρ + s t) * M (s t)‖ := by
  intro s M
  have hs : Continuous s := by
    dsimp only [s]; fun_prop
  have hm : Continuous M := (differentiable_graham_mollifier χ U V ρ).continuous
  have hc : Continuous (fun t ↦ χ.LFunction (ρ + s t)) :=
    (χ.differentiable_LFunction hχ).continuous.comp (continuous_const.add hs)
  rw [← intervalIntegral.integral_const_mul]
  apply
    intervalIntegral.integral_mono_on (neg_le_self hR)
      ((integrable_graham_perron_left hq hχ hU hUV hX ρ ha ha' hl).norm.intervalIntegrable)
      ((continuous_const.mul ((hc.mul (hm.comp hs)).norm)).intervalIntegrable _ _)
  intro t _
  have he : (s t).re = a := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have h₁ := Complex.abs_re_le_norm (s t)
  have h₂ := Complex.abs_re_le_norm (s t + 1)
  rw [he] at h₁
  rw [Complex.add_re, he, Complex.one_re, abs_of_pos (by linarith only [ha])] at h₂
  have hp : 0 < |a| * (1 + a) := mul_pos (abs_pos.mpr ha'.ne) (by linarith only [ha])
  have hd : |a| * (1 + a) ≤ ‖s t‖ * ‖s t + 1‖ :=
    mul_le_mul h₁ ((add_comm 1 a) ▸ h₂) (by linarith only [ha]) (norm_nonneg _)
  have hx := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr hX) (s t)
  simp only [he, Complex.ofReal_natCast] at hx
  change ‖grahamPerronIntegrand χ U V X ρ (s t)‖ ≤ _ * ‖χ.LFunction (ρ + s t) * M (s t)‖
  rw [grahamPerronIntegrand, norm_div, norm_mul, norm_mul (s t), hx]
  apply
    (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hp hd).trans_eq
  dsimp only [M]
  ring

/-- On a symmetric window of positive radius, the square of the integral
of a continuous real function is bounded by the window length times its
second moment. Integrate the square of the deviation from its window mean. -/
private theorem window_integral_sq_le (f : ℝ → ℝ) (hf : Continuous f) {R : ℝ} (hr : 0 < R) :
    (∫ t in (-R)..R, f t) ^ 2 ≤ (2 * R) * ∫ t in (-R)..R, f t ^ 2 := by
  let I := ∫ t in (-R)..R, f t
  let m := I / (2 * R)
  have hm : m * (2 * R) = I := div_mul_cancel₀ I (mul_pos (by norm_num only) hr).ne'
  have h :=
    intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (neg_le_self hr.le)
      (fun t _ ↦ sq_nonneg (f t - m))
  have he (t : ℝ) : (f t - m) ^ 2 = (f t ^ 2 - (2 * m) * f t) + m ^ 2 := by ring
  simp only [he] at h
  have h₁ : Continuous (fun t ↦ f t ^ 2 - (2 * m) * f t) := (hf.pow 2).sub (continuous_const.mul hf)
  have h₂ : Continuous (fun t ↦ (2 * m) * f t) := continuous_const.mul hf
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (f := fun t ↦ f t ^ 2) (g := fun t ↦ (2 * m) * f t)
      ((hf.pow 2).intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  change 0 ≤ (∫ t in (-R)..R, f t ^ 2) - 2 * m * I + (R - -R) * m ^ 2 at h
  change I ^ 2 ≤ _
  rw [← hm] at h ⊢
  nlinarith only [mul_nonneg (show 0 ≤ 2 * R by linarith only [hr]) h]

/-- The squared central absolute integral on a shifted Perron line is bounded by
the local second moment on the common real line, with the exact window length. -/
theorem graham_central_abs_sq_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ) {a σ R : ℝ} (ha : -1 < a)
    (ha' : a < 0) (hσ : 1 / 2 ≤ σ) (hline : ρ.re + a = σ) (hr : 0 < R) :
    let F := fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)
    let C := (X : ℝ) ^ a / (|a| * (1 + a))
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)
    (∫ t in (-R)..R, ‖F t‖) ^ 2 ≤
      C ^ 2 * (2 * R) * ∫ t in (ρ.im - R)..(ρ.im + R), ‖χ.LFunction ⟨σ, t⟩ * M ⟨σ, t⟩‖ ^ 2 := by
  intro F C M
  let f := fun t : ℝ ↦ ‖χ.LFunction ⟨σ, t⟩ * M ⟨σ, t⟩‖
  have hz : Continuous (fun t : ℝ ↦ (⟨σ, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨σ, t⟩ : ℂ))
  have hm : Continuous M := by
    simpa only [M, zero_add] using (differentiable_graham_mollifier χ U V 0).continuous
  have hf : Continuous f :=
    ((((χ.differentiable_LFunction hχ).continuous.comp hz).mul (hm.comp hz)).norm)
  have he (t : ℝ) : ρ + ((a : ℂ) + t * Complex.I) = ⟨σ, ρ.im + t⟩ := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, sub_zero, mul_one,
        zero_add, hline]
  have hb := graham_perron_central_le hq hχ hU hUV hX ρ ha ha' (hline ▸ hσ) hr.le
  simp only [he] at hb
  have hpos : 0 ≤ ∫ t in (-R)..R, ‖F t‖ :=
    intervalIntegral.integral_nonneg (neg_le_self hr.le) (fun _ _ ↦ norm_nonneg _)
  have hsq := pow_le_pow_left₀ hpos hb 2
  rw [mul_pow] at hsq
  have hcs :=
    window_integral_sq_le (fun t ↦ f (ρ.im + t)) (hf.comp (continuous_const.add continuous_id)) hr
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ f t ^ 2) ρ.im] at hcs
  rw [mul_assoc]
  exact hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg C))

/-- A large normalized contour forces second-moment mass on the common
line σ over the actual window centered at Im(ρ). The lower threshold is the
positive part of the central mass left after subtracting both ray errors.
The factor 2R is the exact length in Cauchy-Schwarz. -/
theorem graham_large_contour_energy {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ)
    {a σ R D : ℝ} (ha : -1 < a) (ha' : a < 0) (hσ : 1 / 2 ≤ σ) (hline : ρ.re + a = σ) (hR : 1 ≤ R) :
    let F := fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)
    let K := (q : ℝ) * (1 + 2 * (‖ρ‖ + |a| + 1)) + 1
    let C := (X : ℝ) ^ a / (|a| * (1 + a))
    let E :=
      max 0 (2 * Real.pi * D - 2 * ((X : ℝ) ^ a * (6 * Real.sqrt K * V * R ^ (-(1 / 2) : ℝ))))
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)
    D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, F y‖ →
      E ^ 2 ≤
        C ^ 2 * (2 * R) * ∫ t in (ρ.im - R)..(ρ.im + R), ‖χ.LFunction ⟨σ, t⟩ * M ⟨σ, t⟩‖ ^ 2 := by
  intro F K C E M hd
  have hb := graham_contour_central_lower hq hχ hU hUV hX ρ ha ha' (hline ▸ hσ) hR hd
  have hp : 0 ≤ ∫ t in (-R)..R, ‖F t‖ :=
    intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hR)) (fun _ _ ↦ norm_nonneg _)
  exact
    (pow_le_pow_left₀ (le_max_left 0 _) (max_le hp hb) 2).trans
      (graham_central_abs_sq_le hq hχ hU hUV hX ρ ha ha' hσ hline (zero_lt_one.trans_le hR))

/-- Wide-window detections may have different local energy thresholds for
different zeros. Their order-weighted sum costs at most ceil(4R) times the
Jensen factor and the global finite-height moment. -/
theorem wide_window_energy_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset (DirichletCharacter ℂ q))
    (hS : ∀ χ ∈ S, χ ≠ 1) (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T R : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hT : 0 ≤ T) (hR : 1 / 4 ≤ R)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + R ≤ T ∧ χ.completedLFunction ρ = 0)
    (f : DirichletCharacter ℂ q → ℝ → ℝ) (hf : ∀ χ ∈ S, Continuous (f χ))
    (hp : ∀ χ ∈ S, ∀ t, 0 ≤ f χ t) (D : DirichletCharacter ℂ q → ℂ → ℝ)
    (hd : ∀ χ ∈ S, ∀ ρ ∈ Z χ, D χ ρ ≤ ∫ t in (ρ.im - R)..(ρ.im + R), f χ t) :
    (∑ χ ∈ S, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * D χ ρ) ≤
      ((⌈4 * R⌉₊ : ℝ) *
          (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))) *
        ∑ χ ∈ S, ∫ t in (-T)..T, f χ t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  have hquarter (ρ) (hρ : ρ ∈ Z χ) := hZ χ hχ ρ hρ
  apply
    le_trans _
      (weighted_window_integrals_le (Z χ) Complex.im
        (fun ρ ↦ (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) (by linarith only [hR]) hT
        (fun _ _ ↦ Nat.cast_nonneg _) (fun ρ hρ ↦ (hquarter ρ hρ).2.2.1)
        (wide_window_order_le hq (hS χ hχ) (Z χ) hlo hhi hR
          (fun ρ hρ ↦
            ⟨(hquarter ρ hρ).1, (hquarter ρ hρ).2.1,
              (add_le_add_right hR |ρ.im|).trans (hquarter ρ hρ).2.2.1, (hquarter ρ hρ).2.2.2⟩))
        (f χ) (hf χ hχ) (hp χ hχ))
  exact Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hd χ hχ ρ hρ) (Nat.cast_nonneg _)

/-- Sum the multiplicities of large-contour detections with their actual
energy thresholds on one common line. The quarter-window cover accounts for
overlap and the hybrid product moment bounds the resulting global integral. -/
theorem graham_large_contour_order_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {a σ T r D : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T)
    (hr : 1 ≤ r) (Z : DirichletCharacter ℂ q → Finset ℂ) {X : ℕ} (hX : 0 < X) (has : a < σ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let u := fun ρ : ℂ ↦ a - ρ.re
    let C := fun ρ ↦ (X : ℝ) ^ u ρ / (|u ρ| * (1 + u ρ))
    let K := fun ρ ↦ (q : ℝ) * (1 + 2 * (‖ρ‖ + |u ρ| + 1)) + 1
    let E := fun ρ ↦
      max 0 (2 * Real.pi * D - 2 * ((X : ℝ) ^ u ρ * (6 * Real.sqrt (K ρ) * V * r ^ (-(1 / 2) : ℝ))))
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∀ χ ∈ S,
        ∀ ρ ∈ Z χ,
          D ≤
            ‖(2 * Real.pi : ℝ)⁻¹ •
                ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (u ρ + y * Complex.I)‖) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * ((E ρ) ^ 2 / ((C ρ) ^ 2 * (2 * r)))) ≤
        ((⌈4 * r⌉₊ : ℝ) * B) *
          ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
            (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
              (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)))) := by
  classical
  intro S N B u C K E hZ hd
  let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
    ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
  let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
  have hS (χ) (hχ : χ ∈ S) : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hf (χ) (hχ : χ ∈ S) : Continuous (f χ) := by
    have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
    have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
    exact ((((χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz).mul hm).norm.pow 2)
  have hlocal (χ) (hχ : χ ∈ S) (ρ) (hρ : ρ ∈ Z χ) :
    (E ρ) ^ 2 / ((C ρ) ^ 2 * (2 * r)) ≤ ∫ t in (ρ.im - r)..(ρ.im + r), f χ t := by
    obtain ⟨hloρ, hhiρ, _, _⟩ := hZ χ hχ ρ hρ
    have hu : -1 < u ρ := by
      dsimp only [u]; linarith only [ha, hhiρ]
    have hu' : u ρ < 0 := sub_neg.mpr (has.trans_le hloρ)
    have hC : 0 < C ρ :=
      div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _)
        (mul_pos (abs_pos.mpr hu'.ne) (by linarith only [hu]))
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hC) (by linarith only [hr]))).mpr
    rw [mul_comm]
    exact
      graham_large_contour_energy hq (hS χ hχ) hU hUV hX ρ hu hu' ha
        (by
          dsimp only [u]; ring)
        hr (hd χ hχ ρ hρ)
  apply
    (wide_window_energy_le hq S hS Z hlo hhi (zero_le_one.trans hT) (by linarith only [hr]) hZ f hf
        (fun _ _ _ ↦ sq_nonneg _) _ hlocal).trans
  apply mul_le_mul_of_nonneg_left (graham_product_strip_le (q := q) hq hU hUV ha ha' hT)
  apply mul_nonneg (Nat.cast_nonneg _)
  apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
  linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]

/-- A zero anywhere in the selected strip has at least the common energy
weight obtained from the leftmost real part and the largest permitted
height. The positive part of the uniform central mass records the tail cost. -/
private theorem contour_weight_uniform {q V X : ℕ} (hX : 0 < X) {a σ T r D : ℝ} (ha : 1 / 2 ≤ a)
    (has : a < σ) (hr : 1 ≤ r) (ρ : ℂ) (hlo : σ ≤ ρ.re) (hhi : ρ.re ≤ 1) (ht : |ρ.im| + r ≤ T) :
    let u := a - ρ.re
    let P := (X : ℝ) ^ (a - σ)
    let C := P / ((σ - a) * a)
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    let E := max 0 (2 * Real.pi * D - 2 * (P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))))
    let c := (X : ℝ) ^ u / (|u| * (1 + u))
    let k := (q : ℝ) * (1 + 2 * (‖ρ‖ + |u| + 1)) + 1
    let e :=
      max 0 (2 * Real.pi * D - 2 * ((X : ℝ) ^ u * (6 * Real.sqrt k * V * r ^ (-(1 / 2) : ℝ))))
    E ^ 2 / (C ^ 2 * (2 * r)) ≤ e ^ 2 / (c ^ 2 * (2 * r)) := by
  intro u P C K E c k e
  have hap : 0 < a := by linarith only [ha]
  have hu : u < 0 := sub_neg.mpr (has.trans_le hlo)
  have hu' : a ≤ 1 + u := by
    dsimp only [u]; linarith only [hhi]
  have hd : σ - a ≤ |u| := by
    rw [abs_of_neg hu]; dsimp only [u]; linarith only [hlo]
  have hden := mul_le_mul hd hu' hap.le (abs_nonneg u)
  have hx : (X : ℝ) ^ u ≤ P :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (sub_le_sub_left hlo a)
  have hxp := Real.rpow_pos_of_pos (Nat.cast_pos (α := ℝ).mpr hX) u
  have hcp : 0 < c := div_pos hxp ((mul_pos (sub_pos.mpr has) hap).trans_le hden)
  have hc : c ≤ C := div_le_div₀ (hxp.le.trans hx) hx (mul_pos (sub_pos.mpr has) hap) hden
  have hn := Complex.norm_le_abs_re_add_abs_im ρ
  rw [abs_of_nonneg (hap.le.trans (has.le.trans hlo))] at hn
  have hsmall : ‖ρ‖ + |u| + 1 ≤ T + 3 := by
    rw [abs_of_neg hu]; dsimp only [u]; linarith only [hn, ht, hhi, hr, hap]
  have hk : k ≤ K := by
    dsimp only [k, K]; gcongr
  have htail :
    (X : ℝ) ^ u * (6 * Real.sqrt k * V * r ^ (-(1 / 2) : ℝ)) ≤
      P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ)) := by
    have hP := hxp.le.trans hx
    have hrp := zero_le_one.trans hr
    gcongr
  have hE : E ≤ e :=
    max_le_max_left 0
      (sub_le_sub_left (mul_le_mul_of_nonneg_left htail (by norm_num only : (0 : ℝ) ≤ 2)) _)
  apply
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (le_max_left 0 _) hE 2)
      (mul_pos (sq_pos_of_pos hcp) (by linarith only [hr]))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcp.le hc 2) (by linarith only [hr])

/-- If the uniform two-ray error fits within half the detection budget,
every large-contour zero contributes the same positive weight for D > 0.
The resulting bound controls total multiplicity on the whole selected strip. -/
theorem graham_large_contour_count_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {a σ T r D : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T)
    (hr : 1 ≤ r) (Z : DirichletCharacter ℂ q → Finset ℂ) {X : ℕ} (hX : 0 < X) (has : a < σ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let u := fun ρ : ℂ ↦ a - ρ.re
    let P := (X : ℝ) ^ (a - σ)
    let C := P / ((σ - a) * a)
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    0 ≤ D →
      2 * (P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D →
      (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∀ χ ∈ S,
        ∀ ρ ∈ Z χ,
          D ≤
            ‖(2 * Real.pi : ℝ)⁻¹ •
                ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (u ρ + y * Complex.I)‖) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) *
          ((Real.pi * D) ^ 2 / (C ^ 2 * (2 * r))) ≤
        ((⌈4 * r⌉₊ : ℝ) * B) *
          ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
            (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
              (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)))) := by
  classical
  intro S N B u P C K hD htail hZ hd
  apply le_trans _ (graham_large_contour_order_le hq hU hUV ha ha' hlo hhi hT hr Z hX has hZ hd)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  obtain ⟨hloρ, hhiρ, htρ, _⟩ := hZ χ hχ ρ hρ
  apply le_trans _ (contour_weight_uniform (q := q) (V := V) (D := D) hX ha has hr ρ hloρ hhiρ htρ)
  apply div_le_div_of_nonneg_right _ (mul_nonneg (sq_nonneg C) (by linarith only [hr]))
  apply pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hD)
  apply le_trans _ (le_max_right _ _)
  dsimp only [P, K] at htail
  linarith only [htail]

/-- Split the total multiplicity into two nonnegative masses. The dyadic moment bounds
one weighted mass and the contour moment bounds the other on the common line. -/
theorem graham_strip_count_split {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 ≤ r)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hp : Z 1 = ∅)
    (hZ : ∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let P := (X : ℝ) ^ (a - σ)
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let b := fun n : ℕ ↦ ((1 - (n : ℝ) / X : ℝ) : ℂ) * grahamLineCoeff U V σ n
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let v := (Real.pi * D) ^ 2 / ((P / ((σ - a) * a)) ^ 2 * (2 * r))
    2 * (P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D →
      ∃ A L : ℝ,
        0 ≤ A ∧
          0 ≤ L ∧
          A + L = (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ∧
          A * w ≤
            ((k : ℝ) + 1) *
              (B * (C * ∑ n ∈ Finset.Ioc U X, ‖b n‖ ^ 2) +
                2 * (1 / 4 : ℝ) ^ 2 *
                  (B * (C * ∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * b n‖ ^ 2))) ∧
          L * v ≤
            ((⌈4 * r⌉₊ : ℝ) * B) *
              ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)))) := by
  classical
  intro D P K N B C b w v ht
  let small (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
    ‖(2 * Real.pi : ℝ)⁻¹ •
          ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)‖ <
      D
  let A χ := (Z χ).filter (small χ)
  let L χ := (Z χ).filter (fun ρ ↦ ¬small χ ρ)
  let m (χ : DirichletCharacter ℂ q) (ρ : ℂ) := (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
  have hX := hU.trans_le (hUV.le.trans hVX)
  have hD : 0 ≤ D := by
    apply
      div_nonneg
        (mul_nonneg
          (Real.log_nonneg ((one_le_div (by exact_mod_cast hU)).2 (by exact_mod_cast hUV.le)))
          (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hX)).2 (by exact_mod_cast hX))))
        (by norm_num only)
  have hs :=
    graham_small_contour_family_le hq hU hUV hVX hk T (1 / 4) σ hT (by norm_num only) le_rfl hlo hhi
      A (by simp only [A, hp, Finset.filter_empty])
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact ⟨h₁, h₂, by linarith only [h₃, hr], h₄⟩)
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, _⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact
          ⟨a - ρ.re, by linarith only [ha, h₂], by linarith only [has, h₁], by linarith only [ha],
            (Finset.mem_filter.mp hρ).2⟩)
  have hl :=
    graham_large_contour_count_le hq hU hUV.le ha (has.trans_le hhi) hlo hhi hT hr L hX has hD ht
      (fun χ _ ρ hρ ↦ hZ χ ρ (Finset.mem_filter.mp hρ).1)
      (fun _ _ _ hρ ↦ le_of_not_gt (Finset.mem_filter.mp hρ).2)
  have hpart : (∑ χ, ∑ ρ ∈ A χ, m χ ρ) + (∑ χ, ∑ ρ ∈ L χ, m χ ρ) = ∑ χ, ∑ ρ ∈ Z χ, m χ ρ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ (Z χ).sum_filter_add_sum_filter_not (small χ) (m χ)
  have he := Finset.sum_erase_add Finset.univ (fun χ ↦ ∑ ρ ∈ L χ, m χ ρ) (Finset.mem_univ 1)
  simp only [L, hp, Finset.filter_empty, Finset.sum_empty, add_zero] at he
  change (∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ L χ, m χ ρ) * v ≤ _ at hl
  rw [he] at hl
  change (1 / 4 : ℝ) * ((∑ χ, ∑ ρ ∈ A χ, m χ ρ) * _) ≤ _ at hs
  have hm (S : DirichletCharacter ℂ q → Finset ℂ) : 0 ≤ ∑ χ, ∑ ρ ∈ S χ, m χ ρ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨_, _, hm A, hm L, hpart, ?_, hl⟩
  dsimp only [w]
  rw [mul_left_comm]
  exact hs

/-- For a finite family of nonprincipal zeros in the strip, the smaller of the two
detection weights controls total multiplicity. Split at the smoothed unit threshold
on the common line of real part a and add the dyadic and contour moment estimates. -/
theorem graham_strip_count_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 ≤ r)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hp : Z 1 = ∅)
    (hZ : ∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let P := (X : ℝ) ^ (a - σ)
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let b := fun n : ℕ ↦ ((1 - (n : ℝ) / X : ℝ) : ℂ) * grahamLineCoeff U V σ n
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let v := (Real.pi * D) ^ 2 / ((P / ((σ - a) * a)) ^ 2 * (2 * r))
    2 * (P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D →
      (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) * min w v ≤
        ((k : ℝ) + 1) *
            (B * (C * ∑ n ∈ Finset.Ioc U X, ‖b n‖ ^ 2) +
              2 * (1 / 4 : ℝ) ^ 2 *
                (B * (C * ∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * b n‖ ^ 2))) +
          ((⌈4 * r⌉₊ : ℝ) * B) *
            ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
              (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)))) := by
  intro D P K N B C b w v ht
  obtain ⟨A, L, hA, hL, hsum, hs, hl⟩ :=
    graham_strip_count_split hq hU hUV hVX hk ha has hlo hhi hT hr Z hp hZ ht
  rw [← hsum, add_mul]
  exact
    add_le_add ((mul_le_mul_of_nonneg_left (min_le_left w v) hA).trans hs)
      ((mul_le_mul_of_nonneg_left (min_le_right w v) hL).trans hl)

/-- Dividing the two moment estimates by their respective positive detection weights
bounds total multiplicity without a loss from replacing either weight by the smaller one. -/
theorem graham_strip_count_div_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 ≤ r)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hp : Z 1 = ∅)
    (hZ : ∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let P := (X : ℝ) ^ (a - σ)
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let b := fun n : ℕ ↦ ((1 - (n : ℝ) / X : ℝ) : ℂ) * grahamLineCoeff U V σ n
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let v := (Real.pi * D) ^ 2 / ((P / ((σ - a) * a)) ^ 2 * (2 * r))
    2 * (P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D →
      (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
        (((k : ℝ) + 1) *
              (B * (C * ∑ n ∈ Finset.Ioc U X, ‖b n‖ ^ 2) +
                2 * (1 / 4 : ℝ) ^ 2 *
                  (B * (C * ∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * b n‖ ^ 2)))) /
            w +
          (((⌈4 * r⌉₊ : ℝ) * B) *
              ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) /
            v := by
  intro D P K N B C b w v ht
  obtain ⟨A, L, _, _, hsum, hs, hl⟩ :=
    graham_strip_count_split hq hU hUV hVX hk ha has hlo hhi hT hr Z hp hZ ht
  have hX : 1 < X := lt_of_le_of_lt hU (hUV.trans_le hVX)
  have hD : 0 < D :=
    div_pos
      (mul_pos (Real.log_pos ((one_lt_div (by exact_mod_cast hU)).2 (by exact_mod_cast hUV)))
        (sub_pos.mpr
          ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hX))).2 (by exact_mod_cast hX))))
      (by norm_num only)
  have ha₀ : 0 < a := by linarith only [ha]
  have hr₀ : 0 < r := by linarith only [hr]
  have hgap := sub_pos.mpr has
  have hP : 0 < P := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hX)) _
  rw [← hsum]
  exact
    add_le_add
      ((le_div_iff₀
            (show 0 < w by
              exact mul_pos (by norm_num only) (pow_pos (div_pos hD (Nat.cast_add_one_pos k)) _))).2
        hs)
      ((le_div_iff₀
            (show 0 < v by
              exact
                div_pos (pow_pos (mul_pos Real.pi_pos hD) _)
                  (mul_pos (pow_pos (div_pos hP (mul_pos hgap ha₀)) _)
                    (mul_pos zero_lt_two hr₀)))).2
        hl)

/-- Linear smoothing on the detector support preserves the harmonic energy bound.
The height derivative costs at most the square of the logarithm of the upper cutoff. -/
theorem graham_smoothed_energy_le {U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hUX : U ≤ X) {σ : ℝ}
    (hs : 1 / 2 < σ) :
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let E := (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    let b := fun n : ℕ ↦ ((1 - (n : ℝ) / X : ℝ) : ℂ) * grahamLineCoeff U V σ n
    (∑ n ∈ Finset.Ioc U X, ‖b n‖ ^ 2) ≤ E ∧
      (∑ n ∈ Finset.Ioc U X, ‖-Complex.I * (Real.log n : ℂ) * b n‖ ^ 2) ≤ Real.log X ^ 2 * E := by
  intro A E b
  have hX := Nat.cast_pos (α := ℝ).mpr (hU.trans_le hUX)
  have hb : (∑ n ∈ Finset.Ioc U X, ‖b n‖ ^ 2) ≤ E := by
    apply le_trans _ (graham_line_harmonic_le hU hUV hUX hs)
    refine Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h := (div_le_one hX).2 (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2)
    dsimp only [b]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    exact
      mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  refine ⟨hb, le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg (Real.log X)))⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  obtain ⟨hnU, hnX⟩ := Finset.mem_Ioc.mp hn
  have hl := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans hnU))
  simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hl, one_mul, mul_pow]
  exact
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hl (Real.log_le_log (Nat.cast_pos.mpr (hU.trans hnU)) (Nat.cast_le.mpr hnX))
        2)
      (sq_nonneg _)

/-- For zeros in the selected strip the harmonic Graham estimate gives an explicit
polynomial contribution depending only on the cutoffs, modulus, and height. -/
theorem graham_strip_harmonic_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 ≤ r)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hp : Z 1 = ∅)
    (hZ : ∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let P := (X : ℝ) ^ (a - σ)
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let E := (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let v := (Real.pi * D) ^ 2 / ((P / ((σ - a) * a)) ^ 2 * (2 * r))
    2 * (P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D →
      (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
        (((k : ℝ) + 1) * (B * (C * E) + 2 * (1 / 4 : ℝ) ^ 2 * (B * (C * (Real.log X ^ 2 * E))))) /
            w +
          (((⌈4 * r⌉₊ : ℝ) * B) *
              ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) /
            v := by
  intro D P K N B C A E w v ht
  apply (graham_strip_count_div_le hq hU hUV hVX hk ha has hlo hhi hT hr Z hp hZ ht).trans
  refine add_le_add ?_ le_rfl
  apply
    div_le_div_of_nonneg_right _ (show 0 ≤ w by exact mul_nonneg (by norm_num only) (sq_nonneg _))
  obtain ⟨he, hd⟩ :=
    graham_smoothed_energy_le hU hUV.le (hUV.le.trans hVX) (by linarith only [hlo] : 1 / 2 < σ)
  have hB : 0 ≤ B := by
    apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
    linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]
  have hC : 0 ≤ C := by
    dsimp only [C]; exact fixed_sieve_nonneg q X (zero_le_one.trans hT)
  apply mul_le_mul_of_nonneg_left _ ((Nat.cast_add_one_pos k).le)
  exact
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC) hB)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC) hB)
        (mul_nonneg zero_le_two (sq_nonneg _)))

/-- For a positive budget, the two-ray condition is equivalent to an explicit lower
bound on the window radius. The equivalence also applies when the numerator vanishes. -/
theorem perron_tail_radius_iff {F d r : ℝ} (hF : 0 ≤ F) (hd : 0 < d) (hr : 0 < r) :
    F * r ^ (-(1 / 2) : ℝ) ≤ d ↔ (F / d) ^ 2 ≤ r := by
  rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 hr),
    mul_comm d, ← div_le_iff₀ hd]
  constructor
  · intro h
    exact (pow_le_pow_left₀ (div_nonneg hF hd.le) h 2).trans_eq (Real.sq_sqrt hr.le)
  · intro h
    exact Real.le_sqrt (div_nonneg hF hd.le) hr.le |>.mpr h

/-- If even one radius fits below T, the tail budget requires a conductor-dependent
cutoff gain regardless of the chosen radius. This follows from K ≥ 2qr. -/
theorem perron_tail_cutoff_necessary {q V X : ℕ} (hX : 0 < X) {a σ T r D : ℝ} (hr : 0 < r)
    (hrT : r ≤ T) :
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    2 * ((X : ℝ) ^ (a - σ) * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D →
      12 * Real.sqrt (2 * q) * V ≤ (Real.pi * D) * (X : ℝ) ^ (σ - a) := by
  intro K ht
  have hK : (2 * (q : ℝ)) * r ≤ K := by
    dsimp only [K]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr hrT),
      Nat.cast_nonneg (α := ℝ) q]
  have hs := Real.sqrt_le_sqrt hK
  rw [Real.sqrt_mul (mul_nonneg zero_le_two (Nat.cast_nonneg _))] at hs
  rw [show a - σ = -(σ - a) by ring, Real.rpow_neg (Nat.cast_nonneg X), Real.rpow_neg hr.le, ←
    Real.sqrt_eq_rpow] at ht
  have hx := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) (σ - a)
  have hh : 12 * Real.sqrt K * V / Real.sqrt r ≤ Real.pi * D * (X : ℝ) ^ (σ - a) := by
    apply (div_le_iff₀ hx).mp
    convert ht using 1
    ring
  apply le_trans _ hh
  apply (le_div_iff₀ (Real.sqrt_pos.2 hr)).2
  nlinarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) V)]

/-- Choose the least radius at least one satisfying the uniform two-ray estimate.
All selected zeros whose resulting windows fit below T obey the harmonic strip bound. -/
theorem graham_strip_radius_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hp : Z 1 = ∅) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let P := (X : ℝ) ^ (a - σ)
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    let F := 12 * P * Real.sqrt K * V
    let r := max 1 ((F / (Real.pi * D)) ^ 2)
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let E := (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let v := (Real.pi * D) ^ 2 / ((P / ((σ - a) * a)) ^ 2 * (2 * r))
    (∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
        (((k : ℝ) + 1) * (B * (C * E) + 2 * (1 / 4 : ℝ) ^ 2 * (B * (C * (Real.log X ^ 2 * E))))) /
            w +
          (((⌈4 * r⌉₊ : ℝ) * B) *
              ((((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2) *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) /
            v := by
  intro D P K F r N B C A E w v hZ
  have hX : 1 < X := lt_of_le_of_lt hU (hUV.trans_le hVX)
  have hD : 0 < D :=
    div_pos
      (mul_pos (Real.log_pos ((one_lt_div (by exact_mod_cast hU)).2 (by exact_mod_cast hUV)))
        (sub_pos.mpr
          ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hX))).2 (by exact_mod_cast hX))))
      (by norm_num only)
  have hr : 1 ≤ r := le_max_left _ _
  apply graham_strip_harmonic_le hq hU hUV hVX hk ha has hlo hhi hT hr Z hp hZ
  have hF : 0 ≤ F := by
    exact
      mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num only) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.sqrt_nonneg _))
        (Nat.cast_nonneg _)
  have ht :=
    (perron_tail_radius_iff hF (mul_pos Real.pi_pos hD) (zero_lt_one.trans_le hr)).2
      (le_max_right _ _)
  change 2 * (P * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D
  dsimp only [F] at ht
  linarith only [ht]

/-- When a Perron window fits below T, the harmonic length factor costs at least q.
Use the necessary cutoff inequality, bound the budget by V/(2U), and square the
resulting bound on the conductor. This concerns the explicit estimate, not the zero count. -/
theorem perron_budget_length_lower {q U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X)
    {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (hσ : σ ≤ 1) (hr : 0 < r) (hrT : r ≤ T) :
    let K := (q : ℝ) * (1 + 2 * (T + 3)) + 1
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    2 * ((X : ℝ) ^ (a - σ) * (6 * Real.sqrt K * V * r ^ (-(1 / 2) : ℝ))) ≤ Real.pi * D →
      (q : ℝ) ≤ X * (U : ℝ) ^ (1 - 2 * σ) := by
  intro K D ht
  have hu := Nat.cast_pos (α := ℝ).mpr hU
  have hv := Nat.cast_pos (α := ℝ).mpr (hU.trans_le hUV)
  have h := perron_tail_cutoff_necessary hX hr hrT ht
  have hl := Real.log_nonneg ((one_le_div hu).2 (Nat.cast_le.mpr hUV))
  have hd : D ≤ (V : ℝ) / U / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num only)
    exact
      (mul_le_of_le_one_right hl (sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg _)))).trans
        (Real.log_le_self (div_nonneg hv.le hu.le))
  have hx : (X : ℝ) ^ (σ - a) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (by linarith only [ha, hσ])
  have hh :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd Real.pi_pos.le) hx
      (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      (mul_nonneg Real.pi_pos.le
        (div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_two))
  have hπ := Real.pi_lt_four.le
  have hs := Real.sqrt_le_sqrt (show (q : ℝ) ≤ 2 * q by linarith only [Nat.cast_nonneg (α := ℝ) q])
  have h1 : Real.sqrt q * U ≤ Real.sqrt X := by
    apply (mul_le_mul_iff_of_pos_right hv).mp
    have hp :=
      mul_le_mul_of_nonneg_right hπ
        (show 0 ≤ (V : ℝ) / U / 2 * Real.sqrt X from
          mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_two)
            (Real.sqrt_nonneg _))
    have hp' : Real.pi * ((V : ℝ) / U / 2) * Real.sqrt X ≤ 4 * (V / (U : ℝ) / 2 * Real.sqrt X) := by
      simpa only [mul_assoc] using hp
    have he := mul_le_mul_of_nonneg_right (h.trans (hh.trans hp')) hu.le
    have hc : (V : ℝ) / U * U = V := div_mul_cancel₀ _ hu.ne'
    nlinarith only [he, mul_le_mul_of_nonneg_right hs (mul_nonneg hv.le hu.le),
      mul_nonneg (Real.sqrt_nonneg q) (mul_nonneg hv.le hu.le),
      congrArg (fun t : ℝ ↦ t * Real.sqrt X) hc]
  have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg q) hu.le) h1 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), Real.sq_sqrt (Nat.cast_nonneg X)] at h2
  have h3 : (q : ℝ) ≤ X / (U : ℝ) ^ 2 := (le_div_iff₀ (pow_pos hu 2)).2 h2
  apply h3.trans
  rw [div_eq_mul_inv, ← Real.rpow_natCast (U : ℝ) 2, ← Real.rpow_neg hu.le]
  exact
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hU)
        (by
          push_cast; linarith only [hσ]))
      (Nat.cast_nonneg X)

/-- At any fixed positive height the harmonic length factor eventually exceeds every
constant multiple of the target conductor-height power at the left strip endpoint. -/
theorem perron_length_exceeds_density (C T : ℝ) (hT : 0 < T) :
    let σ : ℝ := 73 / 125
    let α := 2401 / 1000 * (1 - σ)
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ U V X : ℕ,
        ∀ a r : ℝ,
          0 < U →
            U ≤ V →
            0 < X →
            1 / 2 ≤ a →
            0 < r →
            r ≤ T →
            2 *
                ((X : ℝ) ^ (a - σ) *
                  (6 * Real.sqrt (q * (1 + 2 * (T + 3)) + 1) * V * r ^ (-(1 / 2) : ℝ))) ≤
              Real.pi * (Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2) →
            C * ((q : ℝ) * T) ^ α < X * (U : ℝ) ^ (1 - 2 * σ) := by
  intro σ α
  have hα : 0 < 1 - α := by norm_num only [α, σ]
  have ht := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (Filter.eventually_gt_atTop (C * T ^ α)),
    Filter.eventually_gt_atTop (0 : ℕ)] with q hpow hq
  intro U V X a r hU hUV hX ha hr hrT hb
  have hq' := Nat.cast_pos (α := ℝ).mpr hq
  have h := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hq' α)
  change C * T ^ α * (q : ℝ) ^ α < (q : ℝ) ^ (1 - α) * (q : ℝ) ^ α at h
  rw [← Real.rpow_add hq', sub_add_cancel, Real.rpow_one] at h
  rw [Real.mul_rpow hq'.le hT.le, ← mul_assoc, mul_right_comm C]
  exact h.trans_le (perron_budget_length_lower hU hUV hX ha (by norm_num only [σ]) hr hrT hb)

/-- At a detected zero, splitting the complex Perron integral costs at most twice
the sum of the squares of the central integral and the signed remainder. Keeping
the remainder inside the norm preserves cancellation between the two rays. -/
private theorem contour_split_sq_le (F : ℝ → ℂ) (r : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hd : D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y, F y‖) :
    let J := ∫ y in (-r)..r, F y
    (2 * Real.pi * D) ^ 2 ≤ 2 * (‖J‖ ^ 2 + ‖(∫ y, F y) - J‖ ^ 2) := by
  intro J
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at hd
  have h := (le_div_iff₀ hp).mp hd
  have ht := norm_add_le J ((∫ y, F y) - J)
  rw [add_sub_cancel] at ht
  have hs := pow_le_pow_left₀ (mul_nonneg hp.le hD) ((mul_comm _ D ▸ h).trans ht) 2
  nlinarith only [hs, sq_nonneg (‖J‖ - ‖(∫ y, F y) - J‖)]

/-- For a family detected by large Perron integrals, the total order times the squared
threshold is bounded by the two order-weighted second moments. The signed tail can
therefore be estimated on average without a uniform individual tail budget. -/
theorem graham_contour_split_moment {q U V X : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (Z : DirichletCharacter ℂ q → Finset ℂ) (a r D : ℝ) (hD : 0 ≤ D) :
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    let J := fun χ ρ ↦ ∫ y in (-r)..r, F χ ρ y
    let m := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) ↦
      (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y, F χ ρ y‖) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, m χ ρ) * (2 * Real.pi * D) ^ 2 ≤
        2 *
          ((∑ χ ∈ S, ∑ ρ ∈ Z χ, m χ ρ * ‖J χ ρ‖ ^ 2) +
            ∑ χ ∈ S, ∑ ρ ∈ Z χ, m χ ρ * ‖(∫ y, F χ ρ y) - J χ ρ‖ ^ 2) := by
  intro F J m hd
  simp only [two_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun χ hχ ↦ Finset.sum_le_sum fun ρ hρ ↦ ?_
  have h :=
    mul_le_mul_of_nonneg_left (contour_split_sq_le (F χ ρ) r hD (hd χ hχ ρ hρ))
      (show 0 ≤ m χ ρ from Nat.cast_nonneg _)
  dsimp only [J]
  nlinarith only [h]

/-- On an integrable vertical contour the signed remainder outside the central
window is the sum of the two ray integrals, with cancellation before taking norms. -/
theorem integral_sub_window_eq_rays {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F) {r : ℝ}
    (hr : 0 ≤ r) :
    (∫ y, F y) - (∫ y in (-r)..r, F y) = (∫ y in Set.Iic (-r), F y) + ∫ y in Set.Ioi r, F y := by
  have h := MeasureTheory.integral_add_compl (s := Set.Iic (-r)) measurableSet_Iic hi
  rw [Set.compl_Iic] at h
  have hm := intervalIntegral.integral_Ioi_sub_Ioi (a := -r) hi.integrableOn (neg_le_self hr)
  rw [← h, ← hm]
  abel

/-- The order-weighted second moment of the sum of the two actual ray integrals,
together with the central moment, controls the order of large-contour detections. -/
theorem graham_ray_pair_moment {q U V X : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X)
    (a r D : ℝ) (ha : 1 / 2 ≤ a) (hr : 0 ≤ r) (hD : 0 ≤ D) (hS : ∀ χ ∈ S, χ ≠ 1)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, a < ρ.re ∧ ρ.re ≤ 1) :
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    let J := fun χ ρ ↦ ∫ y in (-r)..r, F χ ρ y
    let m := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) ↦
      (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y, F χ ρ y‖) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, m χ ρ) * (2 * Real.pi * D) ^ 2 ≤
        2 *
          ((∑ χ ∈ S, ∑ ρ ∈ Z χ, m χ ρ * ‖J χ ρ‖ ^ 2) +
            ∑ χ ∈ S,
              ∑ ρ ∈ Z χ,
                m χ ρ * ‖(∫ y in Set.Iic (-r), F χ ρ y) + ∫ y in Set.Ioi r, F χ ρ y‖ ^ 2) := by
  intro F J m hd
  apply (graham_contour_split_moment (U := U) (V := V) (X := X) S Z a r D hD hd).trans_eq
  congr 2
  refine Finset.sum_congr rfl fun χ hχ ↦ Finset.sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨hlo, hhi⟩ := hZ χ hχ ρ hρ
  have hi : MeasureTheory.Integrable (F χ ρ) :=
    integrable_graham_perron_left hq (hS χ hχ) hU hUV hX ρ (by linarith only [ha, hhi])
      (sub_neg.mpr hlo) (by linarith only [ha])
  exact congrArg (fun z : ℂ ↦ m χ ρ * ‖z‖ ^ 2) (integral_sub_window_eq_rays hi hr)

/-- The central part of the detected order is controlled by local product energies.
Only the signed ray-pair moment remains outside the common-line mean-square estimate. -/
theorem graham_ray_pair_energy {q U V X : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X)
    (a r D : ℝ) (ha : 1 / 2 ≤ a) (hr : 0 < r) (hD : 0 ≤ D) (hS : ∀ χ ∈ S, χ ≠ 1)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, a < ρ.re ∧ ρ.re ≤ 1) :
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    let C := fun ρ : ℂ ↦ (X : ℝ) ^ (a - ρ.re) / (|a - ρ.re| * (1 + (a - ρ.re)))
    let M := fun (χ : DirichletCharacter ℂ q) (z : ℂ) ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)
    let m := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) ↦
      (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y, F χ ρ y‖) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, m χ ρ) * (2 * Real.pi * D) ^ 2 ≤
        2 *
          ((∑ χ ∈ S,
              ∑ ρ ∈ Z χ,
                m χ ρ *
                  (C ρ ^ 2 * (2 * r) *
                    ∫ t in (ρ.im - r)..(ρ.im + r), ‖χ.LFunction ⟨a, t⟩ * M χ ⟨a, t⟩‖ ^ 2)) +
            ∑ χ ∈ S,
              ∑ ρ ∈ Z χ,
                m χ ρ * ‖(∫ y in Set.Iic (-r), F χ ρ y) + ∫ y in Set.Ioi r, F χ ρ y‖ ^ 2) := by
  intro F C M m hd
  apply (graham_ray_pair_moment S Z hq hU hUV hX a r D ha hr.le hD hS hZ hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  refine add_le_add ?_ le_rfl
  refine
    Finset.sum_le_sum fun χ hχ ↦
      Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  obtain ⟨hlo, hhi⟩ := hZ χ hχ ρ hρ
  have hn :=
    intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := F χ ρ)
      (neg_le_self hr.le)
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  exact
    graham_central_abs_sq_le hq (hS χ hχ) hU hUV hX ρ (by linarith only [ha, hhi]) (sub_neg.mpr hlo)
      ha (by ring) hr

/-- Away from height zero, the two Perron denominators each contribute at least R
in norm. The numerator retains the full mollified L-value on the shifted line. -/
theorem graham_perron_off_axis_le {q U V X : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hX : 0 < X)
    (ρ : ℂ) (a y : ℝ) {R : ℝ} (hR : 0 < R) (hy : R ≤ |y|) :
    let s := (a : ℂ) + y * Complex.I
    let z := ρ + s
    let M := ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)
    ‖grahamPerronIntegrand χ U V X ρ s‖ ≤ ((X : ℝ) ^ a / R ^ 2) * ‖χ.LFunction z * M‖ := by
  intro s z M
  have hi : s.im = y := by
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hi' : (s + 1).im = y := by rw [Complex.add_im, hi, Complex.one_im, add_zero]
  have h₁ := Complex.abs_im_le_norm s
  have h₂ := Complex.abs_im_le_norm (s + 1)
  rw [hi] at h₁
  rw [hi'] at h₂
  have hd : R ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    rw [sq]
    exact mul_le_mul (hy.trans h₁) (hy.trans h₂) hR.le (norm_nonneg _)
  have hx := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr hX) s
  simp only [s, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.ofReal_natCast] at hx
  rw [grahamPerronIntegrand, norm_div, norm_mul, norm_mul s, hx]
  apply
    (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg X) _))
        (sq_pos_of_pos hR) hd).trans_eq
  dsimp only [z, M]
  ring

/-- On either side of the central window, a shell centered at b of half-width h
and distance at least R from zero costs 2h times X^(2a)/R^4 in the squared integral.
The remaining moment is taken on the common real line over the translated shell. -/
theorem graham_perron_shell_energy {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ)
    {a σ b h R : ℝ} (ha : -1 < a) (ha' : a < 0) (hσ : 1 / 2 ≤ σ) (hline : ρ.re + a = σ) (hh : 0 < h)
    (hR : 0 < R) (hb : R + h ≤ |b|) :
    let F := fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)
    ‖∫ y in (b - h)..(b + h), F y‖ ^ 2 ≤
      ((X : ℝ) ^ a / R ^ 2) ^ 2 * (2 * h) *
        ∫ t in (ρ.im + b - h)..(ρ.im + b + h), ‖χ.LFunction ⟨σ, t⟩ * M ⟨σ, t⟩‖ ^ 2 := by
  intro F M
  let f := fun t : ℝ ↦ ‖χ.LFunction ⟨σ, t⟩ * M ⟨σ, t⟩‖
  have hz : Continuous (fun t : ℝ ↦ (⟨σ, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨σ, t⟩ : ℂ))
  have hm : Continuous M := by
    simpa only [M, zero_add] using (differentiable_graham_mollifier χ U V 0).continuous
  have hf : Continuous f :=
    ((((χ.differentiable_LFunction hχ).continuous.comp hz).mul (hm.comp hz)).norm)
  have he (t : ℝ) : ρ + ((a : ℂ) + t * Complex.I) = ⟨σ, ρ.im + t⟩ := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, sub_zero, mul_one,
        zero_add, hline]
  let C := (X : ℝ) ^ a / R ^ 2
  have hi := (integrable_graham_perron_left hq hχ hU hUV hX ρ ha ha' (hline ▸ hσ)).norm
  have hf' : Continuous (fun t : ℝ ↦ f (ρ.im + b + t)) :=
    hf.comp (continuous_const.add continuous_id)
  have hm' : (∫ t in (-h)..h, ‖F (b + t)‖) ≤ C * ∫ t in (-h)..h, f (ρ.im + b + t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply
      intervalIntegral.integral_mono_on (neg_le_self hh.le) (hi.comp_add_left b).intervalIntegrable
        ((continuous_const.mul hf').intervalIntegrable _ _)
    intro t ht
    have ht' := (abs_le.mpr ht : |t| ≤ h)
    have hy' := abs_sub_abs_le_abs_sub b (-t)
    rw [abs_neg, sub_neg_eq_add] at hy'
    have hp :=
      graham_perron_off_axis_le (U := U) (V := V) χ hX ρ a (b + t) hR
        (by linarith only [hb, ht', hy'])
    change ‖F (b + t)‖ ≤ C * f (ρ.im + b + t)
    simpa only [he, ← add_assoc] using hp
  have hn :=
    intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := fun t ↦
      F (b + t)) (neg_le_self hh.le)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hn.trans hm') 2
  rw [intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg, mul_pow] at hsq
  have hcs := window_integral_sq_le _ hf' hh
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ f t ^ 2), ← sub_eq_add_neg] at hcs
  rw [mul_assoc]
  exact hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg C))

/-- The paired dyadic segments [R,2R] and [-2R,-R] contribute at most twice
the common shell factor times the two translated product energies. -/
theorem graham_dyadic_ray_energy {q U V X : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ) {a σ R : ℝ} (ha : -1 < a)
    (ha' : a < 0) (hσ : 1 / 2 ≤ σ) (hline : ρ.re + a = σ) (hR : 0 < R) :
    let F := fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)
    let e := fun t : ℝ ↦ ‖χ.LFunction ⟨σ, t⟩ * M ⟨σ, t⟩‖ ^ 2
    ‖(∫ y in (-2 * R)..(-R), F y) + ∫ y in R..(2 * R), F y‖ ^ 2 ≤
      2 * (((X : ℝ) ^ a / R ^ 2) ^ 2 * R) *
        ((∫ t in (ρ.im - 2 * R)..(ρ.im - R), e t) + ∫ t in (ρ.im + R)..(ρ.im + 2 * R), e t) := by
  intro F M e
  have hs (b : ℝ) (hb : R + R / 2 ≤ |b|) :=
    graham_perron_shell_energy hq hχ hU hUV hX ρ ha ha' hσ hline (half_pos hR) hR hb
  have hp :=
    hs (3 * R / 2)
      (by
        rw [abs_of_pos (div_pos (mul_pos (by norm_num only) hR) zero_lt_two)]
        linarith only)
  have hn :=
    hs (-(3 * R / 2))
      (by
        rw [abs_neg, abs_of_pos (div_pos (mul_pos (by norm_num only) hR) zero_lt_two)]
        linarith only)
  change ‖∫ y in _.._, F y‖ ^ 2 ≤ _ * ∫ t in _.._, e t at hp hn
  ring_nf at hp hn ⊢
  let A := ∫ y in (-(R * 2))..(-R), F y
  let B := ∫ y in R..(R * 2), F y
  have hab := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
  dsimp only [A, B] at hab
  nlinarith only [hab, hp, hn, sq_nonneg (‖A‖ - ‖B‖)]

/-- The dyadic intervals starting at R partition its upper ray. Countable additivity
gives the sum of the complex interval integrals for every integrable function. -/
private theorem hasSum_dyadic_upper {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F) {R : ℝ}
    (hr : 0 < R) :
    let d := fun n : ℕ ↦ (2 : ℝ) ^ n * R
    HasSum (fun n ↦ ∫ y in d n..d (n + 1), F y) (∫ y in Set.Ioi R, F y) := by
  intro d
  have hm : Monotone d := fun i j hij ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num only) hij) hr.le
  have ht : Filter.Tendsto d Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hr (tendsto_pow_atTop_atTop_of_one_lt (by norm_num only))
  have hu : ¬BddAbove (Set.range d) := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := (ht.eventually (Filter.eventually_gt_atTop B)).exists
    exact hn.not_ge (hB (Set.mem_range_self n))
  have hc : (⋃ n : ℕ, Set.Ioc (d n) (d (n + 1))) = Set.Ioi R := by
    simpa only [Nat.bot_eq_zero, d, pow_zero, one_mul, Order.succ_eq_add_one] using
      iUnion_Ioc_map_succ_eq_Ioi (fun n ↦ hm (bot_le : ⊥ ≤ n)) hu
  have hd : Pairwise (Function.onFun Disjoint (fun n ↦ Set.Ioc (d n) (d (n + 1)))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (hm h)
    · exact (Set.Ioc_disjoint_Ioc_of_le (hm h)).symm
  have hs := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hd hi.integrableOn
  rw [hc] at hs
  simpa only [intervalIntegral.integral_of_le (hm (Nat.le_succ _))] using hs

/-- Pairing the negative and positive dyadic shells recovers the signed sum of both
tails. Absolute integrability allows each ray to be summed in the complex plane. -/
theorem hasSum_dyadic_ray_pair {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F) {R : ℝ} (hr : 0 < R) :
    let d := fun n : ℕ ↦ (2 : ℝ) ^ n * R
    HasSum (fun n ↦ (∫ y in (-d (n + 1))..(-d n), F y) + ∫ y in d n..d (n + 1), F y)
      ((∫ y in Set.Iic (-R), F y) + ∫ y in Set.Ioi R, F y) := by
  intro d
  have hn := hasSum_dyadic_upper hi.comp_neg hr
  simp only [intervalIntegral.integral_comp_neg, integral_comp_neg_Ioi] at hn
  exact hn.add (hasSum_dyadic_upper hi hr)

/-- A summable majorant of the square roots of the paired dyadic energy estimates
bounds the entire signed tail on the common integration line. -/
theorem graham_tail_of_shell_majorant {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (ρ : ℂ)
    {a σ R : ℝ} (ha : -1 < a) (ha' : a < 0) (hσ : 1 / 2 ≤ σ) (hline : ρ.re + a = σ) (hR : 0 < R)
    (g : ℕ → ℝ) (hg : Summable g) :
    let F := fun y : ℝ ↦ grahamPerronIntegrand χ U V X ρ (a + y * Complex.I)
    let M := fun z : ℂ ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ d * (d : ℂ) ^ (-z)
    let e := fun t : ℝ ↦ ‖χ.LFunction ⟨σ, t⟩ * M ⟨σ, t⟩‖ ^ 2
    let d := fun n : ℕ ↦ (2 : ℝ) ^ n * R
    (∀ n,
        Real.sqrt
            (2 * (((X : ℝ) ^ a / d n ^ 2) ^ 2 * d n) *
              ((∫ t in (ρ.im - 2 * d n)..(ρ.im - d n), e t) +
                ∫ t in (ρ.im + d n)..(ρ.im + 2 * d n), e t)) ≤
          g n) →
      ‖(∫ y in Set.Iic (-R), F y) + ∫ y in Set.Ioi R, F y‖ ≤ ∑' n, g n := by
  intro F M e d h
  have hi : MeasureTheory.Integrable F :=
    integrable_graham_perron_left hq hχ hU hUV hX ρ ha ha' (hline ▸ hσ)
  apply (hasSum_dyadic_ray_pair hi hR).norm_le_of_bounded hg.hasSum
  intro n
  have hd : d (n + 1) = 2 * d n := by
    dsimp only [d]; rw [pow_succ]; ring
  change ‖(∫ y in (-d (n + 1))..(-d n), F y) + ∫ y in d n..d (n + 1), F y‖ ≤ g n
  rw [hd, ← neg_mul]
  apply le_trans _ (h n)
  exact
    Real.le_sqrt_of_sq_le
      (graham_dyadic_ray_energy hq hχ hU hUV hX ρ ha ha' hσ hline
        (show 0 < d n by
          dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR))

/-- A summable bound on the weighted Euclidean norm of each shell controls the
second moment of the full tails. Taking the family norm first permits average shell
estimates even when different zeros dominate different shells. -/
private theorem shell_family_moment_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ℕ → ι → ℂ) (v : ι → ℂ) (hv : ∀ i, HasSum (fun n ↦ f n i) (v i)) {g : ℕ → ℝ}
    (hg : Summable g) (h : ∀ n, Real.sqrt (∑ i, w i * ‖f n i‖ ^ 2) ≤ g n) :
    (∑ i, w i * ‖v i‖ ^ 2) ≤ (∑' n, g n) ^ 2 := by
  let W (z : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ Real.sqrt (w i) • z i)
  have hn (z : ι → ℂ) : ‖W z‖ ^ 2 = ∑ i, w i * ‖z i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hw _)]
  have hp : HasSum (fun n i ↦ Real.sqrt (w i) • f n i) (fun i ↦ Real.sqrt (w i) • v i) :=
    Pi.hasSum.mpr fun i ↦ (hv i).const_smul _
  have hs : HasSum (fun n ↦ W (f n)) (W v) :=
    hp.mapL (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)).symm.toContinuousLinearMap
  have hb :=
    hs.norm_le_of_bounded hg.hasSum
      (fun n ↦ by simpa only [← hn, Real.sqrt_sq (norm_nonneg _)] using h n)
  rw [← hn]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- For a finite indexed family, a summable bound on the square root of the total
order-weighted product energy at each dyadic scale controls the order-weighted
second moment of the full signed tails. All characters use the same real line. -/
theorem graham_family_tail_moment {ι : Type*} [Fintype ι] {q U V X : ℕ} [NeZero q] (hq : 1 < q)
    (hU : 0 < U) (hUV : U ≤ V) (hX : 0 < X) (χ : ι → DirichletCharacter ℂ q) (ρ : ι → ℂ)
    (hχ : ∀ i, χ i ≠ 1) {a R : ℝ} (ha : 1 / 2 ≤ a) (hR : 0 < R)
    (hρ : ∀ i, a < (ρ i).re ∧ (ρ i).re ≤ 1) (g : ℕ → ℝ) (hg : Summable g) :
    let u := fun i ↦ a - (ρ i).re
    let F := fun i (y : ℝ) ↦ grahamPerronIntegrand (χ i) U V X (ρ i) (u i + y * Complex.I)
    let m := fun i ↦ (analyticOrderNatAt (χ i).completedLFunction (ρ i) : ℝ)
    let M := fun i (z : ℂ) ↦
      ∑ d ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V d : ℂ) * χ i d * (d : ℂ) ^ (-z)
    let e := fun i (t : ℝ) ↦ ‖(χ i).LFunction ⟨a, t⟩ * M i ⟨a, t⟩‖ ^ 2
    let d := fun n : ℕ ↦ (2 : ℝ) ^ n * R
    (∀ n,
        Real.sqrt
            (∑ i,
              m i *
                (2 * (((X : ℝ) ^ u i / d n ^ 2) ^ 2 * d n) *
                  ((∫ t in ((ρ i).im - 2 * d n)..((ρ i).im - d n), e i t) +
                    ∫ t in ((ρ i).im + d n)..((ρ i).im + 2 * d n), e i t))) ≤
          g n) →
      (∑ i, m i * ‖(∫ y in Set.Iic (-R), F i y) + ∫ y in Set.Ioi R, F i y‖ ^ 2) ≤
        (∑' n, g n) ^ 2 := by
  intro u F m M e d h
  have hu (i : ι) : -1 < u i ∧ u i < 0 := by
    obtain ⟨hl, hh⟩ := hρ i
    exact
      ⟨by
        dsimp only [u]; linarith only [ha, hh], sub_neg.mpr hl⟩
  have he (i : ι) : (ρ i).re + u i = a := by
    dsimp only [u]; ring
  have hi (i : ι) : MeasureTheory.Integrable (F i) :=
    integrable_graham_perron_left hq (hχ i) hU hUV hX (ρ i) (hu i).1 (hu i).2 ((he i).symm ▸ ha)
  apply
    shell_family_moment_le m (fun _ ↦ Nat.cast_nonneg _) _ _
      (fun i ↦ hasSum_dyadic_ray_pair (hi i) hR) hg
  intro n
  apply le_trans _ (h n)
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hd : d (n + 1) = 2 * d n := by
    dsimp only [d]; rw [pow_succ]; ring
  change ‖(∫ y in (-d (n + 1))..(-d n), F i y) + ∫ y in d n..d (n + 1), F i y‖ ^ 2 ≤ _
  rw [hd, ← neg_mul]
  exact
    graham_dyadic_ray_energy hq (hχ i) hU hUV hX (ρ i) (hu i).1 (hu i).2 ha (he i)
      (show 0 < d n by
        dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR)

/-- At radius d the two translated shells lie below height T+2d. Their summed
product energies cost at most twice the global product moment times a zero-count
factor depending on the original height T, uniformly in the shell radius. -/
theorem graham_shell_family_energy_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {a σ T d : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T)
    (hd : 0 ≤ d) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let H := T + 2 * d
    let N := ⌈(q : ℝ) * (1 + (a + H) / a)⌉₊
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ((∫ t in (ρ.im - 2 * d)..(ρ.im - d), f χ t) +
                ∫ t in (ρ.im + d)..(ρ.im + 2 * d), f χ t)) ≤
        (2 * B) *
          (((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2 *
            (8 * Real.pi * (6 * V + 4 * (2 + q) * H) *
              (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)))) := by
  classical
  intro S H N B M f hZ
  have hH : 1 ≤ H := by
    dsimp only [H]; linarith only [hT, hd]
  have hlog : 0 ≤ Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) :=
    Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))])
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog (Real.log_nonneg (by norm_num only)))
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (graham_product_strip_le hq hU hUV ha ha' hH)
        (mul_nonneg (by norm_num only) hB))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  have hχ' : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
  have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
  have hf : Continuous (f χ) :=
    ((((χ.differentiable_LFunction hχ').continuous.comp hz).mul hm).norm.pow 2)
  have hp (t : ℝ) : 0 ≤ f χ t := sq_nonneg _
  let I := ∫ t in (-H)..H, f χ t
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith only [hH]) (fun t _ ↦ hp t)
  have hm' := wide_window_order_le (R := T) hq hχ' (Z χ) hlo hhi (by linarith only [hT]) (hZ χ hχ) 0
  rw [Finset.filter_eq_self.mpr
      (fun ρ hρ ↦ by
        rw [sub_zero]
        linarith only [(hZ χ hχ ρ hρ).2.2.1])] at hm'
  apply
    le_trans _
      ((mul_le_mul_of_nonneg_right hm' (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hI)).trans_eq
        (show B * (2 * I) = 2 * B * I by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have ht := (hZ χ hχ ρ hρ).2.2.1
  have h₁ := neg_abs_le ρ.im
  have h₂ := le_abs_self ρ.im
  have hsub (x y : ℝ) (hx : -H ≤ x) (hxy : x ≤ y) (hy : y ≤ H) : (∫ t in x..y, f χ t) ≤ I :=
    intervalIntegral.integral_mono_interval hx hxy hy (Filter.Eventually.of_forall hp)
      (hf.intervalIntegrable _ _)
  dsimp only [H] at hsub
  rw [two_mul I]
  apply add_le_add <;> apply hsub <;> linarith only [ht, h₁, h₂, hd]

/-- The order-weighted second moment of a pair of actual Perron shells is bounded
explicitly in q, T, d, and the cutoffs. The kernel supplies a factor d⁻³. -/
theorem graham_paired_shell_moment_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T d : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hd : 0 < d) (hX : 0 < X) (has : a < σ) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let H := T + 2 * d
    let N := ⌈(q : ℝ) * (1 + (a + H) / a)⌉₊
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ‖(∫ y in (-2 * d)..(-d), F χ ρ y) + ∫ y in d..(2 * d), F χ ρ y‖ ^ 2) ≤
        (2 * ((P / d ^ 2) ^ 2 * d)) *
          ((2 * B) *
            (((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2 *
              (8 * Real.pi * (6 * V + 4 * (2 + q) * H) *
                (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  classical
  intro S H N B P F hZ
  let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
    ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
  let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
  let c := 2 * ((P / d ^ 2) ^ 2 * d)
  have hc : 0 ≤ c := by exact mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hd.le)
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left
        (graham_shell_family_energy_le hq hU hUV ha ha' hlo hhi hT hd.le Z hZ) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨hl, hh, _, _⟩ := hZ χ hχ ρ hρ
  have hχ' : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hi :=
    graham_dyadic_ray_energy hq hχ' hU hUV hX ρ (show -1 < a - ρ.re by linarith only [ha, hh])
      (sub_neg.mpr (has.trans_le hl)) ha (show ρ.re + (a - ρ.re) = a by ring) hd
  apply hi.trans
  have he :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX : (1 : ℝ) ≤ X)
      (show a - ρ.re ≤ a - σ by linarith only [hl])
  have hn (l r : ℝ) (hlr : l ≤ r) : 0 ≤ ∫ t in l..r, f χ t :=
    intervalIntegral.integral_nonneg hlr (fun _ _ ↦ sq_nonneg _)
  apply
    mul_le_mul_of_nonneg_right _
      (add_nonneg (hn _ _ (by linarith only [hd])) (hn _ _ (by linarith only [hd])))
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply mul_le_mul_of_nonneg_right _ hd.le
  exact
    pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
      (div_le_div_of_nonneg_right he (sq_nonneg d)) 2

/-- Radius-dependent part of the paired shell moment, including the rounded Abel
cutoff and the hybrid moment length at height T+2d. -/
noncomputable def shellMomentFactor (q V : ℕ) (a T d : ℝ) : ℝ :=
  let H := T + 2 * d
  let N := ⌈(q : ℝ) * (1 + (a + H) / a)⌉₊
  ((N : ℝ) ^ (1 - a)) ^ 2 * (6 * V + 4 * (2 + q) * H) / d ^ 3

/-- Doubling a positive shell radius at most halves the moment factor. The rounded
cutoff at most doubles, and its squared exponent is at most one above the critical line. -/
theorem shellMomentFactor_double (q V : ℕ) {a T d : ℝ} (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hT : 0 ≤ T)
    (hd : 0 < d) : shellMomentFactor q V a T (2 * d) ≤ shellMomentFactor q V a T d / 2 := by
  let N (r : ℝ) := ⌈(q : ℝ) * (1 + (a + (T + 2 * r)) / a)⌉₊
  have ha₀ : 0 < a := by linarith only [ha]
  have hn : N (2 * d) ≤ 2 * N d := by
    apply Nat.ceil_le.mpr
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num only : (0 : ℝ) ≤ 2))
    rw [mul_left_comm (2 : ℝ) (q : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    apply le_of_mul_le_mul_right _ ha₀
    rw [add_mul, div_mul_cancel₀ _ ha₀.ne', mul_assoc, add_mul, div_mul_cancel₀ _ ha₀.ne']
    linarith only [ha₀, hT]
  have he :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le (α := ℝ).mpr hn) (sub_nonneg.mpr ha')
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num only) (Nat.cast_nonneg _)] at he
  have hpow : ((2 : ℝ) ^ (1 - a)) ^ 2 ≤ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num only)]
    exact
      (Real.rpow_le_rpow_of_exponent_le (by norm_num only : (1 : ℝ) ≤ 2)
            (by
              push_cast; linarith only [ha] : (1 - a) * (2 : ℕ) ≤ 1)).trans_eq
        (Real.rpow_one 2)
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) he 2
  rw [mul_pow] at hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
  have hl :
    6 * (V : ℝ) + 4 * (2 + q) * (T + 2 * (2 * d)) ≤ 2 * (6 * V + 4 * (2 + q) * (T + 2 * d)) := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) V, hT, mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hT]
  have ht := add_nonneg hT (mul_nonneg zero_le_two (mul_nonneg zero_le_two hd.le))
  have hh :=
    mul_le_mul hs' hl
      (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_four (add_nonneg zero_le_two (Nat.cast_nonneg _))) ht))
      (mul_nonneg zero_le_two (sq_nonneg _))
  change _ / (2 * d) ^ 3 ≤ _ / d ^ 3 / 2
  apply (div_le_iff₀ (pow_pos (mul_pos zero_lt_two hd) _)).2
  apply hh.trans_eq
  dsimp only [N]
  rw [mul_pow, mul_left_comm (_ / d ^ 3 / 2), div_mul_eq_mul_div,
    div_mul_cancel₀ _ (pow_ne_zero 3 hd.ne')]
  ring

/-- Along the dyadic radii the square roots of the shell factors are dominated
by a geometric sequence of ratio 1/√2, uniformly for a in [1/2,1]. -/
theorem shellMomentFactor_dyadic_sum (q V : ℕ) {a T R : ℝ} (ha : 1 / 2 ≤ a) (ha' : a ≤ 1)
    (hT : 0 ≤ T) (hR : 0 < R) :
    let f := fun n : ℕ ↦ Real.sqrt (shellMomentFactor q V a T (2 ^ n * R))
    Summable f ∧
      ∑' n, f n ≤ Real.sqrt (shellMomentFactor q V a T R) * (1 - Real.sqrt (1 / 2))⁻¹ := by
  intro f
  let c := Real.sqrt (1 / 2)
  have hc : c < 1 := (Real.sqrt_lt' zero_lt_one).2 (by norm_num only)
  have h0 : 0 ≤ c := Real.sqrt_nonneg _
  have hb (n : ℕ) : f n ≤ Real.sqrt (shellMomentFactor q V a T R) * c ^ n := by
    induction n with
    | zero => simp only [f, pow_zero, one_mul, mul_one, le_refl]
    | succ n
      ih =>
      have hstep :=
        shellMomentFactor_double q V ha ha' hT
          (show 0 < (2 : ℝ) ^ n * R from mul_pos (pow_pos zero_lt_two _) hR)
      rw [show 2 * ((2 : ℝ) ^ n * R) = 2 ^ (n + 1) * R by
          rw [pow_succ]; ring] at hstep
      have hs := Real.sqrt_le_sqrt hstep
      rw [div_eq_mul_one_div, Real.sqrt_mul' _ (by norm_num only : (0 : ℝ) ≤ 1 / 2)] at hs
      rw [pow_succ, ← mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_right ih h0)
  have hg := (hasSum_geometric_of_lt_one h0 hc).mul_left (Real.sqrt (shellMomentFactor q V a T R))
  have hf := hg.summable.of_nonneg_of_le (fun n ↦ Real.sqrt_nonneg _) hb
  exact ⟨hf, (hf.tsum_le_tsum hb hg.summable).trans_eq hg.tsum_eq⟩

/-- Squaring the inverse square decay and integrating over a shell of width
`d > 0` leaves an inverse cube. This is the radial factor in both tail estimates. -/
private theorem shell_decay_sq (P : ℝ) {d : ℝ} (hd : 0 < d) :
    (P / d ^ 2) ^ 2 * d = P ^ 2 / d ^ 3 := by
  rw [div_pow, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ d 3, ← div_div,
    div_mul_cancel₀ _ hd.ne']

/-- For nonnegative counting weight and logarithm, the common tail coefficient
is nonnegative. Its only other factors are positive constants and real squares,
so the shell estimate can be compared under a square root. -/
private theorem shell_tail_coeff_nonneg (P a w : ℝ) {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) :
    0 ≤ 4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) * (w ^ 2 * (1 + v)) := by
  exact
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg _)) hB) (sq_nonneg _))
        (mul_nonneg (by norm_num only) Real.pi_pos.le))
      (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one hv))

/-- The complete signed tail moment of a finite family of nonprincipal zeros
is bounded by the first dyadic shell majorant times the squared geometric loss.
The height in the product moment is T+2R, independently of the number of shells. -/
theorem graham_family_tail_explicit_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T R : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hR : 0 < R) (hX : 0 < X) (has : a < σ) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ‖(∫ y in Set.Iic (-R), F χ ρ y) + ∫ y in Set.Ioi R, F χ ρ y‖ ^ 2) ≤
        (Real.sqrt K * (Real.sqrt (shellMomentFactor q V a T R) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
          2 := by
  classical
  intro S B P K F hZ
  let I := (χ : S) × (Z χ.val)
  have sumI (f : DirichletCharacter ℂ q → ℂ → ℝ) :
    (∑ i : I, f i.1 i.2) = ∑ χ ∈ S, ∑ ρ ∈ Z χ, f χ ρ := by
    rw [Fintype.sum_sigma]
    exact
      (Finset.sum_congr rfl (fun χ _ ↦ (Z χ.val).sum_coe_sort (f χ.val))).trans
        (S.sum_coe_sort (fun χ ↦ ∑ ρ ∈ Z χ, f χ ρ))
  let w := fun i : I ↦ (analyticOrderNatAt i.1.val.completedLFunction i.2.val : ℝ)
  let d := fun n : ℕ ↦ (2 : ℝ) ^ n * R
  let A := fun n (i : I) ↦
    (∫ y in (-d (n + 1))..(-d n), F i.1 i.2 y) + ∫ y in d n..d (n + 1), F i.1 i.2 y
  let v := fun i : I ↦ (∫ y in Set.Iic (-R), F i.1 i.2 y) + ∫ y in Set.Ioi R, F i.1 i.2 y
  have hv (i : I) : HasSum (fun n ↦ A n i) (v i) := by
    obtain ⟨hl, hh, _⟩ := hZ i.1 i.1.property i.2 i.2.property
    apply hasSum_dyadic_ray_pair _ hR
    apply integrable_graham_perron_left hq (Finset.mem_erase.mp i.1.property).1 hU hUV hX
    · linarith only [ha, hh]
    · linarith only [has, hl]
    · linarith only [ha]
  obtain ⟨hg, hsum⟩ := shellMomentFactor_dyadic_sum q V ha ha'.le (zero_le_one.trans hT) hR
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hlog : 0 ≤ Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) :=
    Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))])
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog (Real.log_nonneg (by norm_num only)))
  have hK : 0 ≤ K := by exact shell_tail_coeff_nonneg P a _ hB hV
  have hb (n : ℕ) :
    Real.sqrt (∑ i, w i * ‖A n i‖ ^ 2) ≤
      Real.sqrt K * Real.sqrt (shellMomentFactor q V a T (d n)) := by
    rw [← Real.sqrt_mul hK]
    apply Real.sqrt_le_sqrt
    have hd : 0 < d n := by
      dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR
    have hs := graham_paired_shell_moment_le hq hU hUV ha ha' hlo hhi hT hd hX has Z hZ
    have hd' : d (n + 1) = 2 * d n := by
      dsimp only [d]; rw [pow_succ]; ring
    simp only [A, w, hd', ← neg_mul]
    rw [sumI
        (fun χ ρ ↦
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ‖(∫ y in (-2 * d n)..(-d n), F χ ρ y) + ∫ y in d n..(2 * d n), F χ ρ y‖ ^ 2)]
    apply hs.trans_eq
    dsimp only [K, P, B, shellMomentFactor]
    rw [shell_decay_sq _ hd]
    ring
  have h :=
    shell_family_moment_le w (fun _ ↦ Nat.cast_nonneg _) A v hv (hg.mul_left (Real.sqrt K)) hb
  dsimp only [w, v] at h
  rw [sumI
      (fun χ ρ ↦
        (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
          ‖(∫ y in Set.Iic (-R), F χ ρ y) + ∫ y in Set.Ioi R, F χ ρ y‖ ^ 2)] at h
  apply h.trans
  rw [tsum_mul_left]
  exact
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg (fun _ ↦ Real.sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)) 2

/-- Both parts of a large Perron contour contribute explicit family moments.
The central window uses its Jensen overlap bound and the two tails use dyadic
summation, so the strip count requires no individual tail budget. -/
theorem graham_contour_family_explicit_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T R : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hR : 1 / 4 ≤ R) (hX : 0 < X) {D : ℝ} (hD : 0 ≤ D) (has : a < σ)
    (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    let C := P / ((σ - a) * a)
    let J := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + R ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y, F χ ρ y‖) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) *
          (2 * Real.pi * D) ^ 2 ≤
        2 *
          ((C ^ 2 * (2 * R)) *
              (((⌈4 * R⌉₊ : ℝ) * J) *
                (((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2 *
                  (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                    (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) +
            (Real.sqrt K * (Real.sqrt (shellMomentFactor q V a T R) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
              2) := by
  classical
  intro S B P K F C J N hZ hd
  have hr : 0 < R := by linarith only [hR]
  have hS (χ) (hχ : χ ∈ S) : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  apply
    (graham_ray_pair_energy S Z hq hU hUV hX a R D ha hr hD hS
        (fun χ hχ ρ hρ ↦ ⟨has.trans_le (hZ χ hχ ρ hρ).1, (hZ χ hχ ρ hρ).2.1⟩) hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply
    add_le_add _
      (graham_family_tail_explicit_le hq hU hUV ha ha' hlo hhi hT hr hX has Z
        (fun χ hχ ρ hρ ↦ by
          obtain ⟨hl, hh, ht, hz⟩ := hZ χ hχ ρ hρ
          exact ⟨hl, hh, by linarith only [ht, hR], hz⟩))
  let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
    ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
  let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hf (χ) (hχ : χ ∈ S) : Continuous (f χ) := by
    have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
    have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
    exact ((((χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz).mul hm).norm.pow 2)
  have hJ : 0 ≤ J :=
    div_nonneg (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
      (Real.log_nonneg (by norm_num only))
  have hw :=
    wide_window_energy_le hq S hS Z hlo hhi (zero_le_one.trans hT) hR hZ f hf
      (fun _ _ _ ↦ sq_nonneg _) _ (fun _ _ _ _ ↦ le_rfl)
  have hg :=
    hw.trans
      (mul_le_mul_of_nonneg_left (graham_product_strip_le hq hU hUV ha ha' hT)
        (mul_nonneg (Nat.cast_nonneg _) hJ))
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg C) (mul_nonneg zero_le_two hr.le)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [mul_left_comm (C ^ 2 * (2 * R))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hl := (hZ χ hχ ρ hρ).1
  have hh := (hZ χ hχ ρ hρ).2.1
  have ha₀ : 0 < a := by linarith only [ha]
  have hc : (X : ℝ) ^ (a - ρ.re) / (|a - ρ.re| * (1 + (a - ρ.re))) ≤ C := by
    apply
      div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (by linarith only [hl]))
        (mul_pos (sub_pos.mpr has) ha₀)
    rw [abs_of_neg (sub_neg.mpr (has.trans_le hl))]
    exact
      mul_le_mul (by linarith only [hl]) (by linarith only [hh]) ha₀.le (by linarith only [has, hl])
  apply
    mul_le_mul_of_nonneg_right _
      (intervalIntegral.integral_nonneg (by linarith only [hr]) (fun _ _ ↦ sq_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg zero_le_two hr.le)
  exact
    pow_le_pow_left₀
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (abs_nonneg _) (by linarith only [ha₀, hh])))
      hc 2

/-- The two detector branches bound the total order without an individual tail hypothesis.
The polynomial uses the harmonic coefficient estimate and the contour uses averaged tails. -/
theorem graham_strip_average_le {q U V X k : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hp : Z 1 = ∅)
    (hZ : ∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let C := P / ((σ - a) * a)
    let J := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let E := (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let C₀ := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      (((k : ℝ) + 1) * (J * (C₀ * E) + 2 * (1 / 4 : ℝ) ^ 2 * (J * (C₀ * (Real.log X ^ 2 * E))))) /
          w +
        (2 *
            ((C ^ 2 * (2 * r)) *
                (((⌈4 * r⌉₊ : ℝ) * J) *
                  (((N : ℝ) ^ (1 - a) * (1 + (1 - a)⁻¹)) ^ 2 *
                    (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                      (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) +
              (Real.sqrt K *
                  (Real.sqrt (shellMomentFactor q V a T r) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
                2)) /
          (2 * Real.pi * D) ^ 2 := by
  classical
  intro D B P K C J N A₀ E w C₀
  let small (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
    ‖(2 * Real.pi : ℝ)⁻¹ •
          ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)‖ <
      D
  let A χ := (Z χ).filter (small χ)
  let L χ := (Z χ).filter (fun ρ ↦ ¬small χ ρ)
  let m (χ : DirichletCharacter ℂ q) (ρ : ℂ) := (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
  have hX := hU.trans_le (hUV.le.trans hVX)
  have hX' : 1 < X := lt_of_le_of_lt hU (hUV.trans_le hVX)
  have hD : 0 < D :=
    div_pos
      (mul_pos (Real.log_pos ((one_lt_div (by exact_mod_cast hU)).2 (by exact_mod_cast hUV)))
        (sub_pos.mpr
          ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hX'))).2 (by exact_mod_cast hX'))))
      (by norm_num only)
  have hs :=
    graham_small_contour_family_le hq hU hUV hVX hk T (1 / 4) σ hT (by norm_num only) le_rfl hlo hhi
      A (by simp only [A, hp, Finset.filter_empty])
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact ⟨h₁, h₂, by linarith only [h₃, hr], h₄⟩)
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, _⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact
          ⟨a - ρ.re, by linarith only [ha, h₂], by linarith only [has, h₁], by linarith only [ha],
            (Finset.mem_filter.mp hρ).2⟩)
  have hl :=
    graham_contour_family_explicit_le hq hU hUV.le ha (has.trans_le hhi) hlo hhi hT hr hX hD.le has
      L (fun χ _ ρ hρ ↦ hZ χ ρ (Finset.mem_filter.mp hρ).1)
      (fun _ _ _ hρ ↦ le_of_not_gt (Finset.mem_filter.mp hρ).2)
  have hpart : (∑ χ, ∑ ρ ∈ A χ, m χ ρ) + (∑ χ, ∑ ρ ∈ L χ, m χ ρ) = ∑ χ, ∑ ρ ∈ Z χ, m χ ρ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ (Z χ).sum_filter_add_sum_filter_not (small χ) (m χ)
  have he := Finset.sum_erase_add Finset.univ (fun χ ↦ ∑ ρ ∈ L χ, m χ ρ) (Finset.mem_univ 1)
  simp only [L, hp, Finset.filter_empty, Finset.sum_empty, add_zero] at he
  change (∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ L χ, m χ ρ) * (2 * Real.pi * D) ^ 2 ≤ _ at hl
  rw [he] at hl
  rw [← hpart]
  refine
    add_le_add
      ((le_div_iff₀
            (show 0 < w by
              exact mul_pos (by norm_num only) (pow_pos (div_pos hD (Nat.cast_add_one_pos k)) _))).2
        ?_)
      ((le_div_iff₀ (pow_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hD) _)).2 hl)
  dsimp only [w]
  rw [mul_left_comm]
  apply hs.trans
  obtain ⟨he', hd'⟩ :=
    graham_smoothed_energy_le hU hUV.le (hUV.le.trans hVX) (by linarith only [hlo] : 1 / 2 < σ)
  have hJ : 0 ≤ J :=
    div_nonneg (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
      (Real.log_nonneg (by norm_num only))
  have hC : 0 ≤ C₀ := by
    dsimp only [C₀]; exact fixed_sieve_nonneg q X (zero_le_one.trans hT)
  apply mul_le_mul_of_nonneg_left _ ((Nat.cast_add_one_pos k).le)
  exact
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hC) hJ)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hC) hJ)
        (mul_nonneg zero_le_two (sq_nonneg _)))

/-- The length powers in the harmonic polynomial and Abel product moment cannot
both be smaller than H^(4(1-σ)). Split at X=H², using U≤X and H≤N. -/
theorem strip_moment_power_floor {H U X N a σ : ℝ} (hH : 1 ≤ H) (hU : 0 < U) (hUX : U ≤ X)
    (hN : H ≤ N) (ha : 1 / 2 ≤ a) (has : a ≤ σ) (hs : σ ≤ 1) :
    H ^ (4 * (1 - σ)) ≤
      max (X * (U * U ^ (-2 * σ))) ((X ^ (a - σ)) ^ 2 * ((N ^ (1 - a)) ^ 2 * H)) := by
  have hp := zero_lt_one.trans_le hH
  have hx := hU.trans_le hUX
  have hhalf := ha.trans has
  by_cases h : H ^ (2 : ℕ) ≤ X
  · apply le_trans _ (le_max_left _ _)
    have he : H ^ (4 * (1 - σ)) = (H ^ (2 : ℕ)) ^ (2 - 2 * σ) := by
      rw [← Real.rpow_natCast H 2, ← Real.rpow_mul hp.le]
      congr 1
      push_cast
      ring
    rw [he]
    apply (Real.rpow_le_rpow (sq_nonneg H) h (by linarith only [hs])).trans
    have hu := Real.rpow_le_rpow_of_nonpos hU hUX (by linarith only [hhalf] : 1 - 2 * σ ≤ 0)
    calc
      X ^ (2 - 2 * σ) = X * X ^ (1 - 2 * σ) := by
        rw [mul_comm X, ← Real.rpow_add_one hx.ne']
        congr 1
        ring
      _ ≤ X * U ^ (1 - 2 * σ) := mul_le_mul_of_nonneg_left hu hx.le
      _ = X * (U * U ^ (-2 * σ)) := by rw [sub_eq_add_neg, Real.rpow_add hU, Real.rpow_one, neg_mul]
  · apply le_trans _ (le_max_right _ _)
    have hx' := Real.rpow_le_rpow_of_nonpos hx (le_of_not_ge h) (sub_nonpos.mpr has)
    have hn := Real.rpow_le_rpow hp.le hN (sub_nonneg.mpr (has.trans hs))
    apply
      le_trans _
        (mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg H) _) hx' 2)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hn 2) hp.le)
          (mul_nonneg (sq_nonneg _) hp.le) (sq_nonneg _))
    rw [← Real.rpow_natCast H 2, ← Real.rpow_mul hp.le, ← Real.rpow_natCast _ 2, ←
      Real.rpow_mul hp.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le, ←
      Real.rpow_add_one hp.ne', ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hH
    push_cast
    linarith only [ha]

/-- For the actual integer Abel cutoff, the two powers in the averaged strip
estimate already cost (qT)^(4(1-σ)), for every choice of admissible lengths. -/
theorem graham_strip_power_floor {q U X : ℕ} (hq : 0 < q) (hU : 0 < U) (hUX : U ≤ X) {T a σ : ℝ}
    (hT : 1 ≤ T) (ha : 1 / 2 ≤ a) (has : a ≤ σ) (hs : σ ≤ 1) :
    let H := (q : ℝ) * T
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    H ^ (4 * (1 - σ)) ≤
      max ((X : ℝ) * (U * (U : ℝ) ^ (-2 * σ)))
        (((X : ℝ) ^ (a - σ)) ^ 2 * (((N : ℝ) ^ (1 - a)) ^ 2 * H)) := by
  intro H N
  have ha₀ : 0 < a := by linarith only [ha]
  apply
    strip_moment_power_floor (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq) hT)
      (Nat.cast_pos.mpr hU) (Nat.cast_le.mpr hUX) _ ha has hs
  apply le_trans _ (Nat.le_ceil _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  have ht := mul_le_of_le_one_right (zero_le_one.trans hT) (has.trans hs)
  have hdiv : T ≤ (a + T) / a := (le_div_iff₀ ha₀).2 (by linarith only [ht, ha₀])
  linarith only [hdiv]

/-- At every fixed σ below one and positive fixed T, the power floor of the
averaged estimate eventually exceeds any constant times the requested density power. -/
theorem strip_average_power_exceeds_target {σ T : ℝ} (hs : σ < 1) (hT : 1 ≤ T) (C : ℝ) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ U X : ℕ,
        ∀ a : ℝ,
          0 < U →
            U ≤ X →
              1 / 2 ≤ a →
                a ≤ σ →
                  let H := (q : ℝ) * T
                  let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
                  C * H ^ ((2401 / 1000 : ℝ) * (1 - σ)) <
                    max ((X : ℝ) * (U * (U : ℝ) ^ (-2 * σ)))
                      (((X : ℝ) ^ (a - σ)) ^ 2 * (((N : ℝ) ^ (1 - a)) ^ 2 * H)) := by
  let β := (2401 / 1000 : ℝ) * (1 - σ)
  have he : 0 < 4 * (1 - σ) - β := by
    dsimp only [β]; linarith only [hs]
  have ht :=
    (tendsto_rpow_atTop he).comp
      (Filter.Tendsto.atTop_mul_const (zero_lt_one.trans_le hT)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually (Filter.eventually_gt_atTop C),
    Filter.eventually_gt_atTop (0 : ℕ)] with q hq hpos
  intro U X a hU hUX ha has H N
  have hp : 0 < H := mul_pos (Nat.cast_pos.mpr hpos) (zero_lt_one.trans_le hT)
  change C < H ^ (4 * (1 - σ) - β) at hq
  have h := mul_lt_mul_of_pos_right hq (Real.rpow_pos_of_pos hp β)
  rw [← Real.rpow_add hp, sub_add_cancel] at h
  exact h.trans_le (graham_strip_power_floor hpos hU hUX hT ha has hs.le)

/-- On a finite family of nonprincipal characters, the squared product mean is
bounded by the product of the two fourth moments. Integrating a square with a
common real parameter gives Cauchy--Schwarz across both height and character. -/
theorem graham_product_fourth_moments {q : ℕ} [NeZero q] (U V : ℕ) (a T : ℝ) (hT : 0 ≤ T)
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖L χ t * M χ t‖ ^ 2) ^ 2 ≤
      (∑ χ ∈ S, ∫ t in (-T)..T, ‖L χ t‖ ^ 4) * (∑ χ ∈ S, ∫ t in (-T)..T, ‖M χ t‖ ^ 4) := by
  intro L M
  let A := ∑ χ ∈ S, ∫ t in (-T)..T, ‖L χ t‖ ^ 4
  let B := ∑ χ ∈ S, ∫ t in (-T)..T, ‖M χ t‖ ^ 4
  let P := ∑ χ ∈ S, ∫ t in (-T)..T, ‖L χ t * M χ t‖ ^ 2
  change P ^ 2 ≤ A * B
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have h (k : ℝ) : 2 * k * P ≤ k ^ 2 * A + B := by
    dsimp only [P, A, B]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun χ hχ ↦ ?_
    have hl : Continuous (L χ) := (χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz
    have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
    have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ←
      intervalIntegral.integral_add (f := fun t ↦ k ^ 2 * ‖L χ t‖ ^ 4) (g := fun t ↦ ‖M χ t‖ ^ 4)
        ((continuous_const.mul (hl.norm.pow 4)).intervalIntegrable _ _)
        ((hm.norm.pow 4).intervalIntegrable _ _)]
    apply
      intervalIntegral.integral_mono_on (neg_le_self hT)
        ((continuous_const.mul ((hl.mul hm).norm.pow 2)).intervalIntegrable _ _)
        (((continuous_const.mul (hl.norm.pow 4)).add (hm.norm.pow 4)).intervalIntegrable _ _)
    intro t _
    change 2 * k * ‖L χ t * M χ t‖ ^ 2 ≤ k ^ 2 * ‖L χ t‖ ^ 4 + ‖M χ t‖ ^ 4
    rw [norm_mul]
    nlinarith only [sq_nonneg (k * ‖L χ t‖ ^ 2 - ‖M χ t‖ ^ 2)]
  have hA : 0 ≤ A :=
    Finset.sum_nonneg fun χ _ ↦
      intervalIntegral.integral_nonneg (neg_le_self hT) (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  rcases hA.eq_or_lt with he | hp
  · by_cases hP : P = 0
    · rw [← he, hP, zero_pow (by decide : 2 ≠ 0), zero_mul]
    · have hh := h ((B + 1) / P)
      rw [← he, mul_zero, zero_add, mul_assoc, div_mul_cancel₀ _ hP] at hh
      have hb := h 0
      nlinarith only [hh, hb]
  · have hh := h (P / A)
    have he := div_mul_cancel₀ P hp.ne'
    nlinarith only [mul_le_mul_of_nonneg_right hh hp.le, congrArg (fun z : ℝ ↦ z ^ 2) he,
      congrArg (fun z : ℝ ↦ z * P) he]

/-- The central product energy summed over zeros is bounded by the Jensen overlap
factor times the geometric mean of the global L-function and mollifier fourth moments. -/
theorem graham_window_fourth_moments {q : ℕ} [NeZero q] (hq : 1 < q) (U V : ℕ) (a : ℝ)
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 0 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          ((∑ χ ∈ S, ∫ t in (-T)..T, ‖L χ t‖ ^ 4) * (∑ χ ∈ S, ∫ t in (-T)..T, ‖M χ t‖ ^ 4)) := by
  intro L M B
  let f := fun χ (t : ℝ) ↦ ‖L χ t * M χ t‖ ^ 2
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hf (χ) (hχ : χ ∈ S) : Continuous (f χ) := by
    have hl : Continuous (L χ) := (χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz
    have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
    have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
    exact (hl.mul hm).norm.pow 2
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply
    (wide_window_energy_le hq S hS Z hlo hhi hT hr hZ f hf (fun _ _ _ ↦ sq_nonneg _) _
        (fun _ _ _ _ ↦ le_rfl)).trans
  exact
    mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (graham_product_fourth_moments U V a T hT S hS)) hB

/-- On a line with real part in [0,1), the absolute Graham sum costs the
logarithmic cutoff width times the integral of the decreasing power. -/
theorem graham_mollifier_strip_norm {q U V : ℕ} (χ : DirichletCharacter ℂ q) (hU : 0 < U)
    (hUV : U ≤ V) (z : ℂ) (ha : 0 ≤ z.re) (ha' : z.re < 1) :
    ‖∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-z)‖ ≤
      Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - z.re) / (1 - z.re)) := by
  have hl := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hU)).2 (Nat.cast_le.mpr hUV))
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (prefix_rpow_le_integral V ha ha') hl)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
  have he := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr h₁) (-z)
  simp only [Complex.ofReal_natCast, Complex.neg_re] at he
  rw [norm_mul, norm_mul, he, Complex.norm_real, Real.norm_eq_abs]
  exact
    mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
        (Arithmetic.abs_grahamWeight_le hU hUV h₁ h₂))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The fourth moment over any subfamily is bounded by the hybrid second moment
times the squared strip bound for the mollifier. -/
theorem graham_mollifier_fourth_le {q U V : ℕ} [NeZero q] (hU : 0 < U) (hUV : U ≤ V) {a T : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a < 1) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) :
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖M χ t‖ ^ 4) ≤
      B ^ 2 *
        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))) := by
  intro M B
  have ht := neg_le_self (zero_le_one.trans hT)
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hs :=
    Finset.sum_le_univ_sum_of_nonneg (s := S)
      (fun χ ↦
        intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht
          (fun t _ ↦ sq_nonneg ‖M χ t‖))
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (hs.trans (graham_mollifier_hybrid_le hU hUV ha hT)) (sq_nonneg B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
  have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
  rw [← intervalIntegral.integral_const_mul]
  apply
    intervalIntegral.integral_mono_on ht ((hm.norm.pow 4).intervalIntegrable _ _)
      ((continuous_const.mul (hm.norm.pow 2)).intervalIntegrable _ _)
  intro t _
  have hb :=
    graham_mollifier_strip_norm χ hU hUV (⟨a, t⟩ : ℂ) (show 0 ≤ a by linarith only [ha]) ha'
  change ‖M χ t‖ ^ 4 ≤ B ^ 2 * ‖M χ t‖ ^ 2
  calc
    _ = ‖M χ t‖ ^ 2 * ‖M χ t‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)

/-- The zero-weighted central window depends only on the L-function fourth moment
once the Graham mollifier moment is bounded in terms of its cutoffs. -/
theorem graham_window_of_L_fourth {q : ℕ} [NeZero q] (hq : 1 < q) {U V : ℕ} (hU : 0 < U)
    (hUV : U ≤ V) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (S : Finset (DirichletCharacter ℂ q))
    (hS : ∀ χ ∈ S, χ ≠ 1) (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          ((∑ χ ∈ S, ∫ t in (-T)..T, ‖L χ t‖ ^ 4) *
            (W ^ 2 *
              (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  intro L M B W
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply (graham_window_fourth_moments hq U V a S hS Z hlo hhi (zero_le_one.trans hT) hr hZ).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hB
  apply mul_le_mul_of_nonneg_left (graham_mollifier_fourth_le hU hUV ha ha' hT S)
  exact
    Finset.sum_nonneg fun χ _ ↦
      intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hT))
        (fun t _ ↦ pow_nonneg (norm_nonneg _) _)

/-- The fourth moment of nonprincipal L-values on a finite height interval is
bounded by the fourth moment of their prefixes plus the integrated Abel remainder.
The cutoff can be chosen independently of the conductor-height factor. -/
theorem LFunction_fourth_prefix_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let E := q * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 * ((∑ χ ∈ S, ∫ t in (-T)..T, ‖P χ t‖ ^ 4) + S.card * (2 * T * E ^ 4)) := by
  intro P E
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hlocal (χ) (hχ : χ ∈ S) :
    (∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 * ((∫ t in (-T)..T, ‖P χ t‖ ^ 4) + (T - -T) * E ^ 4) := by
    have hp : Continuous (P χ) := by
      apply continuous_finsetSum
      intro n hn
      exact
        continuous_const.mul
          ((continuous_const_cpow'
                (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1))).comp
            hz.neg)
    have hl := ((χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz).norm.pow 4
    have hc : (T - -T) * E ^ 4 = ∫ _ : ℝ in (-T)..T, E ^ 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hc, ←
      intervalIntegral.integral_add (f := fun t ↦ ‖P χ t‖ ^ 4) (g := fun _ ↦ E ^ 4)
        ((hp.norm.pow 4).intervalIntegrable _ _) intervalIntegrable_const,
      ← intervalIntegral.integral_const_mul]
    apply
      intervalIntegral.integral_mono_on (neg_le_self hT) (hl.intervalIntegrable _ _)
        ((continuous_const.mul ((hp.norm.pow 4).add continuous_const)).intervalIntegrable _ _)
    intro t ht
    let z : ℂ := ⟨a, t⟩
    have hb : ‖P χ t - χ.LFunction z‖ ≤ E := by
      apply (norm_partial_sub_LFunction_le hq (hS χ hχ) (s := z) ha hN).trans
      apply
        mul_le_mul_of_nonneg_left _
          (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ ha.le
      apply (Complex.norm_le_abs_re_add_abs_im z).trans
      change |a| + |t| ≤ a + T
      rw [abs_of_pos ha]
      exact add_le_add_right (abs_le.mpr ht) a
    have h := norm_sub_le (P χ t) (P χ t - χ.LFunction z)
    rw [sub_sub_cancel] at h
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add le_rfl hb)) 4
    change ‖χ.LFunction z‖ ^ 4 ≤ 8 * (‖P χ t‖ ^ 4 + E ^ 4)
    apply h₁.trans
    nlinarith only [sq_nonneg (‖P χ t‖ ^ 2 - E ^ 2), sq_nonneg ((‖P χ t‖ - E) * ‖P χ t‖),
      sq_nonneg ((‖P χ t‖ - E) * E)]
  apply (Finset.sum_le_sum hlocal).trans_eq
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The fourth moment window weight is nonnegative for nonnegative height
and logarithm of the cutoff. The sieve factor multiplies two squares and
the shifted logarithm, allowing comparison of the fourth moments. -/
private theorem fourth_window_nonneg (q V : ℕ) (x y : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hV : 0 ≤ Real.log V) :
    0 ≤
      x ^ 2 *
        (8 * Real.pi * (6 * (V : ℝ) + 4 * (2 + (q : ℝ)) * T) * (y ^ 2 * (1 + Real.log V))) := by
  exact
    mul_nonneg (sq_nonneg x)
      (mul_nonneg (fixed_sieve_nonneg q V hT)
        (mul_nonneg (sq_nonneg y) (add_nonneg zero_le_one hV)))

/-- Replacing L by its length-N prefix in the fourth-moment window estimate
leaves one finite polynomial fourth moment and an explicit uniform truncation error. -/
theorem graham_window_prefix_fourth {q : ℕ} [NeZero q] (hq : 1 < q) {N U V : ℕ} (hN : 0 < N)
    (hU : 0 < U) (hUV : U ≤ V) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1)
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let E := q * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          ((8 * ((∑ χ ∈ S, ∫ t in (-T)..T, ‖P χ t‖ ^ 4) + S.card * (2 * T * E ^ 4))) *
            (W ^ 2 *
              (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  intro L M B W P E
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply (graham_window_of_L_fourth hq hU hUV ha ha' S hS Z hlo hhi hT hr hZ).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hB
  exact
    mul_le_mul_of_nonneg_right
      (LFunction_fourth_prefix_le hq hN (by linarith only [ha]) (zero_le_one.trans hT) S hS)
      (fourth_window_nonneg q V _ _ (zero_le_one.trans hT) hV)

/-- Number of ordered factorizations k=mn with both factors in [1,N].
These are the coefficients of the squared length-N prefix. -/
def prefixPairCount (N k : ℕ) : ℕ :=
  (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 * p.2 = k)).card

/-- Squaring a character prefix gives a polynomial of length N² with truncated
divisor coefficients, by grouping the two factors at their product. -/
theorem prefix_sq_eq_pair_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 (N ^ 2), (prefixPairCount N k : ℂ) * (χ k * (k : ℂ) ^ (-s)) := by
  let S := Finset.Icc 1 N
  let f (k : ℕ) := χ k * (k : ℂ) ^ (-s)
  have hm (m n : ℕ) : f m * f n = f (m * n) := by
    simp only [f, Nat.cast_mul, map_mul, Complex.natCast_mul_cpow]
    ring
  have hmap (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) : p.1 * p.2 ∈ Finset.Icc 1 (N ^ 2) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact
      Finset.mem_Icc.mpr
        ⟨Nat.mul_pos (Finset.mem_Icc.mp h₁).1 (Finset.mem_Icc.mp h₂).1,
          (Nat.mul_le_mul (Finset.mem_Icc.mp h₁).2 (Finset.mem_Icc.mp h₂).2).trans_eq (sq N).symm⟩
  change (∑ n ∈ S, f n) ^ 2 = _
  rw [sq, Finset.sum_mul_sum]
  simp only [hm]
  rw [← Finset.sum_product S S (fun p ↦ f (p.1 * p.2)), ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    _ = ∑ _p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2 = k), f k :=
      Finset.sum_congr rfl fun p hp ↦ congrArg f (Finset.mem_filter.mp hp).2
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, prefixPairCount, S, f]

/-- At fixed modulus the fourth moment of all length-N character prefixes is bounded
by the hybrid mean-square length factor at N² times the squared pair-count energy. -/
theorem prefix_fourth_hybrid_le {q : ℕ} [NeZero q] (N : ℕ) (a T : ℝ) (hT : 1 ≤ T) :
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let b := fun n : ℕ ↦ (prefixPairCount N n : ℂ) * (n : ℂ) ^ (-(a : ℂ))
    (∑ χ, ∫ t in (-T)..T, ‖P χ t‖ ^ 4) ≤
      8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
        ∑ n ∈ Finset.Icc 1 (N ^ 2), ‖b n‖ ^ 2 := by
  intro P b
  let S := Finset.Icc 1 (N ^ 2)
  have he (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (P χ t) ^ 2 = hybridDirichletPoly S (fun n ↦ b n * χ n) t := by
    rw [show P χ t ^ 2 = _ from prefix_sq_eq_pair_sum χ N ⟨a, t⟩, hybridDirichletPoly]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    have hz : -(⟨a, t⟩ : ℂ) = -(a : ℂ) + (-(t : ℂ) * Complex.I) := by
      apply Complex.ext <;>
        simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          neg_zero, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    rw [hz, Complex.cpow_add _ _ h₀, Complex.cpow_def_of_ne_zero h₀ (-(t : ℂ) * Complex.I), ←
      Complex.natCast_log]
    dsimp only [b]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    ring_nf
  have hn (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖P χ t‖ ^ 4 = ‖hybridDirichletPoly S (fun n ↦ b n * χ n) t‖ ^ 2 := by
    rw [← he, norm_pow]
    ring
  simp only [hn]
  exact fixed_level_hybrid_le S (fun n hn ↦ Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hn)) T hT b

/-- A fourth-moment bound for nonprincipal L-values with only a finite arithmetic
energy and the explicit Abel truncation error on its right-hand side. -/
theorem LFunction_fourth_hybrid_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 0 < a) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    let E := q * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let b := fun n : ℕ ↦ (prefixPairCount N n : ℂ) * (n : ℂ) ^ (-(a : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            (∑ n ∈ Finset.Icc 1 (N ^ 2), ‖b n‖ ^ 2) +
          S.card * (2 * T * E ^ 4)) := by
  intro E b
  apply (LFunction_fourth_prefix_le hq hN ha (zero_le_one.trans hT) S hS).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  refine add_le_add ?_ le_rfl
  apply le_trans _ (prefix_fourth_hybrid_le N a T hT)
  exact
    Finset.sum_le_univ_sum_of_nonneg fun χ ↦
      intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hT))
        (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)

/-- Projecting a truncated factorization onto its positive first factor injects
the fiber into the divisors of k at most N. The short-divisor second moment then
bounds all coefficient-square prefixes by a harmonic cube times their length. -/
theorem prefixPairCount_square_sum_le (N X : ℕ) :
    (∑ k ∈ Finset.Ioc 0 X, (prefixPairCount N k : ℝ) ^ 2) ≤
      X * (∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 := by
  apply le_trans _ (Arithmetic.short_divisor_count_square_le X N)
  refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) 2
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm).1, ⟨p.2, he.symm⟩⟩
  · intro p hp q hq he
    obtain ⟨hm, hmul⟩ := Finset.mem_filter.mp hp
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).1
    exact hmul.trans (he ▸ (Finset.mem_filter.mp hq).2.symm)

/-- At real part at least one half, partial summation bounds the squared
coefficients of the length-N² polynomial by a product of harmonic sums. -/
theorem prefix_pair_energy_le (N : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) :
    (∑ k ∈ Finset.Icc 1 (N ^ 2), ‖(prefixPairCount N k : ℂ) * (k : ℂ) ^ (-(a : ℂ))‖ ^ 2) ≤
      (∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ)) := by
  let A := (∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3
  have hw (k : ℕ) (hk : 0 < k) : (1 / ((max 1 k : ℕ) : ℝ)) = 1 / (k : ℝ) := by rw [max_eq_right hk]
  let v (k : ℕ) : ℝ := 1 / ((max 1 k : ℕ) : ℝ)
  have hv (k : ℕ) (_ : 0 ≤ k) : v (k + 1) ≤ v k :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
      (Nat.cast_le.mpr (max_le_max_left 1 (Nat.le_succ k)))
  have hh :=
    weighted_tail_of_prefix (fun k ↦ (prefixPairCount N k : ℝ) ^ 2) v 0 A 0 hv
      (fun k ↦ by
        dsimp only [v]; exact div_nonneg zero_le_one (Nat.cast_nonneg _))
      (fun k ↦ sq_nonneg _)
      (fun n ↦ by simpa only [A, add_zero, mul_comm A] using prefixPairCount_square_sum_le N n)
      (N ^ 2) (Nat.zero_le _)
  have hset : Finset.Ioc 0 (N ^ 2) = Finset.Icc 1 (N ^ 2) := by
    ext k; exact Iff.rfl
  rw [hset] at hh
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul, zero_add] at hh
  have hv' : (∑ k ∈ Finset.Icc 1 (N ^ 2), v k) = ∑ k ∈ Finset.Icc 1 (N ^ 2), 1 / (k : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ hw k (Finset.mem_Icc.mp hk).1
  rw [hv'] at hh
  apply le_trans _ hh
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk₀ := (Finset.mem_Icc.mp hk).1
  have hp := Nat.cast_pos (α := ℝ).mpr hk₀
  have hn := Complex.norm_cpow_eq_rpow_re_of_pos hp (-(a : ℂ))
  simp only [Complex.ofReal_natCast, Complex.neg_re, Complex.ofReal_re] at hn
  rw [norm_mul, Complex.norm_natCast, hn, mul_pow, ← Real.rpow_mul_natCast hp.le]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show v k = 1 / (k : ℝ) from hw k hk₀, one_div, ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk₀)
  push_cast
  linarith only [ha]

/-- For a≥1/2 the finite polynomial energy contributes only logarithms. The two
remaining costs are the hybrid length N²+qT and the fourth power of the Abel error. -/
theorem LFunction_fourth_log_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 1 / 2 ≤ a) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    let E := q * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((1 + Real.log N) ^ 3 * (1 + Real.log (N ^ 2 : ℕ))) +
          S.card * (2 * T * E ^ 4)) := by
  intro E
  have hh (n : ℕ) : (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)) ≤ 1 + Real.log n := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_le_one_add_log n
  have hn := fixed_harmonic_nonneg
  apply (LFunction_fourth_hybrid_le hq hN (by linarith only [ha]) hT S hS).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (fixed_sieve_nonneg q (N ^ 2) (zero_le_one.trans hT))
  exact
    (prefix_pair_energy_le N ha).trans
      (mul_le_mul (pow_le_pow_left₀ (hn N) (hh N) 3) (hh (N ^ 2)) (hn (N ^ 2))
        (pow_nonneg ((hn N).trans (hh N)) 3))

/-- Choose the fourth-moment truncation length by balancing its square against
the fourth power of the Abel error. Rounding up increases the length square
by at most a factor four and can only decrease the remainder. -/
theorem LFunction_fourth_balanced_le {q : ℕ} [NeZero q] (hq : 1 < q) {a T : ℝ} (ha : 1 / 2 ≤ a)
    (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    let Q := (q : ℝ) * (1 + (a + T) / a)
    let Y := max 1 (S.card * (2 * T * Q ^ 4))
    let x := Y ^ (1 / (2 + 4 * a))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 *
        (8 * Real.pi * (24 * x ^ 2 + 4 * (2 + q) * T) *
            ((1 + Real.log (2 * x)) ^ 3 * (1 + Real.log ((2 * x) ^ 2))) +
          x ^ 2) := by
  intro Q Y x
  let N := ⌈x⌉₊
  have hy : 1 ≤ Y := le_max_left _ _
  have he : 0 < 2 + 4 * a := by linarith only [ha]
  have hx : 1 ≤ x := Real.one_le_rpow hy (one_div_nonneg.mpr he.le)
  have hx' := zero_lt_one.trans_le hx
  have hn : x ≤ (N : ℝ) := Nat.le_ceil x
  have hn' : (N : ℝ) ≤ 2 * x := by
    have ht := Nat.ceil_lt_add_one hx'.le
    linarith only [ht, hx]
  have hN : 0 < N := Nat.ceil_pos.mpr hx'
  have hl := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hN)
  have hl₂ := Real.log_nonneg (one_le_pow₀ (Nat.one_le_cast (α := ℝ).mpr hN) (n := 2))
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) N) hn' 2
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hN) hn'
  have hlog' := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hN) 2) hsq
  have hbase : x ^ (2 + 4 * a : ℝ) = Y := by
    dsimp only [x]
    rw [← Real.rpow_mul (zero_le_one.trans hy), one_div_mul_cancel he.ne', Real.rpow_one]
  have herr : Y * (N : ℝ) ^ (-4 * a) ≤ x ^ 2 := by
    apply
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx' hn (by linarith only [ha]))
          (zero_le_one.trans hy)).trans_eq
    rw [← hbase, ← Real.rpow_add hx']
    convert Real.rpow_natCast x 2 using 2
    push_cast
    ring
  apply (LFunction_fourth_log_le hq hN ha hT S hS).trans
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply add_le_add
  · apply
      mul_le_mul _ _
        (mul_nonneg (pow_nonneg (add_nonneg zero_le_one hl) _) (add_nonneg zero_le_one hl₂))
        (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
          (add_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _))
            (mul_nonneg (mul_nonneg zero_le_four (add_nonneg zero_le_two (Nat.cast_nonneg _)))
              (zero_le_one.trans hT))))
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num only) Real.pi_pos.le)
      linarith only [hsq]
    · exact
        mul_le_mul (pow_le_pow_left₀ (by linarith only [hl]) (add_le_add_right hlog 1) 3)
          (add_le_add_right hlog' 1) (by linarith only [hl₂])
          (pow_nonneg (by linarith only [hl, hlog]) 3)
  · apply le_trans _ herr
    have h :=
      mul_le_mul_of_nonneg_right (le_max_right 1 (S.card * (2 * T * Q ^ 4)))
        (Real.rpow_nonneg (Nat.cast_nonneg N) (-4 * a))
    apply le_of_eq_of_le _ h
    rw [show -4 * a = -a * (4 : ℕ) by
        push_cast; ring,
      Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    dsimp only [Q]
    dsimp only [N]
    ring

/-- With the balanced integer cutoff, both fourth moments in the central-window
estimate are explicit in the height, modulus, family size, and mollifier cutoffs. -/
theorem graham_window_balanced_le {q : ℕ} [NeZero q] (hq : 1 < q) {U V : ℕ} (hU : 0 < U)
    (hUV : U ≤ V) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (S : Finset (DirichletCharacter ℂ q))
    (hS : ∀ χ ∈ S, χ ≠ 1) (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let Q := (q : ℝ) * (1 + (a + T) / a)
    let Y := max 1 (S.card * (2 * T * Q ^ 4))
    let x := Y ^ (1 / (2 + 4 * a))
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          ((8 *
              (8 * Real.pi * (24 * x ^ 2 + 4 * (2 + q) * T) *
                  ((1 + Real.log (2 * x)) ^ 3 * (1 + Real.log ((2 * x) ^ 2))) +
                x ^ 2)) *
            (W ^ 2 *
              (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  intro L M B W Q Y x
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply (graham_window_of_L_fourth hq hU hUV ha ha' S hS Z hlo hhi hT hr hZ).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hB
  exact
    mul_le_mul_of_nonneg_right (LFunction_fourth_balanced_le hq ha hT S hS)
      (fourth_window_nonneg q V _ _ (zero_le_one.trans hT) hV)

/-- For windows contained in height T, the first tail shell retains the Abel
conductor power even after replacing the central estimate by a fourth moment. -/
theorem shellMomentFactor_lower (q V : ℕ) {a T r : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hT : 1 ≤ T)
    (hr : 0 < r) (hrt : r ≤ T) :
    let N := ⌈(q : ℝ) * (1 + (a + T) / a)⌉₊
    ((N : ℝ) ^ (1 - a)) ^ 2 * (q * T) ≤ T ^ 3 * shellMomentFactor q V a T r := by
  intro N
  let M := ⌈(q : ℝ) * (1 + (a + (T + 2 * r)) / a)⌉₊
  have hn : N ≤ M :=
    Nat.ceil_mono
      (mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hr]) ha.le) 1)
        (Nat.cast_nonneg q))
  have hl : (q : ℝ) * T ≤ 6 * V + 4 * (2 + q) * (T + 2 * r) := by
    nlinarith only [hT, hr, Nat.cast_nonneg (α := ℝ) V,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (zero_le_one.trans hT),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hr.le]
  have h :=
    mul_le_mul
      (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) (sub_nonneg.mpr ha')) 2)
      hl (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hT)) (sq_nonneg _)
  have hf : 0 ≤ shellMomentFactor q V a T r := by
    exact
      div_nonneg
        ((mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg q) (zero_le_one.trans hT))).trans h)
        (pow_nonneg hr.le _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrt 3) hf)
  apply h.trans_eq
  dsimp only [shellMomentFactor, M]
  rw [mul_div_cancel₀ _ (pow_ne_zero 3 hr.ne')]

/-- At fixed height the polynomial and tail factors alone have exponent at least
4(1-σ), independently of the central-window bound. The multiplier T³ allows every
positive radius up to T and is independent of q and the cutoffs. -/
theorem graham_tail_power_floor {q U X : ℕ} (V : ℕ) (hq : 0 < q) (hU : 0 < U) (hUX : U ≤ X)
    {T a σ r : ℝ} (hT : 1 ≤ T) (ha : 1 / 2 ≤ a) (has : a ≤ σ) (hs : σ ≤ 1) (hr : 0 < r)
    (hrt : r ≤ T) :
    ((q : ℝ) * T) ^ (4 * (1 - σ)) ≤
      max ((X : ℝ) * (U * (U : ℝ) ^ (-2 * σ)))
        (T ^ 3 * (((X : ℝ) ^ (a - σ)) ^ 2 * shellMomentFactor q V a T r)) := by
  apply (graham_strip_power_floor hq hU hUX hT ha has hs).trans
  apply max_le_max le_rfl
  have h := shellMomentFactor_lower q V (by linarith only [ha] : 0 < a) (has.trans hs) hT hr hrt
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg ((X : ℝ) ^ (a - σ)))).trans_eq (by ring)

/-- Fourth moments on the enlarged height interval bound both translated shell
energies, so the tail also admits a bound independent of a uniform Abel L-value estimate. -/
theorem graham_shell_fourth_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {a σ T d : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T)
    (hd : 0 ≤ d) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let H := T + 2 * d
    let Q := (q : ℝ) * (1 + (a + H) / a)
    let Y := max 1 (S.card * (2 * H * Q ^ 4))
    let x := Y ^ (1 / (2 + 4 * a))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ((∫ t in (ρ.im - 2 * d)..(ρ.im - d), f χ t) +
                ∫ t in (ρ.im + d)..(ρ.im + 2 * d), f χ t)) ≤
        (2 * B) *
          Real.sqrt
            ((8 *
                (8 * Real.pi * (24 * x ^ 2 + 4 * (2 + q) * H) *
                    ((1 + Real.log (2 * x)) ^ 3 * (1 + Real.log ((2 * x) ^ 2))) +
                  x ^ 2)) *
              (W ^ 2 *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * H) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  classical
  intro S H Q Y x W B M f hZ
  have hH : 1 ≤ H := by
    dsimp only [H]; linarith only [hT, hd]
  have hlog : 0 ≤ Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) :=
    Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))])
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog (Real.log_nonneg (by norm_num only)))
  have hS (χ) (hχ : χ ∈ S) : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hg := graham_product_fourth_moments U V a H (zero_le_one.trans hH) S hS
  have hL := LFunction_fourth_balanced_le hq ha hH S hS
  have hM := graham_mollifier_fourth_le hU hUV ha ha' hH S
  have hpos : 0 ≤ ∑ χ ∈ S, ∫ t in (-H)..H, ‖M χ t‖ ^ 4 :=
    Finset.sum_nonneg fun χ _ ↦
      intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hH))
        (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hLpos :=
    (Finset.sum_nonneg
          (fun χ (_ : χ ∈ S) ↦
            intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hH))
              (fun t _ ↦ pow_nonneg (norm_nonneg (χ.LFunction ⟨a, t⟩)) 4))).trans
      hL
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hg.trans (mul_le_mul hL hM hpos hLpos)))
        (mul_nonneg (by norm_num only) hB))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  have hχ' : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
  have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
  have hf : Continuous (f χ) :=
    ((((χ.differentiable_LFunction hχ').continuous.comp hz).mul hm).norm.pow 2)
  have hp (t : ℝ) : 0 ≤ f χ t := sq_nonneg _
  let I := ∫ t in (-H)..H, f χ t
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith only [hH]) (fun t _ ↦ hp t)
  have hm' := wide_window_order_le (R := T) hq hχ' (Z χ) hlo hhi (by linarith only [hT]) (hZ χ hχ) 0
  rw [Finset.filter_eq_self.mpr
      (fun ρ hρ ↦ by
        rw [sub_zero]
        linarith only [(hZ χ hχ ρ hρ).2.2.1])] at hm'
  apply
    le_trans _
      ((mul_le_mul_of_nonneg_right hm' (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hI)).trans_eq
        (show B * (2 * I) = 2 * B * I by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have ht := (hZ χ hχ ρ hρ).2.2.1
  have h₁ := neg_abs_le ρ.im
  have h₂ := le_abs_self ρ.im
  have hsub (x y : ℝ) (hx : -H ≤ x) (hxy : x ≤ y) (hy : y ≤ H) : (∫ t in x..y, f χ t) ≤ I :=
    intervalIntegral.integral_mono_interval hx hxy hy (Filter.Eventually.of_forall hp)
      (hf.intervalIntegrable _ _)
  dsimp only [H] at hsub
  rw [two_mul I]
  apply add_le_add <;> apply hsub <;> linarith only [ht, h₁, h₂, hd]

/-- Explicit bound on the squared norm of a family of paired Perron shells, using
fourth moments at height T+2d. The family has s characters and zero-count factor B. -/
noncomputable def fourthShellBound (q U V s : ℕ) (a T B P d : ℝ) : ℝ :=
  let H := T + 2 * d
  let Q := (q : ℝ) * (1 + (a + H) / a)
  let Y := max 1 ((s : ℝ) * (2 * H * Q ^ 4))
  let x := Y ^ (1 / (2 + 4 * a))
  let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
  (2 * ((P / d ^ 2) ^ 2 * d)) *
    ((2 * B) *
      Real.sqrt
        ((8 *
            (8 * Real.pi * (24 * x ^ 2 + 4 * (2 + q) * H) *
                ((1 + Real.log (2 * x)) ^ 3 * (1 + Real.log ((2 * x) ^ 2))) +
              x ^ 2)) *
          (W ^ 2 *
            (8 * Real.pi * (6 * V + 4 * (2 + q) * H) *
              (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))))

/-- The order-weighted second moment of a pair of actual Perron shells is bounded
explicitly in q, T, d, and the cutoffs. The kernel supplies a factor d⁻³. -/
theorem graham_paired_shell_fourth_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T d : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hd : 0 < d) (hX : 0 < X) (has : a < σ) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ‖(∫ y in (-2 * d)..(-d), F χ ρ y) + ∫ y in d..(2 * d), F χ ρ y‖ ^ 2) ≤
        fourthShellBound q U V S.card a T B P d := by
  classical
  intro S B P F hZ
  let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
    ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
  let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
  let c := 2 * ((P / d ^ 2) ^ 2 * d)
  have hc : 0 ≤ c := by exact mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hd.le)
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (graham_shell_fourth_le hq hU hUV ha ha' hlo hhi hT hd.le Z hZ) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨hl, hh, _, _⟩ := hZ χ hχ ρ hρ
  have hχ' : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hi :=
    graham_dyadic_ray_energy hq hχ' hU hUV hX ρ (show -1 < a - ρ.re by linarith only [ha, hh])
      (sub_neg.mpr (has.trans_le hl)) ha (show ρ.re + (a - ρ.re) = a by ring) hd
  apply hi.trans
  have he :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX : (1 : ℝ) ≤ X)
      (show a - ρ.re ≤ a - σ by linarith only [hl])
  have hn (l r : ℝ) (hlr : l ≤ r) : 0 ≤ ∫ t in l..r, f χ t :=
    intervalIntegral.integral_nonneg hlr (fun _ _ ↦ sq_nonneg _)
  apply
    mul_le_mul_of_nonneg_right _
      (add_nonneg (hn _ _ (by linarith only [hd])) (hn _ _ (by linarith only [hd])))
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply mul_le_mul_of_nonneg_right _ hd.le
  exact
    pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
      (div_le_div_of_nonneg_right he (sq_nonneg d)) 2

/-- Use the fourth-moment bound on the first k paired shells, then sum the Abel
majorant geometrically from radius 2^k R. The split is valid for every k, including zero. -/
theorem graham_family_tail_split_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {a σ T R : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T)
    (hR : 0 < R) (hX : 0 < X) (has : a < σ) (k : ℕ) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ‖(∫ y in Set.Iic (-R), F χ ρ y) + ∫ y in Set.Ioi R, F χ ρ y‖ ^ 2) ≤
        ((∑ n ∈ Finset.range k, Real.sqrt (fourthShellBound q U V S.card a T B P (2 ^ n * R))) +
            Real.sqrt K *
              (Real.sqrt (shellMomentFactor q V a T (2 ^ k * R)) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
          2 := by
  classical
  intro S B P K F hZ
  let I := (χ : S) × (Z χ.val)
  have sumI (f : DirichletCharacter ℂ q → ℂ → ℝ) :
    (∑ i : I, f i.1 i.2) = ∑ χ ∈ S, ∑ ρ ∈ Z χ, f χ ρ := by
    rw [Fintype.sum_sigma]
    exact
      (Finset.sum_congr rfl (fun χ _ ↦ (Z χ.val).sum_coe_sort (f χ.val))).trans
        (S.sum_coe_sort (fun χ ↦ ∑ ρ ∈ Z χ, f χ ρ))
  let w := fun i : I ↦ (analyticOrderNatAt i.1.val.completedLFunction i.2.val : ℝ)
  let d := fun n : ℕ ↦ (2 : ℝ) ^ n * R
  let A := fun n (i : I) ↦
    (∫ y in (-d (n + 1))..(-d n), F i.1 i.2 y) + ∫ y in d n..d (n + 1), F i.1 i.2 y
  let v := fun i : I ↦ (∫ y in Set.Iic (-R), F i.1 i.2 y) + ∫ y in Set.Ioi R, F i.1 i.2 y
  have hv (i : I) : HasSum (fun n ↦ A n i) (v i) := by
    obtain ⟨hl, hh, _⟩ := hZ i.1 i.1.property i.2 i.2.property
    apply hasSum_dyadic_ray_pair _ hR
    apply integrable_graham_perron_left hq (Finset.mem_erase.mp i.1.property).1 hU hUV hX
    · linarith only [ha, hh]
    · linarith only [has, hl]
    · linarith only [ha]
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hlog : 0 ≤ Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) :=
    Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))])
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog (Real.log_nonneg (by norm_num only)))
  have hK : 0 ≤ K := by exact shell_tail_coeff_nonneg P a _ hB hV
  have hb (n : ℕ) :
    Real.sqrt (∑ i, w i * ‖A n i‖ ^ 2) ≤
      Real.sqrt K * Real.sqrt (shellMomentFactor q V a T (d n)) := by
    rw [← Real.sqrt_mul hK]
    apply Real.sqrt_le_sqrt
    have hd : 0 < d n := by
      dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR
    have hs := graham_paired_shell_moment_le hq hU hUV ha ha' hlo hhi hT hd hX has Z hZ
    have hd' : d (n + 1) = 2 * d n := by
      dsimp only [d]; rw [pow_succ]; ring
    simp only [A, w, hd', ← neg_mul]
    rw [sumI
        (fun χ ρ ↦
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ‖(∫ y in (-2 * d n)..(-d n), F χ ρ y) + ∫ y in d n..(2 * d n), F χ ρ y‖ ^ 2)]
    apply hs.trans_eq
    dsimp only [K, P, B, shellMomentFactor]
    rw [shell_decay_sq _ hd]
    ring
  let g (n : ℕ) :=
    if n < k then Real.sqrt (fourthShellBound q U V S.card a T B P (d n))
    else Real.sqrt K * Real.sqrt (shellMomentFactor q V a T (d n))
  have hnear (n : ℕ) :
    Real.sqrt (∑ i, w i * ‖A n i‖ ^ 2) ≤
      Real.sqrt (fourthShellBound q U V S.card a T B P (d n)) := by
    apply Real.sqrt_le_sqrt
    have hd : d (n + 1) = 2 * d n := by
      dsimp only [d]; rw [pow_succ]; ring
    simp only [A, w, hd, ← neg_mul]
    rw [sumI
        (fun χ ρ ↦
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ‖(∫ y in (-2 * d n)..(-d n), F χ ρ y) + ∫ y in d n..(2 * d n), F χ ρ y‖ ^ 2)]
    exact
      graham_paired_shell_fourth_le hq hU hUV ha ha' hlo hhi hT
        (show 0 < d n by
          dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR)
        hX has Z hZ
  have hdk : 0 < d k := by
    dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR
  obtain ⟨hs', hb'⟩ := shellMomentFactor_dyadic_sum q V ha ha'.le (zero_le_one.trans hT) hdk
  have hshift (i : ℕ) :
    g (i + k) = Real.sqrt K * Real.sqrt (shellMomentFactor q V a T (2 ^ i * d k)) := by
    simp only [g, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left k i)), d, pow_add, mul_assoc]
  have hgs : Summable g :=
    (summable_nat_add_iff k).mp
      (by
        simp_rw [hshift]
        exact hs'.mul_left _)
  have h :=
    shell_family_moment_le w (fun _ ↦ Nat.cast_nonneg _) A v hv hgs
      (fun n ↦ by
        by_cases hn : n < k
        · simpa only [g, ite_eq_left hn] using hnear n
        · simpa only [g, ite_eq_right hn] using hb n)
  dsimp only [w, v] at h
  rw [sumI
      (fun χ ρ ↦
        (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
          ‖(∫ y in Set.Iic (-R), F χ ρ y) + ∫ y in Set.Ioi R, F χ ρ y‖ ^ 2)] at h
  apply h.trans
  apply
    pow_le_pow_left₀
      (tsum_nonneg
        (fun n ↦ by
          dsimp only [g]
          split
          · exact Real.sqrt_nonneg _
          · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [← hgs.sum_add_tsum_nat_add k]
  apply add_le_add
  · exact Finset.sum_le_sum fun n hn ↦ le_of_eq (ite_eq_left (Finset.mem_range.mp hn))
  · simp_rw [hshift]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)

/-- At the left endpoint even a nonempty family of size one forces the balanced
fourth-moment cutoff to grow at least as q^(7/8). -/
theorem balanced_cutoff_endpoint_lower {q m a T : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (ha : 1 / 2 ≤ a)
    (ha' : a ≤ 73 / 125) (hT : 1 ≤ T) :
    let Q := q * (1 + (a + T) / a)
    let Y := max 1 (m * (2 * T * Q ^ 4))
    q ^ (7 / 8 : ℝ) ≤ Y ^ (1 / (2 + 4 * a)) := by
  intro Q Y
  have hq₀ := zero_lt_one.trans_le hq
  have ha₀ : 0 < a := by linarith only [ha]
  have he : 0 < 2 + 4 * a := by linarith only [ha]
  have hQ : q ≤ Q :=
    le_mul_of_one_le_right hq₀.le
      (by
        have hh := div_nonneg (show 0 ≤ a + T by linarith only [ha, hT]) ha₀.le
        linarith only [hh])
  have hy : q ^ 4 ≤ Y := by
    apply le_trans _ (le_max_right _ _)
    apply (pow_le_pow_left₀ hq₀.le hQ 4).trans
    exact
      (le_mul_of_one_le_left (pow_nonneg (hq₀.le.trans hQ) 4)
            (by linarith only [hT] : 1 ≤ 2 * T)).trans
        (le_mul_of_one_le_left
          (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hT))
            (Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) _))
          hm)
  apply le_trans _ (Real.rpow_le_rpow (pow_nonneg hq₀.le 4) hy (one_div_nonneg.mpr he.le))
  rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq₀.le]
  apply Real.rpow_le_rpow_of_exponent_le hq
  rw [mul_one_div]
  apply (le_div_iff₀ he).2
  push_cast
  linarith only [ha']

/-- For σ=73/125 the polynomial length and the central fourth-moment power
cannot both be sublinear in q. This obstruction is independent of every tail split. -/
theorem balanced_central_power_floor {q m a T U X : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (ha : 1 / 2 ≤ a)
    (ha' : a ≤ 73 / 125) (hT : 1 ≤ T) (hU : 0 < U) (hUX : U ≤ X) :
    let σ : ℝ := 73 / 125
    let Q := q * (1 + (a + T) / a)
    let x := (max 1 (m * (2 * T * Q ^ 4))) ^ (1 / (2 + 4 * a))
    q ≤ max (X * (U * U ^ (-2 * σ))) ((X ^ (a - σ)) ^ 2 * (x * Real.sqrt q)) := by
  intro σ Q x
  have hq₀ := zero_lt_one.trans_le hq
  have hx := hU.trans_le hUX
  by_cases h : q ^ (2 : ℕ) ≤ X
  · apply le_trans _ (le_max_left _ _)
    have hp := Real.rpow_le_rpow (sq_nonneg q) h (by norm_num only [σ] : 0 ≤ 2 - 2 * σ)
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le] at hp
    have hu := Real.rpow_le_rpow_of_nonpos hU hUX (by norm_num only [σ] : 1 - 2 * σ ≤ 0)
    have hh := mul_le_mul_of_nonneg_left hu hx.le
    rw [mul_comm X, ← Real.rpow_add_one hx.ne'] at hh
    rw [show U ^ (1 - 2 * σ) = U * U ^ (-2 * σ) by
        rw [sub_eq_add_neg, Real.rpow_add hU, Real.rpow_one, neg_mul]] at hh
    apply le_trans _ hh
    apply
      le_trans _
        (hp.trans_eq
          (by
            congr 1; ring))
    exact
      (Real.rpow_one q).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hq (by norm_num only [σ]))
  · apply le_trans _ (le_max_right _ _)
    have hp := Real.rpow_le_rpow_of_nonpos hx (le_of_not_ge h) (sub_nonpos.mpr ha')
    have hh := balanced_cutoff_endpoint_lower hq hm ha ha' hT
    apply
      le_trans _
        (mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg q) _) hp 2)
          (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg q))
          (mul_nonneg (Real.rpow_nonneg hq₀.le _) (Real.sqrt_nonneg _)) (sq_nonneg _))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hq₀.le, ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
    exact
      (Real.rpow_one q).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hq
          (by
            push_cast; linarith only [ha]))

/-- At fixed T the lower bound on the balanced central and polynomial powers
eventually exceeds every constant multiple of the left-endpoint density target. -/
theorem balanced_powers_exceed_target (C : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    let σ : ℝ := 73 / 125
    let β := 2401 / 1000 * (1 - σ)
    ∀ᶠ q : ℝ in Filter.atTop,
      ∀ m a U X : ℝ,
        1 ≤ m →
          1 / 2 ≤ a →
            a ≤ σ →
              0 < U →
                U ≤ X →
                  let Q := q * (1 + (a + T) / a)
                  let x := (max 1 (m * (2 * T * Q ^ 4))) ^ (1 / (2 + 4 * a))
                  C * (q * T) ^ β <
                    max (X * (U * U ^ (-2 * σ))) ((X ^ (a - σ)) ^ 2 * (x * Real.sqrt q)) := by
  intro σ β
  have he : 0 < 1 - β := by norm_num only [σ, β]
  filter_upwards [(tendsto_rpow_atTop he).eventually (Filter.eventually_gt_atTop (C * T ^ β)),
    Filter.eventually_ge_atTop (1 : ℝ)] with q hc hq
  intro m a U X hm ha has hU hUX Q x
  have hp := zero_lt_one.trans_le hq
  have h := mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hp β)
  change C * T ^ β * q ^ β < q ^ (1 - β) * q ^ β at h
  rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one] at h
  rw [Real.mul_rpow hp.le (zero_le_one.trans hT), ← mul_assoc, mul_right_comm C]
  exact h.trans_le (balanced_central_power_floor hq hm ha has hT hU hUX)

/-- A one-period prefix bound for each character gives an Abel error whose fourth
moment is summed over the family, preserving differences between characters. -/
theorem LFunction_fourth_period_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1)
    (B : DirichletCharacter ℂ q → ℝ) (hB : ∀ χ ∈ S, ∀ n < q, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ B χ) :
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let E := fun χ ↦ B χ * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 * ((∑ χ ∈ S, ∫ t in (-T)..T, ‖P χ t‖ ^ 4) + ∑ χ ∈ S, 2 * T * (E χ) ^ 4) := by
  intro P E
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hlocal (χ) (hχ : χ ∈ S) :
    (∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 * ((∫ t in (-T)..T, ‖P χ t‖ ^ 4) + (T - -T) * (E χ) ^ 4) := by
    have hp : Continuous (P χ) := by
      apply continuous_finsetSum
      intro n hn
      exact
        continuous_const.mul
          ((continuous_const_cpow'
                (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1))).comp
            hz.neg)
    have hl := ((χ.differentiable_LFunction (hS χ hχ)).continuous.comp hz).norm.pow 4
    have hc : (T - -T) * (E χ) ^ 4 = ∫ _ : ℝ in (-T)..T, (E χ) ^ 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hc, ←
      intervalIntegral.integral_add (f := fun t ↦ ‖P χ t‖ ^ 4) (g := fun _ ↦ (E χ) ^ 4)
        ((hp.norm.pow 4).intervalIntegrable _ _) intervalIntegrable_const,
      ← intervalIntegral.integral_const_mul]
    apply
      intervalIntegral.integral_mono_on (neg_le_self hT) (hl.intervalIntegrable _ _)
        ((continuous_const.mul ((hp.norm.pow 4).add continuous_const)).intervalIntegrable _ _)
    intro t ht
    let z : ℂ := ⟨a, t⟩
    have hb : ‖P χ t - χ.LFunction z‖ ≤ E χ := by
      apply (abel_error_of_prefix_bound hq (hS χ hχ) (s := z) ha hN (hB χ hχ)).trans
      have h₀ := (norm_nonneg _).trans (hB χ hχ 0 (Nat.zero_lt_of_lt hq))
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ ha.le
      apply (Complex.norm_le_abs_re_add_abs_im z).trans
      change |a| + |t| ≤ a + T
      rw [abs_of_pos ha]
      exact add_le_add_right (abs_le.mpr ht) a
    have h := norm_sub_le (P χ t) (P χ t - χ.LFunction z)
    rw [sub_sub_cancel] at h
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add le_rfl hb)) 4
    change ‖χ.LFunction z‖ ^ 4 ≤ 8 * (‖P χ t‖ ^ 4 + (E χ) ^ 4)
    apply h₁.trans
    nlinarith only [sq_nonneg (‖P χ t‖ ^ 2 - (E χ) ^ 2), sq_nonneg ((‖P χ t‖ - E χ) * ‖P χ t‖),
      sq_nonneg ((‖P χ t‖ - E χ) * E χ)]
  apply (Finset.sum_le_sum hlocal).trans_eq
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, sub_neg_eq_add, ← two_mul]

/-- The largest absolute prefix sum strictly before the end of one period.
This finite character-dependent quantity controls the Abel error at every length. -/
noncomputable def characterPrefixMax {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.range q).sup' (Finset.nonempty_range_iff.mpr (NeZero.ne q))
    (fun n ↦ ‖∑ k ∈ Finset.Icc 1 n, χ k‖)

/-- The finite prefix maximum gives an unconditional fourth-moment estimate
with an arithmetic error sum over characters and a logarithmic hybrid length term. -/
theorem LFunction_fourth_prefix_max_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 1 / 2 ≤ a) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    let E := fun (χ : DirichletCharacter ℂ q) ↦
      characterPrefixMax χ * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          ∑ χ ∈ S, 2 * T * (E χ) ^ 4) := by
  intro E
  have hb (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : n < q) :
    ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ characterPrefixMax χ :=
    Finset.le_sup' (s := Finset.range q) (fun j ↦ ‖∑ k ∈ Finset.Icc 1 j, χ k‖)
      (Finset.mem_range.mpr hn)
  apply
    (LFunction_fourth_period_le hq hN (by linarith only [ha]) (zero_le_one.trans hT) S hS
        characterPrefixMax (fun χ _ ↦ hb χ)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  refine add_le_add ?_ le_rfl
  apply
    le_trans _
      ((prefix_fourth_hybrid_le (q := q) N a T hT).trans
        (mul_le_mul_of_nonneg_left (prefix_pair_energy_le N ha)
          (fixed_sieve_nonneg q (N ^ 2) (zero_le_one.trans hT))))
  exact
    Finset.sum_le_univ_sum_of_nonneg fun χ ↦
      intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hT))
        (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)

/-- At one dyadic scale, summing the squared block sums over both characters and
aligned blocks costs the total length times the block length plus the modulus. -/
private theorem char_dyadic_scale_le {q : ℕ} [NeZero q] (k l : ℕ) (hl : l ≤ k) :
    let B := fun (χ : DirichletCharacter ℂ q) (j : ℕ) ↦
      ∑ n ∈ Finset.Ico (j * 2 ^ l) (j * 2 ^ l + 2 ^ l), χ n
    (∑ χ, ∑ j ∈ Finset.range (2 ^ (k - l)), ‖B χ j‖ ^ 2) ≤ ((2 : ℝ) ^ l + q) * 2 ^ k := by
  intro B
  rw [Finset.sum_comm]
  have hb (j : ℕ) : (∑ χ, ‖B χ j‖ ^ 2) ≤ ((2 : ℝ) ^ l + q) * 2 ^ l := by
    let b := j * 2 ^ l
    have h :=
      charPoly_fixed_interval_le (q := q) (A := b) (N := 2 ^ l) (Finset.Ico b (b + 2 ^ l))
        (fun n hn ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2.le⟩)
        (fun _ ↦ (1 : ℂ))
    simpa only [B, b, one_mul, Complex.normSq_eq_norm_sq, norm_one, one_pow, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_pow,
      Nat.cast_ofNat] using h
  apply (Finset.sum_le_sum (fun j _ ↦ hb j)).trans_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hl]

/-- The maximum prefix in one period is bounded in mean square by selecting an
aligned block separately for each character and summing the fixed-scale estimates. -/
theorem characterPrefixMax_mean_square {q : ℕ} [NeZero q] (hq : 1 < q) (k : ℕ) (hk : q ≤ 2 ^ k) :
    (∑ χ : DirichletCharacter ℂ q, characterPrefixMax χ ^ 2) ≤
      ((k : ℝ) + 1) ^ 3 * (((2 : ℝ) ^ k + q) * 2 ^ k) := by
  classical
  let : Fact (1 < q) := ⟨hq⟩
  let B := fun (χ : DirichletCharacter ℂ q) (l j : ℕ) ↦
    ∑ n ∈ Finset.Ico (j * 2 ^ l) (j * 2 ^ l + 2 ^ l), χ n
  have hb (χ : DirichletCharacter ℂ q) :
    characterPrefixMax χ ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 *
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (2 ^ (k - l)), ‖B χ l j‖ ^ 2 := by
    obtain ⟨n, hn, he⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (NeZero.ne q))
        (fun n : ℕ ↦ ‖∑ j ∈ Finset.Icc 1 n, χ j‖)
    have hpre : (∑ j ∈ Finset.Ico 0 (0 + (n + 1)), χ j) = ∑ j ∈ Finset.Icc 1 n, χ j := by
      rw [Nat.zero_add, Nat.Ico_zero_eq_range, Finset.sum_range_succ',
        show χ (0 : ℕ) = 0 by rw [Nat.cast_zero, χ.map_nonunit not_isUnit_zero], add_zero]
      simpa only [Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc, zero_add,
        Nat.add_comm 1] using Finset.sum_Ico_add (fun j : ℕ ↦ χ j) 0 n 1
    obtain ⟨l, hl, b, hd, _, hend, hh⟩ :=
      exists_dyadic_block_ge (fun j : ℕ ↦ χ j) k 0 (n + 1) (dvd_zero _)
        ((Finset.mem_range.mp hn).trans_le hk)
    rw [hpre] at hh
    obtain ⟨j, hj⟩ := hd
    have hw : 0 < 2 ^ l := pow_pos zero_lt_two _
    have hbj : b = j * 2 ^ l := hj.trans (Nat.mul_comm _ _)
    have hj' : j < 2 ^ (k - l) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ l)
      rw [← pow_add, Nat.sub_add_cancel hl]
      rw [hbj, Nat.zero_add] at hend
      exact (Nat.lt_add_of_pos_right hw).trans_le hend
    rw [show characterPrefixMax χ = _ from he]
    apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
    rw [mul_pow, hbj]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact
      (Finset.single_le_sum (f := fun j ↦ ‖B χ l j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_range.mpr hj')).trans
        (Finset.single_le_sum (f := fun l ↦ ∑ j ∈ Finset.range (2 ^ (k - l)), ‖B χ l j‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  apply (Finset.sum_le_sum (fun χ _ ↦ hb χ)).trans
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h :=
    Finset.sum_le_sum (s := Finset.range (k + 1))
      (fun l hl ↦
        (char_dyadic_scale_le (q := q) k l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).trans
          (mul_le_mul_of_nonneg_right
            (add_le_add_left
              (pow_le_pow_right₀ (by norm_num only : (1 : ℝ) ≤ 2)
                (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
              _)
            (pow_nonneg zero_le_two _)))
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Summing the fourth powers of prefix maxima over nonprincipal characters costs
q² times the dyadic mean square, independently of the size of the selected family. -/
theorem characterPrefixMax_fourth_le {q : ℕ} [NeZero q] (hq : 1 < q) (k : ℕ) (hk : q ≤ 2 ^ k)
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    (∑ χ ∈ S, characterPrefixMax χ ^ 4) ≤
      (q : ℝ) ^ 2 * (((k : ℝ) + 1) ^ 3 * (((2 : ℝ) ^ k + q) * 2 ^ k)) := by
  apply
    le_trans _ (mul_le_mul_of_nonneg_left (characterPrefixMax_mean_square hq k hk) (sq_nonneg _))
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg (s := S) (fun χ ↦ sq_nonneg (characterPrefixMax χ)))
        (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  obtain ⟨n, _, he⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (NeZero.ne q))
      (fun n : ℕ ↦ ‖∑ j ∈ Finset.Icc 1 n, χ j‖)
  rw [show characterPrefixMax χ = _ from he, show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (DirichletL.norm_sum_Icc_one_le (hS χ hχ) n) 2)
      (sq_nonneg _)

/-- Applying the dyadic maximal character inequality to the Abel error removes the
cardinality loss from the family fourth moment, up to the explicit dyadic factors. -/
theorem LFunction_fourth_dyadic_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 1 / 2 ≤ a) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1)
    (k : ℕ) (hk : q ≤ 2 ^ k) :
    let E := (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          (2 * T * E ^ 4) * ((q : ℝ) ^ 2 * (((k : ℝ) + 1) ^ 3 * (((2 : ℝ) ^ k + q) * 2 ^ k)))) := by
  intro E
  apply (LFunction_fourth_prefix_max_le hq hN ha hT S hS).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  refine add_le_add le_rfl ?_
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (characterPrefixMax_fourth_le hq k hk S hS)
        (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hT))
            (Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) _) :
          0 ≤ 2 * T * E ^ 4))
  rw [Finset.mul_sum]
  exact
    Finset.sum_le_sum fun χ _ ↦
      le_of_eq
        (by
          dsimp only [E]; ring)

/-- Taking the least dyadic cover of a period bounds its endpoint by twice the modulus. -/
private theorem dyadic_period_le {q : ℕ} (hq : 1 < q) : (2 : ℝ) ^ Nat.clog 2 q ≤ 2 * q := by
  have hk : 0 < Nat.clog 2 q := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 hq
  have h := Nat.pow_pred_clog_lt_self 2 hq
  have he := Nat.sub_add_cancel (Nat.succ_le_of_lt hk)
  have hp : 2 ^ Nat.clog 2 q ≤ 2 * q :=
    calc
      _ = 2 * 2 ^ (Nat.clog 2 q - 1) := by conv_lhs => rw [← he, pow_succ, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 2 h.le
  exact_mod_cast hp

/-- Choosing the least dyadic cover gives an Abel error with modulus factor
six times the fourth power of the modulus times a cubed logarithmic factor. -/
theorem LFunction_fourth_clog_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 1 / 2 ≤ a) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ ≠ 1) :
    let E := (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          (2 * T * E ^ 4) * (6 * (q : ℝ) ^ 4 * ((Nat.clog 2 q : ℝ) + 1) ^ 3)) := by
  intro E
  apply (LFunction_fourth_dyadic_le hq hN ha hT S hS _ (Nat.le_pow_clog (by decide) q)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  refine add_le_add le_rfl ?_
  apply
    mul_le_mul_of_nonneg_left _
      (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hT))
        (Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) _))
  have hd := dyadic_period_le hq
  calc
    _ ≤ (q : ℝ) ^ 2 * (((Nat.clog 2 q : ℝ) + 1) ^ 3 * ((2 * q + q) * (2 * q))) := by gcongr
    _ = _ := by ring

/-- For nonprincipal characters and zeros in the strip, bound the central windows
with multiplicity by the dyadic fourth moment at any positive truncation length. -/
theorem graham_window_clog_le {q : ℕ} [NeZero q] (hq : 1 < q) {U V N : ℕ} (hN : 0 < N) (hU : 0 < U)
    (hUV : U ≤ V) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (S : Finset (DirichletCharacter ℂ q))
    (hS : ∀ χ ∈ S, χ ≠ 1) (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let E := (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let F :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          (2 * T * E ^ 4) * (6 * (q : ℝ) ^ 4 * ((Nat.clog 2 q : ℝ) + 1) ^ 3))
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          (F *
            (W ^ 2 *
              (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  intro L M B W E F
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply (graham_window_of_L_fourth hq hU hUV ha ha' S hS Z hlo hhi hT hr hZ).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hB
  exact
    mul_le_mul_of_nonneg_right (LFunction_fourth_clog_le hq hN ha hT S hS)
      (fourth_window_nonneg q V _ _ (zero_le_one.trans hT) hV)

/-- Count contour detections with multiplicity using the character-averaged fourth moment
on the central interval and the summed dyadic bound on both tails. -/
theorem graham_contour_clog_le {q U V X N : ℕ} (hN : 0 < N) [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T R : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hR : 1 / 4 ≤ R) (hX : 0 < X) {D : ℝ} (hD : 0 ≤ D) (has : a < σ)
    (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    let C := P / ((σ - a) * a)
    let J := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let E := (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let H :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          (2 * T * E ^ 4) * (6 * (q : ℝ) ^ 4 * ((Nat.clog 2 q : ℝ) + 1) ^ 3))
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + R ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y, F χ ρ y‖) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) *
          (2 * Real.pi * D) ^ 2 ≤
        2 *
          ((C ^ 2 * (2 * R)) *
              (((⌈4 * R⌉₊ : ℝ) * J) *
                (Real.sqrt
                  (H *
                    (W ^ 2 *
                      (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))))) +
            (Real.sqrt K * (Real.sqrt (shellMomentFactor q V a T R) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
              2) := by
  classical
  intro S B P K F C J W E H hZ hd
  have hr : 0 < R := by linarith only [hR]
  have hS (χ) (hχ : χ ∈ S) : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  apply
    (graham_ray_pair_energy S Z hq hU hUV hX a R D ha hr hD hS
        (fun χ hχ ρ hρ ↦ ⟨has.trans_le (hZ χ hχ ρ hρ).1, (hZ χ hχ ρ hρ).2.1⟩) hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply
    add_le_add _
      (graham_family_tail_explicit_le hq hU hUV ha ha' hlo hhi hT hr hX has Z
        (fun χ hχ ρ hρ ↦ by
          obtain ⟨hl, hh, ht, hz⟩ := hZ χ hχ ρ hρ
          exact ⟨hl, hh, by linarith only [ht, hR], hz⟩))
  have hg := graham_window_clog_le hq hN hU hUV ha ha' S hS Z hlo hhi hT hR hZ
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg C) (mul_nonneg zero_le_two hr.le)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [mul_left_comm (C ^ 2 * (2 * R))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hl := (hZ χ hχ ρ hρ).1
  have hh := (hZ χ hχ ρ hρ).2.1
  have ha₀ : 0 < a := by linarith only [ha]
  have hc : (X : ℝ) ^ (a - ρ.re) / (|a - ρ.re| * (1 + (a - ρ.re))) ≤ C := by
    apply
      div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (by linarith only [hl]))
        (mul_pos (sub_pos.mpr has) ha₀)
    rw [abs_of_neg (sub_neg.mpr (has.trans_le hl))]
    exact
      mul_le_mul (by linarith only [hl]) (by linarith only [hh]) ha₀.le (by linarith only [has, hl])
  apply
    mul_le_mul_of_nonneg_right _
      (intervalIntegral.integral_nonneg (by linarith only [hr]) (fun _ _ ↦ sq_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg zero_le_two hr.le)
  exact
    pow_le_pow_left₀
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (abs_nonneg _) (by linarith only [ha₀, hh])))
      hc 2

/-- For a finite family of nonprincipal zeros in the strip, bound the total multiplicity
by combining the finite polynomial detector with the fourth-moment contour estimate.
The positive truncation length can be chosen independently of the detector length. -/
theorem graham_strip_clog_le {q U V X k N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) (hU : 0 < U)
    (hUV : U < V) (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hp : Z 1 = ∅)
    (hZ : ∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let C := P / ((σ - a) * a)
    let J := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let e := (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let H :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          (2 * T * e ^ 4) * (6 * (q : ℝ) ^ 4 * ((Nat.clog 2 q : ℝ) + 1) ^ 3))
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let E := (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let C₀ := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      (((k : ℝ) + 1) * (J * (C₀ * E) + 2 * (1 / 4 : ℝ) ^ 2 * (J * (C₀ * (Real.log X ^ 2 * E))))) /
          w +
        (2 *
            ((C ^ 2 * (2 * r)) *
                (((⌈4 * r⌉₊ : ℝ) * J) *
                  (Real.sqrt
                    (H *
                      (W ^ 2 *
                        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))))) +
              (Real.sqrt K *
                  (Real.sqrt (shellMomentFactor q V a T r) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
                2)) /
          (2 * Real.pi * D) ^ 2 := by
  classical
  intro D B P K C J W e H A₀ E w C₀
  let small (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
    ‖(2 * Real.pi : ℝ)⁻¹ •
          ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)‖ <
      D
  let A χ := (Z χ).filter (small χ)
  let L χ := (Z χ).filter (fun ρ ↦ ¬small χ ρ)
  let m (χ : DirichletCharacter ℂ q) (ρ : ℂ) := (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
  have hX := hU.trans_le (hUV.le.trans hVX)
  have hX' : 1 < X := lt_of_le_of_lt hU (hUV.trans_le hVX)
  have hD : 0 < D :=
    div_pos
      (mul_pos (Real.log_pos ((one_lt_div (by exact_mod_cast hU)).2 (by exact_mod_cast hUV)))
        (sub_pos.mpr
          ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hX'))).2 (by exact_mod_cast hX'))))
      (by norm_num only)
  have hs :=
    graham_small_contour_family_le hq hU hUV hVX hk T (1 / 4) σ hT (by norm_num only) le_rfl hlo hhi
      A (by simp only [A, hp, Finset.filter_empty])
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact ⟨h₁, h₂, by linarith only [h₃, hr], h₄⟩)
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, _⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact
          ⟨a - ρ.re, by linarith only [ha, h₂], by linarith only [has, h₁], by linarith only [ha],
            (Finset.mem_filter.mp hρ).2⟩)
  have hl :=
    graham_contour_clog_le hN hq hU hUV.le ha (has.trans_le hhi) hlo hhi hT hr hX hD.le has L
      (fun χ _ ρ hρ ↦ hZ χ ρ (Finset.mem_filter.mp hρ).1)
      (fun _ _ _ hρ ↦ le_of_not_gt (Finset.mem_filter.mp hρ).2)
  have hpart : (∑ χ, ∑ ρ ∈ A χ, m χ ρ) + (∑ χ, ∑ ρ ∈ L χ, m χ ρ) = ∑ χ, ∑ ρ ∈ Z χ, m χ ρ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ (Z χ).sum_filter_add_sum_filter_not (small χ) (m χ)
  have he := Finset.sum_erase_add Finset.univ (fun χ ↦ ∑ ρ ∈ L χ, m χ ρ) (Finset.mem_univ 1)
  simp only [L, hp, Finset.filter_empty, Finset.sum_empty, add_zero] at he
  change (∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ L χ, m χ ρ) * (2 * Real.pi * D) ^ 2 ≤ _ at hl
  rw [he] at hl
  rw [← hpart]
  refine
    add_le_add
      ((le_div_iff₀
            (show 0 < w by
              exact mul_pos (by norm_num only) (pow_pos (div_pos hD (Nat.cast_add_one_pos k)) _))).2
        ?_)
      ((le_div_iff₀ (pow_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hD) _)).2 hl)
  dsimp only [w]
  rw [mul_left_comm]
  apply hs.trans
  obtain ⟨he', hd'⟩ :=
    graham_smoothed_energy_le hU hUV.le (hUV.le.trans hVX) (by linarith only [hlo] : 1 / 2 < σ)
  have hJ : 0 ≤ J :=
    div_nonneg (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
      (Real.log_nonneg (by norm_num only))
  have hC : 0 ≤ C₀ := by
    dsimp only [C₀]; exact fixed_sieve_nonneg q X (zero_le_one.trans hT)
  apply mul_le_mul_of_nonneg_left _ ((Nat.cast_add_one_pos k).le)
  exact
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hC) hJ)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hC) hJ)
        (mul_nonneg zero_le_two (sq_nonneg _)))

/-- The two competing powers in the prefix fourth moment have geometric balance
at the indicated real cutoff. Their maximum dominates it at every positive length. -/
theorem fourth_cutoff_power_floor {Y N a : ℝ} (hY : 0 < Y) (hN : 0 < N) (ha : 0 ≤ a) :
    Y ^ (1 / (2 + 4 * a)) ≤ max N (Real.sqrt Y * N ^ (-2 * a)) := by
  let x := Y ^ (1 / (2 + 4 * a))
  change x ≤ _
  by_cases hx : x ≤ N
  · exact hx.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have he : 0 < 2 + 4 * a := by linarith only [ha]
  have hp := Real.rpow_le_rpow_of_nonpos hN (le_of_not_ge hx) (by linarith only [ha] : -2 * a ≤ 0)
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg Y))
  apply le_of_eq
  dsimp only [x]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
  congr 1
  apply mul_right_cancel₀ he.ne'
  rw [div_mul_cancel₀ _ he.ne', add_mul, mul_right_comm (_ / (2 + 4 * a)), div_mul_cancel₀ _ he.ne']
  ring

/-- At the left endpoint of the density strip, varying the truncation length does
not remove the power loss from the two fourth-moment terms and the polynomial detector. -/
theorem free_cutoff_powers_exceed_target (C : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    let σ : ℝ := 73 / 125
    let β := 2401 / 1000 * (1 - σ)
    ∀ᶠ q : ℝ in Filter.atTop,
      ∀ a U X N : ℝ,
        1 / 2 ≤ a →
          a ≤ σ →
            0 < U →
              U ≤ X →
                0 < N →
                  let Q := q * (1 + (a + T) / a)
                  let Y := max 1 (2 * T * Q ^ 4)
                  C * (q * T) ^ β <
                    max (X * (U * U ^ (-2 * σ)))
                      ((X ^ (a - σ)) ^ 2 * (max N (Real.sqrt Y * N ^ (-2 * a)) * Real.sqrt q)) := by
  intro σ β
  filter_upwards [balanced_powers_exceed_target C hT] with q hq
  intro a U X N ha has hU hUX hN Q Y
  have h := hq 1 a U X le_rfl ha has hU hUX
  simp only [one_mul] at h
  apply h.trans_le
  apply max_le_max le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg q)
  exact
    fourth_cutoff_power_floor (zero_lt_one.trans_le (le_max_left _ _)) hN (by linarith only [ha])

/-- For a primitive character, completion by its inverse Gauss sum bounds any finite
character sum by the sum of the norms of its additive Fourier sums over unit frequencies. -/
theorem primitive_sum_fourier_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (S : Finset ℕ) :
    ‖∑ j ∈ S, χ j‖ * Real.sqrt q ≤
      ∑ b : ZMod q, if IsUnit b then ‖∑ j ∈ S, ZMod.stdAddChar ((j : ZMod q) * b)‖ else 0 := by
  classical
  have hi : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv] using hχ
  rw [← DirichletCharacter.norm_gaussSum_stdAddChar hi, ← norm_mul, Finset.sum_mul]
  simp only [←
      show
        ∀ j : ℕ,
          gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (j : ZMod q)) = χ j * gaussSum χ⁻¹ ZMod.stdAddChar
        from fun j ↦ by rw [gaussSum_mulShift_of_isPrimitive _ hi, inv_inv]]
  simp only [gaussSum, AddChar.mulShift_apply]
  rw [Finset.sum_comm]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [← Finset.mul_sum, norm_mul]
  by_cases hb : IsUnit b
  · rw [ite_eq_left hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
  · rw [ite_eq_right hb, MulChar.map_nonunit _ hb, norm_zero, zero_mul]

/-- A uniform bound on the additive prefix sums over unit frequencies controls the
maximum over a primitive character's period, with the square-root Gauss normalization. -/
theorem primitive_prefix_max_fourier_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {B : ℝ}
    (hB :
      ∀ n < q,
        (∑ b : ZMod q,
            if IsUnit b then ‖∑ j ∈ Finset.Icc 1 n, ZMod.stdAddChar ((j : ZMod q) * b)‖ else 0) ≤
          B) :
    characterPrefixMax χ ≤ B / Real.sqrt q := by
  obtain ⟨n, hn, he⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (NeZero.ne q))
      (fun n : ℕ ↦ ‖∑ j ∈ Finset.Icc 1 n, χ j‖)
  rw [show characterPrefixMax χ = _ from he]
  exact
    (le_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos q)))).2
      ((primitive_sum_fourier_le χ hχ _).trans (hB n (Finset.mem_range.mp hn)))

/-- At a nonzero frequency the geometric sum is bounded by twice the reciprocal
chord length, uniformly in the endpoint of the interval. -/
theorem additive_prefix_chord_le {q : ℕ} [NeZero q] {b : ZMod q} (hb : b ≠ 0) (n : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 n, ZMod.stdAddChar ((j : ZMod q) * b)‖ ≤ 2 / ‖ZMod.stdAddChar b - 1‖ := by
  let z := ZMod.stdAddChar b
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hd : z ≠ 1 := fun h ↦
    hb (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm))
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hd))).2
  simp only [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ← Finset.Ico_add_one_right_eq_Icc]
  change ‖∑ j ∈ Finset.Ico 1 (n + 1), z ^ j‖ * ‖z - 1‖ ≤ 2
  rw [← norm_mul, geom_sum_Ico_mul z (Nat.succ_le_succ (Nat.zero_le n))]
  apply (norm_sub_le _ _).trans_eq
  rw [norm_pow, norm_pow, hz, one_pow, one_pow]
  norm_num only

/-- Completing a primitive character sum over a period bounds its maximum by a
single reciprocal-chord sum over the unit frequencies of the modulus. -/
theorem primitive_prefix_chord_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    characterPrefixMax χ ≤
      (∑ b : ZMod q, if IsUnit b then 2 / ‖ZMod.stdAddChar b - 1‖ else 0) / Real.sqrt q := by
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (ne_of_gt hq)
  apply primitive_prefix_max_fourier_le χ hχ
  intro n _
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hb : IsUnit b
  · simpa only [ite_eq_left hb] using additive_prefix_chord_le hb.ne_zero n
  · simp only [ite_eq_right hb, le_refl]

/-- The chord of the standard additive character dominates four times the
distance of its normalized representative to the nearest endpoint of the unit interval. -/
theorem stdAddChar_chord_lower {q : ℕ} [NeZero q] (b : ZMod q) :
    let t := (b.val : ℝ) / q
    4 * min t (1 - t) ≤ ‖ZMod.stdAddChar b - 1‖ := by
  intro t
  have ht : 0 ≤ t := by
    dsimp only [t]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht' : t ≤ 1 := (div_le_one (Nat.cast_pos.mpr (NeZero.pos q))).2 (Nat.cast_le.mpr b.val_lt.le)
  have half (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) : 2 * u ≤ Real.sin (Real.pi * u) := by
    have hh :=
      Real.mul_le_sin (mul_nonneg Real.pi_pos.le hu)
        (show Real.pi * u ≤ Real.pi / 2 by
          linarith only [mul_le_mul_of_nonneg_left hu' Real.pi_pos.le])
    convert hh using 1
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hsin : 2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
    by_cases h : t ≤ 1 - t
    · rw [min_eq_left h]
      exact half t ht (by linarith only [h])
    · rw [min_eq_right (le_of_not_ge h), ← Real.sin_pi_sub]
      rw [← show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring]
      exact half _ (sub_nonneg.mpr ht') (by linarith only [h])
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  change _ ≤ ‖2 * Real.sin (2 * Real.pi * t / 2)‖
  rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, Real.norm_eq_abs]
  exact
    (by linarith only [hsin] : 4 * min t (1 - t) ≤ 2 * Real.sin (Real.pi * t)).trans (le_abs_self _)

/-- Rewriting the reciprocal of a scaled arc length gives the harmonic
weight for either endpoint of the chord. Total division includes zero. -/
private theorem chord_reciprocal (q x : ℝ) : 2 / (4 * (x / q)) = q / 2 * (1 / x) := by
  rw [← mul_div_assoc, div_div_eq_mul_div]
  ring

/-- Bounding the reciprocal chord by the two endpoint reciprocals gives a
harmonic majorant for every nonzero frequency. -/
theorem reciprocal_chord_harmonic_le {q : ℕ} [NeZero q] {b : ZMod q} (hb : b ≠ 0) :
    2 / ‖ZMod.stdAddChar b - 1‖ ≤ (q : ℝ) / 2 * (1 / (b.val : ℝ) + 1 / ((q : ℝ) - b.val)) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hv : 0 < (b.val : ℝ) :=
    Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero
        (fun h ↦ hb (by simpa only [h, Nat.cast_zero] using (ZMod.natCast_zmod_val b).symm)))
  have hd : 0 < (q : ℝ) - b.val := sub_pos.mpr (Nat.cast_lt.mpr b.val_lt)
  have h := stdAddChar_chord_lower b
  dsimp only at h
  rw [show 1 - (b.val : ℝ) / q = (q - b.val) / q by rw [sub_div, div_self hq.ne']] at h
  by_cases hc : (b.val : ℝ) / q ≤ (q - b.val) / q
  · rw [min_eq_left hc] at h
    apply
      (div_le_div_of_nonneg_left (by norm_num only) (mul_pos zero_lt_four (div_pos hv hq)) h).trans
    rw [mul_add]
    apply
      le_add_of_le_of_nonneg _
        (mul_nonneg (div_nonneg hq.le zero_le_two) (div_nonneg zero_le_one hd.le))
    exact (chord_reciprocal _ _).le
  · rw [min_eq_right (le_of_not_ge hc)] at h
    apply
      (div_le_div_of_nonneg_left (by norm_num only) (mul_pos zero_lt_four (div_pos hd hq)) h).trans
    rw [mul_add]
    apply
      le_add_of_nonneg_of_le
        (mul_nonneg (div_nonneg hq.le zero_le_two) (div_nonneg zero_le_one hv.le))
    exact (chord_reciprocal _ _).le

/-- Summing reciprocal chord bounds over unit frequencies costs at most the
modulus times the harmonic sum over its nonzero representatives. -/
theorem chord_sum_harmonic_le {q : ℕ} [NeZero q] (hq : 1 < q) :
    (∑ b : ZMod q, if IsUnit b then 2 / ‖ZMod.stdAddChar b - 1‖ else 0) ≤
      q * (∑ j ∈ Finset.range q, 1 / (j : ℝ)) := by
  classical
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (ne_of_gt hq)
  let f (b : ZMod q) := 1 / (b.val : ℝ)
  have hsum : (∑ b : ZMod q, f b) ≤ ∑ j ∈ Finset.range q, 1 / (j : ℝ) := by
    apply Finset.sum_le_sum_of_injOn ZMod.val (ZMod.val_injective q).injOn
    · intro j hj
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr b.val_lt
    · exact fun _ _ ↦ le_rfl
    · exact fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hn := Equiv.sum_comp (Equiv.neg (ZMod q)) f
  change (∑ b : ZMod q, f (-b)) = ∑ b : ZMod q, f b at hn
  calc
    _ ≤ ∑ b : ZMod q, (q : ℝ) / 2 * (f b + f (-b)) := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      by_cases hb : IsUnit b
      · let : NeZero b := ⟨hb.ne_zero⟩
        simpa only [ite_eq_left hb, f, ZMod.val_neg_of_ne_zero, Nat.cast_sub b.val_lt.le] using
          reciprocal_chord_harmonic_le hb.ne_zero
      · rw [ite_eq_right hb]
        dsimp only [f]
        exact
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) zero_le_two)
            (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
              (div_nonneg zero_le_one (Nat.cast_nonneg _)))
    _ = q * ∑ b : ZMod q, f b := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg q)

/-- A primitive character modulo q greater than one has maximum prefix sum
at most the square root of q times the harmonic sum through q minus one. -/
theorem primitive_prefix_harmonic_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    characterPrefixMax χ ≤ Real.sqrt q * (∑ j ∈ Finset.range q, 1 / (j : ℝ)) := by
  apply (primitive_prefix_chord_le hq χ hχ).trans
  apply (div_le_div_of_nonneg_right (chord_sum_harmonic_le hq) (Real.sqrt_nonneg _)).trans_eq
  rw [mul_div_right_comm, Real.div_sqrt]

/-- The primitive character prefix maximum satisfies an explicit Pólya–Vinogradov
bound with coefficient one on the logarithm of the modulus. -/
theorem primitive_prefix_log_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : characterPrefixMax χ ≤ Real.sqrt q * (1 + Real.log q) := by
  apply (primitive_prefix_harmonic_le hq χ hχ).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hh : (∑ j ∈ Finset.Icc 1 q, 1 / (j : ℝ)) ≤ 1 + Real.log q := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_le_one_add_log q
  apply le_trans _ hh
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.zero_lt_of_lt hq) : 0 ∈ Finset.range q)]
  simp only [Nat.cast_zero, div_zero, add_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi₀, hiq⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi₀, (Finset.mem_range.mp hiq).le⟩
  · exact fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- At level greater than one the principal character has strictly smaller conductor. -/
private theorem primitive_ne_principal {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  exact
    (ne_of_lt hq)
      (DirichletCharacter.conductor_one.symm.trans ((DirichletCharacter.isPrimitive_def _).mp hp))

/-- For a finite family of primitive characters, Fourier completion bounds the Abel
remainder in the integrated fourth moment by a square-root modulus times a logarithm
before taking the fourth power. -/
theorem primitive_LFunction_fourth_le {q N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) {a T : ℝ}
    (ha : 1 / 2 ≤ a) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q))
    (hp : ∀ χ ∈ S, χ.IsPrimitive) :
    let E := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖χ.LFunction ⟨a, t⟩‖ ^ 4) ≤
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          S.card * (2 * T * E ^ 4)) := by
  intro E
  apply
    (LFunction_fourth_prefix_max_le hq hN ha hT S
        (fun χ hχ ↦ primitive_ne_principal hq (hp χ hχ))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  refine add_le_add le_rfl ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  have hb : 0 ≤ characterPrefixMax χ := by
    obtain ⟨n, _, he⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (NeZero.ne q))
        (fun n : ℕ ↦ ‖∑ j ∈ Finset.Icc 1 n, χ j‖)
    rw [show characterPrefixMax χ = _ from he]
    exact norm_nonneg _
  have ha₀ : 0 < a := by linarith only [ha]
  have hh : 0 ≤ 1 + (a + T) / a :=
    add_nonneg zero_le_one (div_nonneg (add_nonneg ha₀.le (zero_le_one.trans hT)) ha₀.le)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (zero_le_one.trans hT))
  apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hh)
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (primitive_prefix_log_le hq χ (hp χ hχ))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hh

/-- For nonprincipal characters and zeros in the strip, bound the central windows
with multiplicity by the primitive fourth moment at any positive truncation length. -/
theorem primitive_graham_window_le {q : ℕ} [NeZero q] (hq : 1 < q) {U V N : ℕ} (hN : 0 < N)
    (hU : 0 < U) (hUV : U ≤ V) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1)
    (S : Finset (DirichletCharacter ℂ q)) (hp : ∀ χ ∈ S, χ.IsPrimitive)
    (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let E := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let F :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          S.card * (2 * T * E ^ 4))
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          (F *
            (W ^ 2 *
              (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  intro L M B W E F
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply
    (graham_window_of_L_fourth hq hU hUV ha ha' S (fun χ hχ ↦ primitive_ne_principal hq (hp χ hχ)) Z
        hlo hhi hT hr hZ).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hB
  exact
    mul_le_mul_of_nonneg_right (primitive_LFunction_fourth_le hq hN ha hT S hp)
      (fourth_window_nonneg q V _ _ (zero_le_one.trans hT) hV)

/-- For primitive characters, bound the two translated intervals at distance d from
each zero by the fourth moment on the enlarged height interval and the local zero count. -/
theorem primitive_graham_shell_le {q U V N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T d : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hd : 0 ≤ d) (S : Finset (DirichletCharacter ℂ q)) (hpS : ∀ χ ∈ S, χ.IsPrimitive)
    (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let H := T + 2 * d
    let E := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + H) / a)
    let F :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * H) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          S.card * (2 * H * E ^ 4))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ((∫ t in (ρ.im - 2 * d)..(ρ.im - d), f χ t) +
                ∫ t in (ρ.im + d)..(ρ.im + 2 * d), f χ t)) ≤
        (2 * B) *
          Real.sqrt
            (F *
              (W ^ 2 *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * H) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  classical
  intro H E F W B M f hZ
  have hH : 1 ≤ H := by
    dsimp only [H]; linarith only [hT, hd]
  have hlog : 0 ≤ Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) :=
    Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))])
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog (Real.log_nonneg (by norm_num only)))
  have hS (χ) (hχ : χ ∈ S) : χ ≠ 1 := primitive_ne_principal hq (hpS χ hχ)
  have hg := graham_product_fourth_moments U V a H (zero_le_one.trans hH) S hS
  have hL := primitive_LFunction_fourth_le hq hN ha hH S hpS
  have hM := graham_mollifier_fourth_le hU hUV ha ha' hH S
  have hpos : 0 ≤ ∑ χ ∈ S, ∫ t in (-H)..H, ‖M χ t‖ ^ 4 :=
    Finset.sum_nonneg fun χ _ ↦
      intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hH))
        (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hLpos :=
    (Finset.sum_nonneg
          (fun χ (_ : χ ∈ S) ↦
            intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hH))
              (fun t _ ↦ pow_nonneg (norm_nonneg (χ.LFunction ⟨a, t⟩)) 4))).trans
      hL
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hg.trans (mul_le_mul hL hM hpos hLpos)))
        (mul_nonneg (by norm_num only) hB))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  have hχ' : χ ≠ 1 := primitive_ne_principal hq (hpS χ hχ)
  have hz : Continuous (fun t : ℝ ↦ (⟨a, t⟩ : ℂ)) := by
    have h : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact h.congr (fun t ↦ Complex.re_add_im (⟨a, t⟩ : ℂ))
  have hc := (differentiable_graham_mollifier χ U V 0).continuous.comp hz
  have hm : Continuous (M χ) := by simpa only [Function.comp_def, zero_add, M] using hc
  have hf : Continuous (f χ) :=
    ((((χ.differentiable_LFunction hχ').continuous.comp hz).mul hm).norm.pow 2)
  have hp (t : ℝ) : 0 ≤ f χ t := sq_nonneg _
  let I := ∫ t in (-H)..H, f χ t
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith only [hH]) (fun t _ ↦ hp t)
  have hm' := wide_window_order_le (R := T) hq hχ' (Z χ) hlo hhi (by linarith only [hT]) (hZ χ hχ) 0
  rw [Finset.filter_eq_self.mpr
      (fun ρ hρ ↦ by
        rw [sub_zero]
        linarith only [(hZ χ hχ ρ hρ).2.2.1])] at hm'
  apply
    le_trans _
      ((mul_le_mul_of_nonneg_right hm' (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hI)).trans_eq
        (show B * (2 * I) = 2 * B * I by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have ht := (hZ χ hχ ρ hρ).2.2.1
  have h₁ := neg_abs_le ρ.im
  have h₂ := le_abs_self ρ.im
  have hsub (x y : ℝ) (hx : -H ≤ x) (hxy : x ≤ y) (hy : y ≤ H) : (∫ t in x..y, f χ t) ≤ I :=
    intervalIntegral.integral_mono_interval hx hxy hy (Filter.Eventually.of_forall hp)
      (hf.intervalIntegrable _ _)
  dsimp only [H] at hsub
  rw [two_mul I]
  apply add_le_add <;> apply hsub <;> linarith only [ht, h₁, h₂, hd]

/-- The second moment of the paired Perron integrals over one dyadic shell for primitive
characters is bounded using the primitive fourth moment at any positive truncation length. -/
theorem primitive_paired_shell_le {q U V X N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T d : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hd : 0 < d) (hX : 0 < X) (has : a < σ) (S : Finset (DirichletCharacter ℂ q))
    (hpS : ∀ χ ∈ S, χ.IsPrimitive) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let H := T + 2 * d
    let E := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + H) / a)
    let L :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * H) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          S.card * (2 * H * E ^ 4))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ‖(∫ y in (-2 * d)..(-d), F χ ρ y) + ∫ y in d..(2 * d), F χ ρ y‖ ^ 2) ≤
        (2 * ((P / d ^ 2) ^ 2 * d)) *
          ((2 * B) *
            Real.sqrt
              (L *
                (W ^ 2 *
                  (8 * Real.pi * (6 * V + 4 * (2 + q) * H) *
                    (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V)))))) := by
  classical
  intro H E L W B P F hZ
  let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
    ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
  let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ ‖χ.LFunction ⟨a, t⟩ * M χ t‖ ^ 2
  let c := 2 * ((P / d ^ 2) ^ 2 * d)
  have hc : 0 ≤ c := by exact mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hd.le)
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left
        (primitive_graham_shell_le hq hN hU hUV ha ha' hlo hhi hT hd.le S hpS Z hZ) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨hl, hh, _, _⟩ := hZ χ hχ ρ hρ
  have hχ' : χ ≠ 1 := primitive_ne_principal hq (hpS χ hχ)
  have hi :=
    graham_dyadic_ray_energy hq hχ' hU hUV hX ρ (show -1 < a - ρ.re by linarith only [ha, hh])
      (sub_neg.mpr (has.trans_le hl)) ha (show ρ.re + (a - ρ.re) = a by ring) hd
  apply hi.trans
  have he :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX : (1 : ℝ) ≤ X)
      (show a - ρ.re ≤ a - σ by linarith only [hl])
  have hn (l r : ℝ) (hlr : l ≤ r) : 0 ≤ ∫ t in l..r, f χ t :=
    intervalIntegral.integral_nonneg hlr (fun _ _ ↦ sq_nonneg _)
  apply
    mul_le_mul_of_nonneg_right _
      (add_nonneg (hn _ _ (by linarith only [hd])) (hn _ _ (by linarith only [hd])))
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply mul_le_mul_of_nonneg_right _ hd.le
  exact
    pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
      (div_le_div_of_nonneg_right he (sq_nonneg d)) 2

/-- Upper bound for the paired-shell second moment at radius d and truncation N
for a family of s primitive characters. -/
noncomputable def primitiveShellBound (q U V s N : ℕ) (a T B P d : ℝ) : ℝ :=
  let H := T + 2 * d
  let E := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + H) / a)
  let L :=
    8 *
      (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * H) *
          ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
        s * (2 * H * E ^ 4))
  let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
  (2 * ((P / d ^ 2) ^ 2 * d)) *
    ((2 * B) *
      Real.sqrt
        (L *
          (W ^ 2 *
            (8 * Real.pi * (6 * V + 4 * (2 + q) * H) *
              (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))))

/-- Choose a separate positive truncation on each of the first k paired shells of a
primitive zero family, and sum the remaining Abel bounds geometrically. -/
theorem primitive_tail_split_le {q U V X : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {a σ T R : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T)
    (hR : 0 < R) (hX : 0 < X) (has : a < σ) (k : ℕ) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let A :=
      @Finset.filter _ (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) (Classical.decPred _) S
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    (∀ χ ∈ S, ¬χ.IsPrimitive → Z χ = ∅) →
      (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∑ χ ∈ S,
          ∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
              ‖(∫ y in Set.Iic (-R), F χ ρ y) + ∫ y in Set.Ioi R, F χ ρ y‖ ^ 2) ≤
        ((∑ n ∈ Finset.range k,
              Real.sqrt (primitiveShellBound q U V A.card (N n) a T B P (2 ^ n * R))) +
            Real.sqrt K *
              (Real.sqrt (shellMomentFactor q V a T (2 ^ k * R)) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
          2 := by
  classical
  intro S S₀ B P K F hempty hZ
  let I := (χ : S) × (Z χ.val)
  have sumI (f : DirichletCharacter ℂ q → ℂ → ℝ) :
    (∑ i : I, f i.1 i.2) = ∑ χ ∈ S, ∑ ρ ∈ Z χ, f χ ρ := by
    rw [Fintype.sum_sigma]
    exact
      (Finset.sum_congr rfl (fun χ _ ↦ (Z χ.val).sum_coe_sort (f χ.val))).trans
        (S.sum_coe_sort (fun χ ↦ ∑ ρ ∈ Z χ, f χ ρ))
  let w := fun i : I ↦ (analyticOrderNatAt i.1.val.completedLFunction i.2.val : ℝ)
  let d := fun n : ℕ ↦ (2 : ℝ) ^ n * R
  let A := fun n (i : I) ↦
    (∫ y in (-d (n + 1))..(-d n), F i.1 i.2 y) + ∫ y in d n..d (n + 1), F i.1 i.2 y
  let v := fun i : I ↦ (∫ y in Set.Iic (-R), F i.1 i.2 y) + ∫ y in Set.Ioi R, F i.1 i.2 y
  have hv (i : I) : HasSum (fun n ↦ A n i) (v i) := by
    obtain ⟨hl, hh, _⟩ := hZ i.1 i.1.property i.2 i.2.property
    apply hasSum_dyadic_ray_pair _ hR
    apply integrable_graham_perron_left hq (Finset.mem_erase.mp i.1.property).1 hU hUV hX
    · linarith only [ha, hh]
    · linarith only [has, hl]
    · linarith only [ha]
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hlog : 0 ≤ Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) :=
    Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))])
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog (Real.log_nonneg (by norm_num only)))
  have hK : 0 ≤ K := by exact shell_tail_coeff_nonneg P a _ hB hV
  have hb (n : ℕ) :
    Real.sqrt (∑ i, w i * ‖A n i‖ ^ 2) ≤
      Real.sqrt K * Real.sqrt (shellMomentFactor q V a T (d n)) := by
    rw [← Real.sqrt_mul hK]
    apply Real.sqrt_le_sqrt
    have hd : 0 < d n := by
      dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR
    have hs := graham_paired_shell_moment_le hq hU hUV ha ha' hlo hhi hT hd hX has Z hZ
    have hd' : d (n + 1) = 2 * d n := by
      dsimp only [d]; rw [pow_succ]; ring
    simp only [A, w, hd', ← neg_mul]
    rw [sumI
        (fun χ ρ ↦
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ‖(∫ y in (-2 * d n)..(-d n), F χ ρ y) + ∫ y in d n..(2 * d n), F χ ρ y‖ ^ 2)]
    apply hs.trans_eq
    dsimp only [K, P, B, shellMomentFactor]
    rw [shell_decay_sq _ hd]
    ring
  let g (n : ℕ) :=
    if n < k then Real.sqrt (primitiveShellBound q U V S₀.card (N n) a T B P (d n))
    else Real.sqrt K * Real.sqrt (shellMomentFactor q V a T (d n))
  have hnear (n : ℕ) :
    Real.sqrt (∑ i, w i * ‖A n i‖ ^ 2) ≤
      Real.sqrt (primitiveShellBound q U V S₀.card (N n) a T B P (d n)) := by
    apply Real.sqrt_le_sqrt
    have hd : d (n + 1) = 2 * d n := by
      dsimp only [d]; rw [pow_succ]; ring
    simp only [A, w, hd, ← neg_mul]
    rw [sumI
        (fun χ ρ ↦
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ‖(∫ y in (-2 * d n)..(-d n), F χ ρ y) + ∫ y in d n..(2 * d n), F χ ρ y‖ ^ 2)]
    have hp (χ) (hχ : χ ∈ S₀) := (Finset.mem_filter.mp hχ).2
    apply
      le_trans _
        (primitive_paired_shell_le hq (hN n) hU hUV ha ha' hlo hhi hT
          (show 0 < d n by
            dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR)
          hX has S₀ hp Z (fun χ hχ ↦ hZ χ (Finset.mem_filter.mp hχ).1))
    apply le_of_eq
    apply (Finset.sum_subset (Finset.filter_subset _ S) _).symm
    intro χ hχ hn
    have he := hempty χ hχ (fun h ↦ hn (Finset.mem_filter.mpr ⟨hχ, h⟩))
    rw [he, Finset.sum_empty]
  have hdk : 0 < d k := by
    dsimp only [d]; exact mul_pos (pow_pos zero_lt_two _) hR
  obtain ⟨hs', hb'⟩ := shellMomentFactor_dyadic_sum q V ha ha'.le (zero_le_one.trans hT) hdk
  have hshift (i : ℕ) :
    g (i + k) = Real.sqrt K * Real.sqrt (shellMomentFactor q V a T (2 ^ i * d k)) := by
    simp only [g, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left k i)), d, pow_add, mul_assoc]
  have hgs : Summable g :=
    (summable_nat_add_iff k).mp
      (by
        simp_rw [hshift]
        exact hs'.mul_left _)
  have h :=
    shell_family_moment_le w (fun _ ↦ Nat.cast_nonneg _) A v hv hgs
      (fun n ↦ by
        by_cases hn : n < k
        · simpa only [g, ite_eq_left hn] using hnear n
        · simpa only [g, ite_eq_right hn] using hb n)
  dsimp only [w, v] at h
  rw [sumI
      (fun χ ρ ↦
        (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
          ‖(∫ y in Set.Iic (-R), F χ ρ y) + ∫ y in Set.Ioi R, F χ ρ y‖ ^ 2)] at h
  apply h.trans
  apply
    pow_le_pow_left₀
      (tsum_nonneg
        (fun n ↦ by
          dsimp only [g]
          split
          · exact Real.sqrt_nonneg _
          · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [← hgs.sum_add_tsum_nat_add k]
  apply add_le_add
  · exact Finset.sum_le_sum fun n hn ↦ le_of_eq (ite_eq_left (Finset.mem_range.mp hn))
  · simp_rw [hshift]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)

/-- At the left endpoint, a fourth-moment error coefficient at least q cubed forces
the polynomial or central power to reach q for every positive truncation length. -/
theorem primitive_central_power_floor {q a U X N Y : ℝ} (hq : 1 ≤ q) (hY : q ^ 3 ≤ Y)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 73 / 125) (hN : 0 < N) (hU : 0 < U) (hUX : U ≤ X) :
    let σ : ℝ := 73 / 125
    let x := max N (Real.sqrt Y * N ^ (-2 * a))
    q ≤ max (X * (U * U ^ (-2 * σ))) ((X ^ (a - σ)) ^ 2 * (x * Real.sqrt q)) := by
  intro σ x
  have hq₀ := zero_lt_one.trans_le hq
  have hx := hU.trans_le hUX
  by_cases h : q ^ (5 / 4 : ℝ) ≤ X
  · apply le_trans _ (le_max_left _ _)
    have hp :=
      Real.rpow_le_rpow (Real.rpow_nonneg hq₀.le _) h (by norm_num only [σ] : 0 ≤ 2 - 2 * σ)
    rw [← Real.rpow_mul hq₀.le] at hp
    have hu := Real.rpow_le_rpow_of_nonpos hU hUX (by norm_num only [σ] : 1 - 2 * σ ≤ 0)
    have hh := mul_le_mul_of_nonneg_left hu hx.le
    rw [mul_comm X, ← Real.rpow_add_one hx.ne'] at hh
    rw [show U ^ (1 - 2 * σ) = U * U ^ (-2 * σ) by
        rw [sub_eq_add_neg, Real.rpow_add hU, Real.rpow_one, neg_mul]] at hh
    apply le_trans _ hh
    apply
      le_trans _
        (hp.trans_eq
          (by
            congr 1; ring))
    exact
      (Real.rpow_one q).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hq (by norm_num only [σ]))
  · apply le_trans _ (le_max_right _ _)
    have hp := Real.rpow_le_rpow_of_nonpos hx (le_of_not_ge h) (sub_nonpos.mpr ha')
    have he : 0 < 2 + 4 * a := by linarith only [ha]
    have hy := (pow_pos hq₀ 3).trans_le hY
    have hh : q ^ (3 * (1 / (2 + 4 * a))) ≤ x := by
      apply le_trans _ (fourth_cutoff_power_floor hy hN (by linarith only [ha]))
      rw [Real.rpow_mul hq₀.le, show (3 : ℝ) = (3 : ℕ) by norm_num only, Real.rpow_natCast]
      exact Real.rpow_le_rpow (pow_nonneg hq₀.le _) hY (div_nonneg zero_le_one he.le)
    apply
      le_trans _
        (mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg (Real.rpow_nonneg hq₀.le _) _) hp 2)
          (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg q))
          (mul_nonneg (Real.rpow_nonneg hq₀.le _) (Real.sqrt_nonneg _)) (sq_nonneg _))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq₀.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq₀.le,
      ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
    exact
      (Real.rpow_one q).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hq
          (by
            push_cast
            have hlin : 5 / 4 - a ≤ 3 * (1 / (2 + 4 * a)) := by
              rw [← div_eq_mul_one_div, le_div_iff₀ he]
              nlinarith only [sq_nonneg (a - 1 / 2), ha]
            linarith only [hlin, ha]))

/-- At prime level the nonprincipal characters all have full conductor,
so the primitive subfamily has exactly q minus two members. -/
theorem prime_primitive_card {q : ℕ} [NeZero q] (hp : q.Prime) :
    let S := @Finset.erase _ (Classical.decEq (DirichletCharacter ℂ q)) Finset.univ 1
    (@Finset.filter _ (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) (Classical.decPred _)
          S).card =
      q - 2 := by
  classical
  intro S
  rw [Finset.filter_eq_self.mpr
      (fun χ hχ ↦
        (DirichletCharacter.isPrimitive_def _).2
          ((Nat.dvd_prime hp).mp χ.conductor_dvd_level |>.resolve_left
            (fun h ↦
              (Finset.mem_erase.mp hχ).1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))))]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hp, Nat.sub_sub]

/-- At prime level at least five, the full primitive family's Abel coefficient
meets the cubic threshold in the central power obstruction. -/
theorem prime_primitive_error_floor {q : ℕ} [NeZero q] (hp : q.Prime) (hq : 5 ≤ q) {a T : ℝ}
    (ha : 0 < a) (hT : 1 ≤ T) :
    let S := @Finset.erase _ (Classical.decEq (DirichletCharacter ℂ q)) Finset.univ 1
    let A :=
      @Finset.filter _ (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) (Classical.decPred _) S
    let Q := Real.sqrt q * (1 + Real.log q) * (1 + (a + T) / a)
    (q : ℝ) ^ 3 ≤ A.card * (2 * T * Q ^ 4) := by
  intro S A Q
  have hc : A.card = q - 2 := prime_primitive_card hp
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ q by linarith only [hq'])
  have hQ : Real.sqrt q ≤ Q := by
    apply
      le_trans
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith only [hl] : 1 ≤ 1 + Real.log q))
    apply le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hl]))
    linarith only [div_nonneg (show 0 ≤ a + T by linarith only [ha, hT]) ha.le]
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hQ 4
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)] at hpow
  have hcard : (q : ℝ) ≤ (A.card : ℝ) * (2 * T) := by
    rw [hc, Nat.cast_sub (by exact le_trans (by decide : 2 ≤ 5) hq), Nat.cast_ofNat]
    nlinarith only [hq',
      mul_nonneg (show 0 ≤ (q : ℝ) - 2 by linarith only [hq']) (sub_nonneg.mpr hT)]
  rw [← mul_assoc]
  exact
    (show (q : ℝ) ^ 3 = q * (q : ℝ) ^ 2 by ring).le.trans
      (mul_le_mul hcard hpow (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (zero_le_one.trans hT))))

/-- For the full primitive family at prime level the left-endpoint obstruction holds
for every positive truncation and every admissible pair of detector lengths. -/
theorem prime_primitive_central_floor {q : ℕ} [NeZero q] (hp : q.Prime) (hq : 5 ≤ q) {a T U X N : ℝ}
    (ha : 1 / 2 ≤ a) (has : a ≤ 73 / 125) (hT : 1 ≤ T) (hN : 0 < N) (hU : 0 < U) (hUX : U ≤ X) :
    let σ : ℝ := 73 / 125
    let Q := Real.sqrt q * (1 + Real.log q) * (1 + (a + T) / a)
    let Y := ((q - 2 : ℕ) : ℝ) * (2 * T * Q ^ 4)
    (q : ℝ) ≤
      max (X * (U * U ^ (-2 * σ)))
        ((X ^ (a - σ)) ^ 2 * (max N (Real.sqrt Y * N ^ (-2 * a)) * Real.sqrt q)) := by
  have h := prime_primitive_error_floor hp hq (by linarith only [ha] : 0 < a) hT
  dsimp only at h
  rw [prime_primitive_card hp] at h
  exact primitive_central_power_floor (Nat.one_le_cast.mpr hp.one_le) h ha has hN hU hUX

/-- The coefficient at k in the square of a weighted length-N Dirichlet polynomial,
formed by summing over ordered factor pairs in the original support. -/
noncomputable def weightedPairCoeff (w : ℕ → ℂ) (N k : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 * p.2 = k), w p.1 * w p.2

/-- Squaring the weighted character polynomial gives its ordered-pair convolution. -/
theorem weighted_sq_eq_pair_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, w n * χ n * (n : ℂ) ^ (-s)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 (N ^ 2), weightedPairCoeff w N k * (χ k * (k : ℂ) ^ (-s)) := by
  let S := Finset.Icc 1 N
  let f (k : ℕ) := χ k * (k : ℂ) ^ (-s)
  have hm (m n : ℕ) : f m * f n = f (m * n) := by
    simp only [f, Nat.cast_mul, map_mul, Complex.natCast_mul_cpow]
    ring
  have hmap (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) : p.1 * p.2 ∈ Finset.Icc 1 (N ^ 2) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact
      Finset.mem_Icc.mpr
        ⟨Nat.mul_pos (Finset.mem_Icc.mp h₁).1 (Finset.mem_Icc.mp h₂).1,
          (Nat.mul_le_mul (Finset.mem_Icc.mp h₁).2 (Finset.mem_Icc.mp h₂).2).trans_eq (sq N).symm⟩
  change (∑ n ∈ S, w n * χ n * (n : ℂ) ^ (-s)) ^ 2 = _
  simp_rw [mul_assoc (w _) (χ _) _]
  change (∑ n ∈ S, w n * f n) ^ 2 = _
  rw [sq, Finset.sum_mul_sum]
  simp_rw [mul_mul_mul_comm (w _) (f _) (w _) (f _), hm]
  rw [← Finset.sum_product S S (fun p ↦ (w p.1 * w p.2) * f (p.1 * p.2)), ←
    Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    _ = ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2 = k), (w p.1 * w p.2) * f k :=
      Finset.sum_congr rfl fun p hp ↦
        congrArg (fun j ↦ (w p.1 * w p.2) * f j) (Finset.mem_filter.mp hp).2
    _ = _ := by
      rw [← Finset.sum_mul]; rfl

/-- At fixed modulus the fourth moment of weighted length-N character polynomials is bounded
by the hybrid mean-square length factor at N² times the squared pair-count energy. -/
theorem weighted_fourth_hybrid_le {q : ℕ} [NeZero q] (w : ℕ → ℂ) (N : ℕ) (a T : ℝ) (hT : 1 ≤ T) :
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 N, w n * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let b := fun n : ℕ ↦ weightedPairCoeff w N n * (n : ℂ) ^ (-(a : ℂ))
    (∑ χ, ∫ t in (-T)..T, ‖P χ t‖ ^ 4) ≤
      8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
        ∑ n ∈ Finset.Icc 1 (N ^ 2), ‖b n‖ ^ 2 := by
  intro P b
  let S := Finset.Icc 1 (N ^ 2)
  have he (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (P χ t) ^ 2 = hybridDirichletPoly S (fun n ↦ b n * χ n) t := by
    rw [show P χ t ^ 2 = _ from weighted_sq_eq_pair_sum χ w N ⟨a, t⟩, hybridDirichletPoly]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    have hz : -(⟨a, t⟩ : ℂ) = -(a : ℂ) + (-(t : ℂ) * Complex.I) := by
      apply Complex.ext <;>
        simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          neg_zero, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    rw [hz, Complex.cpow_add _ _ h₀, Complex.cpow_def_of_ne_zero h₀ (-(t : ℂ) * Complex.I), ←
      Complex.natCast_log]
    dsimp only [b]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    ring_nf
  have hn (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖P χ t‖ ^ 4 = ‖hybridDirichletPoly S (fun n ↦ b n * χ n) t‖ ^ 2 := by
    rw [← he, norm_pow]
    ring
  simp only [hn]
  exact fixed_level_hybrid_le S (fun n hn ↦ Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hn)) T hT b

/-- For the Graham mollifier, the hybrid fourth moment retains the signed
convolution coefficients and has polynomial length V squared. -/
theorem graham_fourth_convolution_le {q : ℕ} [NeZero q] (U V : ℕ) (a T : ℝ) (hT : 1 ≤ T) :
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, w n * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    (∑ χ, ∫ t in (-T)..T, ‖M χ t‖ ^ 4) ≤
      8 * Real.pi * (6 * (V ^ 2 : ℕ) + 4 * (2 + q) * T) *
        ∑ n ∈ Finset.Icc 1 (V ^ 2), ‖weightedPairCoeff w V n * (n : ℂ) ^ (-(a : ℂ))‖ ^ 2 := by
  exact weighted_fourth_hybrid_le (q := q) _ V a T hT

/-- Uniformly bounded weights give at most the squared weight bound per ordered factor pair. -/
theorem weightedPairCoeff_norm_le {N : ℕ} (w : ℕ → ℂ) {B : ℝ} (hw : ∀ n ∈ Finset.Icc 1 N, ‖w n‖ ≤ B)
    (k : ℕ) : ‖weightedPairCoeff w N k‖ ≤ (prefixPairCount N k : ℝ) * B ^ 2 := by
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) (fun p hp ↦ ?_))
  · simp only [prefixPairCount, Finset.sum_const, nsmul_eq_mul, le_refl]
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  rw [norm_mul, sq]
  exact mul_le_mul (hw _ hm) (hw _ hn) (norm_nonneg _) ((norm_nonneg _).trans (hw _ hm))

/-- At real part at least one half the squared convolution energy is bounded by
the fourth power of the weight bound and two harmonic sums. -/
theorem weighted_pair_energy_le {N : ℕ} (w : ℕ → ℂ) {B a : ℝ} (ha : 1 / 2 ≤ a)
    (hw : ∀ n ∈ Finset.Icc 1 N, ‖w n‖ ≤ B) :
    (∑ k ∈ Finset.Icc 1 (N ^ 2), ‖weightedPairCoeff w N k * (k : ℂ) ^ (-(a : ℂ))‖ ^ 2) ≤
      B ^ 4 *
        ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) := by
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (prefix_pair_energy_le N ha)
        (Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have h := pow_le_pow_left₀ (norm_nonneg _) (weightedPairCoeff_norm_le w hw k) 2
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

/-- The Graham mollifier fourth moment over any character family is bounded by the
hybrid length factor at V squared, four logarithmic weights, and harmonic sums. -/
theorem graham_fourth_harmonic_le {q U V : ℕ} [NeZero q] (hU : 0 < U) (hUV : U ≤ V) {a T : ℝ}
    (ha : 1 / 2 ≤ a) (hT : 1 ≤ T) (S : Finset (DirichletCharacter ℂ q)) :
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, w n * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    (∑ χ ∈ S, ∫ t in (-T)..T, ‖M χ t‖ ^ 4) ≤
      8 * Real.pi * (6 * (V ^ 2 : ℕ) + 4 * (2 + q) * T) *
        (Real.log ((V : ℝ) / U) ^ 4 *
          ((∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3 *
            (∑ j ∈ Finset.Icc 1 (V ^ 2), 1 / (j : ℝ)))) := by
  intro w M
  apply
    (Finset.sum_le_univ_sum_of_nonneg
        (fun χ ↦
          intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hT))
            (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4))).trans
  apply (graham_fourth_convolution_le (q := q) U V a T hT).trans
  apply mul_le_mul_of_nonneg_left _ (fixed_sieve_nonneg q (V ^ 2) (zero_le_one.trans hT))
  apply weighted_pair_energy_le w ha
  intro n hn
  simpa only [w, Complex.norm_real, Real.norm_eq_abs] using
    Arithmetic.abs_grahamWeight_le hU hUV (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

/-- For nonprincipal zeros, the mollifier factor in the local product moment can
use the smaller of the pointwise-strip and convolution fourth-moment estimates. -/
theorem graham_window_min_fourth_le {q : ℕ} [NeZero q] (hq : 1 < q) {U V : ℕ} (hU : 0 < U)
    (hUV : U ≤ V) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (S : Finset (DirichletCharacter ℂ q))
    (hS : ∀ χ ∈ S, χ ≠ 1) (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let G :=
      8 * Real.pi * (6 * (V ^ 2 : ℕ) + 4 * (2 + q) * T) *
        (Real.log ((V : ℝ) / U) ^ 4 *
          ((∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (V ^ 2), 1 / (j : ℝ))))
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          ((∑ χ ∈ S, ∫ t in (-T)..T, ‖L χ t‖ ^ 4) *
            min G
              (W ^ 2 *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  intro L M B W G
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply (graham_window_fourth_moments hq U V a S hS Z hlo hhi (zero_le_one.trans hT) hr hZ).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hB
  apply
    mul_le_mul_of_nonneg_left
      (le_min (graham_fourth_harmonic_le hU hUV ha hT S)
        (graham_mollifier_fourth_le hU hUV ha ha' hT S))
  exact
    Finset.sum_nonneg fun χ _ ↦
      intervalIntegral.integral_nonneg (neg_le_self (zero_le_one.trans hT))
        (fun t _ ↦ pow_nonneg (norm_nonneg _) _)

/-- For primitive characters, combine the explicit L-function fourth moment with
both mollifier bounds on the central windows of the zero family. -/
theorem primitive_window_min_fourth_le {q : ℕ} [NeZero q] (hq : 1 < q) {U V N : ℕ} (hN : 0 < N)
    (hU : 0 < U) (hUV : U ≤ V) {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1)
    (S : Finset (DirichletCharacter ℂ q)) (hp : ∀ χ ∈ S, χ.IsPrimitive)
    (Z : DirichletCharacter ℂ q → Finset ℂ) {σ T r : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (hZ : ∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let L := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦ χ.LFunction ⟨a, t⟩
    let M := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))
    let B :=
      (⌈4 * r⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let G :=
      8 * Real.pi * (6 * (V ^ 2 : ℕ) + 4 * (2 + q) * T) *
        (Real.log ((V : ℝ) / U) ^ 4 *
          ((∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (V ^ 2), 1 / (j : ℝ))))
    let E := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let F :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          S.card * (2 * T * E ^ 4))
    (∑ χ ∈ S,
        ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℝ) *
            ∫ t in (ρ.im - r)..(ρ.im + r), ‖L χ t * M χ t‖ ^ 2) ≤
      B *
        Real.sqrt
          (F *
            min G
              (W ^ 2 *
                (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                  (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))) := by
  intro L M B W G E F
  have hG : 0 ≤ G := by
    exact
      mul_nonneg (fixed_sieve_nonneg q (V ^ 2) (zero_le_one.trans hT))
        (mul_nonneg (Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) _)
          (mul_nonneg (pow_nonneg (fixed_harmonic_nonneg V) _) (fixed_harmonic_nonneg (V ^ 2))))
  have hV := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hU.trans_le hUV))
  have hB : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg
        (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
        (Real.log_nonneg (by norm_num only)))
  apply
    (graham_window_min_fourth_le hq hU hUV ha ha' S (fun χ hχ ↦ primitive_ne_principal hq (hp χ hχ))
        Z hlo hhi hT hr hZ).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hB
  exact
    mul_le_mul_of_nonneg_right (primitive_LFunction_fourth_le hq hN ha hT S hp)
      (le_min hG (fourth_window_nonneg q V _ _ (zero_le_one.trans hT) hV))

/-- Count contour detections with multiplicity in primitive zero families using
Pólya–Vinogradov on the central interval and the summed dyadic bound on both tails. -/
theorem primitive_contour_count_le {q U V X N : ℕ} (hN : 0 < N) [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U ≤ V) {a σ T R : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hT : 1 ≤ T) (hR : 1 / 4 ≤ R) (hX : 0 < X) {D : ℝ} (hD : 0 ≤ D) (has : a < σ) (k : ℕ)
    (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (Z : DirichletCharacter ℂ q → Finset ℂ) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let A :=
      @Finset.filter _ (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) (Classical.decPred _) S
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let F := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) (y : ℝ) ↦
      grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)
    let C := P / ((σ - a) * a)
    let J := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let G :=
      8 * Real.pi * (6 * (V ^ 2 : ℕ) + 4 * (2 + q) * T) *
        (Real.log ((V : ℝ) / U) ^ 4 *
          ((∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (V ^ 2), 1 / (j : ℝ))))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let E := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let H :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          A.card * (2 * T * E ^ 4))
    (∀ χ ∈ S, ¬χ.IsPrimitive → Z χ = ∅) →
      (∀ χ ∈ S, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + R ≤ T ∧ χ.completedLFunction ρ = 0) →
      (∀ χ ∈ S, ∀ ρ ∈ Z χ, D ≤ ‖(2 * Real.pi : ℝ)⁻¹ • ∫ y, F χ ρ y‖) →
      (∑ χ ∈ S, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) *
          (2 * Real.pi * D) ^ 2 ≤
        2 *
          ((C ^ 2 * (2 * R)) *
              (((⌈4 * R⌉₊ : ℝ) * J) *
                (Real.sqrt
                  (H *
                    min G
                      (W ^ 2 *
                        (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                          (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))))) +
            ((∑ n ∈ Finset.range k,
                  Real.sqrt (primitiveShellBound q U V A.card (M n) a T B P (2 ^ n * R))) +
                Real.sqrt K *
                  (Real.sqrt (shellMomentFactor q V a T (2 ^ k * R)) * (1 - Real.sqrt (1 / 2))⁻¹)) ^
              2) := by
  classical
  intro S A B P K F C J G W E H hempty hZ hd
  have hr : 0 < R := by linarith only [hR]
  have hS (χ) (hχ : χ ∈ S) : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  apply
    (graham_ray_pair_energy S Z hq hU hUV hX a R D ha hr hD hS
        (fun χ hχ ρ hρ ↦ ⟨has.trans_le (hZ χ hχ ρ hρ).1, (hZ χ hχ ρ hρ).2.1⟩) hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply
    add_le_add _
      (primitive_tail_split_le hq hU hUV ha ha' hlo hhi hT hr hX has k M hM Z hempty
        (fun χ hχ ρ hρ ↦ by
          obtain ⟨hl, hh, ht, hz⟩ := hZ χ hχ ρ hρ
          exact ⟨hl, hh, by linarith only [ht, hR], hz⟩))
  have hg :=
    primitive_window_min_fourth_le hq hN hU hUV ha ha' A (fun _ h ↦ (Finset.mem_filter.mp h).2) Z
      hlo hhi hT hR (fun χ hχ ↦ hZ χ (Finset.mem_filter.mp hχ).1)
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg C) (mul_nonneg zero_le_two hr.le)))
  have restrict (f : DirichletCharacter ℂ q → ℂ → ℝ) :
    (∑ χ ∈ S, ∑ ρ ∈ Z χ, f χ ρ) = ∑ χ ∈ A, ∑ ρ ∈ Z χ, f χ ρ := by
    apply (Finset.sum_subset (Finset.filter_subset _ S) _).symm
    intro χ hχ hn
    rw [hempty χ hχ (fun hp ↦ hn (Finset.mem_filter.mpr ⟨hχ, hp⟩)), Finset.sum_empty]
  rw [restrict, Finset.mul_sum]
  refine Finset.sum_le_sum fun χ hχ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [mul_left_comm (C ^ 2 * (2 * R))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hl := (hZ χ (Finset.mem_filter.mp hχ).1 ρ hρ).1
  have hh := (hZ χ (Finset.mem_filter.mp hχ).1 ρ hρ).2.1
  have ha₀ : 0 < a := by linarith only [ha]
  have hc : (X : ℝ) ^ (a - ρ.re) / (|a - ρ.re| * (1 + (a - ρ.re))) ≤ C := by
    apply
      div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (by linarith only [hl]))
        (mul_pos (sub_pos.mpr has) ha₀)
    rw [abs_of_neg (sub_neg.mpr (has.trans_le hl))]
    exact
      mul_le_mul (by linarith only [hl]) (by linarith only [hh]) ha₀.le (by linarith only [has, hl])
  apply
    mul_le_mul_of_nonneg_right _
      (intervalIntegral.integral_nonneg (by linarith only [hr]) (fun _ _ ↦ sq_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg zero_le_two hr.le)
  exact
    pow_le_pow_left₀
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (abs_nonneg _) (by linarith only [ha₀, hh])))
      hc 2

/-- For a finite family of nonprincipal zeros in the strip, bound the total multiplicity
by combining the finite polynomial detector with the fourth-moment contour estimate.
The positive truncation length can be chosen independently of the detector length. -/
theorem primitive_strip_count_le {q U V X k N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) (hU : 0 < U)
    (hUV : U < V) (hVX : V ≤ X) (hk : X + 1 ≤ 2 ^ k) {a σ T r : ℝ} (ha : 1 / 2 ≤ a) (has : a < σ)
    (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hT : 1 ≤ T) (hr : 1 / 4 ≤ r)
    (Z : DirichletCharacter ℂ q → Finset ℂ) (hempty : ∀ χ, ¬χ.IsPrimitive → Z χ = ∅) (l : ℕ)
    (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (hZ : ∀ χ, ∀ ρ ∈ Z χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let S : Finset (DirichletCharacter ℂ q) := @Finset.erase _ (Classical.decEq _) Finset.univ 1
    let S₀ :=
      @Finset.filter _ (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) (Classical.decPred _) S
    let D := Real.log ((V : ℝ) / U) * (1 - 1 / (X : ℝ)) / 2
    let B :=
      (⌈4 * T⌉₊ : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29))
    let P := (X : ℝ) ^ (a - σ)
    let K :=
      4 * P ^ 2 * B * (1 + (1 - a)⁻¹) ^ 2 * (8 * Real.pi) *
        (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))
    let C := P / ((σ - a) * a)
    let J := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let G :=
      8 * Real.pi * (6 * (V ^ 2 : ℕ) + 4 * (2 + q) * T) *
        (Real.log ((V : ℝ) / U) ^ 4 *
          ((∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (V ^ 2), 1 / (j : ℝ))))
    let W := Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - a) / (1 - a))
    let e := Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-a) * (1 + (a + T) / a)
    let H :=
      8 *
        (8 * Real.pi * (6 * (N ^ 2 : ℕ) + 4 * (2 + q) * T) *
            ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) ^ 3 * (∑ j ∈ Finset.Icc 1 (N ^ 2), 1 / (j : ℝ))) +
          S₀.card * (2 * T * e ^ 4))
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let E := (A * U) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))
    let w := (1 / 4 : ℝ) * (D / ((k : ℝ) + 1)) ^ 2
    let C₀ := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      (((k : ℝ) + 1) * (J * (C₀ * E) + 2 * (1 / 4 : ℝ) ^ 2 * (J * (C₀ * (Real.log X ^ 2 * E))))) /
          w +
        (2 *
            ((C ^ 2 * (2 * r)) *
                (((⌈4 * r⌉₊ : ℝ) * J) *
                  (Real.sqrt
                    (H *
                      min G
                        (W ^ 2 *
                          (8 * Real.pi * (6 * V + 4 * (2 + q) * T) *
                            (Real.log ((V : ℝ) / U) ^ 2 * (1 + Real.log V))))))) +
              ((∑ n ∈ Finset.range l,
                    Real.sqrt (primitiveShellBound q U V S₀.card (M n) a T B P (2 ^ n * r))) +
                  Real.sqrt K *
                    (Real.sqrt (shellMomentFactor q V a T (2 ^ l * r)) *
                      (1 - Real.sqrt (1 / 2))⁻¹)) ^
                2)) /
          (2 * Real.pi * D) ^ 2 := by
  classical
  intro S S₀ D B P K C J G W e H A₀ E w C₀
  have hp : Z 1 = ∅ := hempty 1 (fun h ↦ primitive_ne_principal hq h rfl)
  let small (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
    ‖(2 * Real.pi : ℝ)⁻¹ •
          ∫ y : ℝ, grahamPerronIntegrand χ U V X ρ (((a - ρ.re : ℝ) : ℂ) + y * Complex.I)‖ <
      D
  let A χ := (Z χ).filter (small χ)
  let L χ := (Z χ).filter (fun ρ ↦ ¬small χ ρ)
  let m (χ : DirichletCharacter ℂ q) (ρ : ℂ) := (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
  have hX := hU.trans_le (hUV.le.trans hVX)
  have hX' : 1 < X := lt_of_le_of_lt hU (hUV.trans_le hVX)
  have hD : 0 < D :=
    div_pos
      (mul_pos (Real.log_pos ((one_lt_div (by exact_mod_cast hU)).2 (by exact_mod_cast hUV)))
        (sub_pos.mpr
          ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hX'))).2 (by exact_mod_cast hX'))))
      (by norm_num only)
  have hs :=
    graham_small_contour_family_le hq hU hUV hVX hk T (1 / 4) σ hT (by norm_num only) le_rfl hlo hhi
      A (by simp only [A, hp, Finset.filter_empty])
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact ⟨h₁, h₂, by linarith only [h₃, hr], h₄⟩)
      (fun χ ρ hρ ↦ by
        obtain ⟨h₁, h₂, _⟩ := hZ χ ρ (Finset.mem_filter.mp hρ).1
        exact
          ⟨a - ρ.re, by linarith only [ha, h₂], by linarith only [has, h₁], by linarith only [ha],
            (Finset.mem_filter.mp hρ).2⟩)
  have hl :=
    primitive_contour_count_le hN hq hU hUV.le ha (has.trans_le hhi) hlo hhi hT hr hX hD.le has l M
      hM L (fun χ _ hn ↦ by simp only [L, hempty χ hn, Finset.filter_empty])
      (fun χ _ ρ hρ ↦ hZ χ ρ (Finset.mem_filter.mp hρ).1)
      (fun _ _ _ hρ ↦ le_of_not_gt (Finset.mem_filter.mp hρ).2)
  have hpart : (∑ χ, ∑ ρ ∈ A χ, m χ ρ) + (∑ χ, ∑ ρ ∈ L χ, m χ ρ) = ∑ χ, ∑ ρ ∈ Z χ, m χ ρ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ (Z χ).sum_filter_add_sum_filter_not (small χ) (m χ)
  have he := Finset.sum_erase_add Finset.univ (fun χ ↦ ∑ ρ ∈ L χ, m χ ρ) (Finset.mem_univ 1)
  simp only [L, hp, Finset.filter_empty, Finset.sum_empty, add_zero] at he
  change (∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ L χ, m χ ρ) * (2 * Real.pi * D) ^ 2 ≤ _ at hl
  rw [he] at hl
  rw [← hpart]
  refine
    add_le_add
      ((le_div_iff₀
            (show 0 < w by
              exact mul_pos (by norm_num only) (pow_pos (div_pos hD (Nat.cast_add_one_pos k)) _))).2
        ?_)
      ((le_div_iff₀ (pow_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hD) _)).2 hl)
  dsimp only [w]
  rw [mul_left_comm]
  apply hs.trans
  obtain ⟨he', hd'⟩ :=
    graham_smoothed_energy_le hU hUV.le (hUV.le.trans hVX) (by linarith only [hlo] : 1 / 2 < σ)
  have hJ : 0 ≤ J :=
    div_nonneg (Real.log_nonneg (by linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]))
      (Real.log_nonneg (by norm_num only))
  have hC : 0 ≤ C₀ := by
    dsimp only [C₀]; exact fixed_sieve_nonneg q X (zero_le_one.trans hT)
  apply mul_le_mul_of_nonneg_left _ ((Nat.cast_add_one_pos k).le)
  exact
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hC) hJ)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hC) hJ)
        (mul_nonneg zero_le_two (sq_nonneg _)))

/-- Product coefficients for a character prefix of length N and a weighted
polynomial of length V. -/
noncomputable def prefixWeightCoeff (w : ℕ → ℂ) (N V k : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 V)).filter (fun p ↦ p.1 * p.2 = k), w p.2

/-- Multiplying the prefix and weighted polynomial groups terms by their common product. -/
theorem prefix_mul_weight_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℕ → ℂ) (N V : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) *
        (∑ n ∈ Finset.Icc 1 V, w n * χ n * (n : ℂ) ^ (-s)) =
      ∑ k ∈ Finset.Icc 1 (N * V), prefixWeightCoeff w N V k * (χ k * (k : ℂ) ^ (-s)) := by
  let S := Finset.Icc 1 N
  let D := Finset.Icc 1 V
  let f (k : ℕ) := χ k * (k : ℂ) ^ (-s)
  have hm (m n : ℕ) : f m * f n = f (m * n) := by
    simp only [f, Nat.cast_mul, map_mul, Complex.natCast_mul_cpow]
    ring
  have hmap (p : ℕ × ℕ) (hp : p ∈ S ×ˢ D) : p.1 * p.2 ∈ Finset.Icc 1 (N * V) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact
      Finset.mem_Icc.mpr
        ⟨Nat.mul_pos (Finset.mem_Icc.mp h₁).1 (Finset.mem_Icc.mp h₂).1,
          Nat.mul_le_mul (Finset.mem_Icc.mp h₁).2 (Finset.mem_Icc.mp h₂).2⟩
  simp_rw [mul_assoc (w _) (χ _) _]
  change (∑ n ∈ S, f n) * (∑ n ∈ D, w n * f n) = _
  rw [Finset.sum_mul_sum]
  simp_rw [mul_left_comm (f _) (w _) (f _), hm]
  rw [← Finset.sum_product S D (fun p ↦ (w p.2) * f (p.1 * p.2)), ←
    Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    _ = ∑ p ∈ (S ×ˢ D).filter (fun p ↦ p.1 * p.2 = k), (w p.2) * f k :=
      Finset.sum_congr rfl fun p hp ↦ congrArg (fun j ↦ (w p.2) * f j) (Finset.mem_filter.mp hp).2
    _ = _ := by
      rw [← Finset.sum_mul]; rfl

/-- The mean square of the prefix times a weighted polynomial uses length N times V and the
energy of the signed convolution, retaining cancellation inside each coefficient. -/
theorem prefix_weight_hybrid_le {q : ℕ} [NeZero q] (w : ℕ → ℂ) (N V : ℕ) (a T : ℝ) (hT : 1 ≤ T) :
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))) *
        (∑ n ∈ Finset.Icc 1 V, w n * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ)))
    let b := fun n : ℕ ↦ prefixWeightCoeff w N V n * (n : ℂ) ^ (-(a : ℂ))
    (∑ χ, ∫ t in (-T)..T, ‖P χ t‖ ^ 2) ≤
      8 * Real.pi * (6 * (N * V : ℕ) + 4 * (2 + q) * T) *
        ∑ n ∈ Finset.Icc 1 (N * V), ‖b n‖ ^ 2 := by
  intro P b
  let S := Finset.Icc 1 (N * V)
  have he (χ : DirichletCharacter ℂ q) (t : ℝ) :
    P χ t = hybridDirichletPoly S (fun n ↦ b n * χ n) t := by
    rw [show P χ t = _ from prefix_mul_weight_eq χ w N V ⟨a, t⟩, hybridDirichletPoly]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    have hz : -(⟨a, t⟩ : ℂ) = -(a : ℂ) + (-(t : ℂ) * Complex.I) := by
      apply Complex.ext <;>
        simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          neg_zero, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    rw [hz, Complex.cpow_add _ _ h₀, Complex.cpow_def_of_ne_zero h₀ (-(t : ℂ) * Complex.I), ←
      Complex.natCast_log]
    dsimp only [b]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    ring_nf
  have hn (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖P χ t‖ ^ 2 = ‖hybridDirichletPoly S (fun n ↦ b n * χ n) t‖ ^ 2 := by rw [he]
  simp only [hn]
  exact fixed_level_hybrid_le S (fun n hn ↦ Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hn)) T hT b

/-- Before either truncation cuts a factor pair, the mixed coefficient is the full divisor sum. -/
theorem prefixWeightCoeff_eq_divisor_sum {N V k : ℕ} (w : ℕ → ℂ) (hk : 0 < k) (hN : k ≤ N)
    (hV : k ≤ V) : prefixWeightCoeff w N V k = ∑ d ∈ k.divisors, w d := by
  have he :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 V).filter (fun p ↦ p.1 * p.2 = k)) =
      k.divisorsAntidiagonal := by
    ext p
    constructor
    · exact fun h ↦ Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp h).2, hk.ne'⟩
    · intro h
      have hm := Nat.fst_mem_divisors_of_mem_antidiagonal h
      have hn := Nat.snd_mem_divisors_of_mem_antidiagonal h
      refine
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, (Nat.mem_divisorsAntidiagonal.mp h).1⟩
      · exact
          Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hm, (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hm)).trans hN⟩
      · exact
          Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hn, (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hn)).trans hV⟩
  rw [prefixWeightCoeff, he]
  exact Nat.sum_divisorsAntidiagonal' (fun _ d ↦ w d)

/-- At indices above one through both U and N the prefix times the Graham mollifier
has zero coefficient, by exact cancellation of the full divisor sum. -/
theorem graham_prefix_coeff_zero {N U V k : ℕ} (hk : 1 < k) (hN : k ≤ N) (hU : k ≤ U)
    (hUV : U ≤ V) : prefixWeightCoeff (fun d ↦ (Arithmetic.grahamWeight U V d : ℂ)) N V k = 0 := by
  rw [prefixWeightCoeff_eq_divisor_sum _ (zero_lt_one.trans hk) hN (hU.trans hUV)]
  exact_mod_cast Arithmetic.sum_grahamWeight_eq_zero hk hU hUV

/-- In the hybrid product estimate, the energy only sees index one and the
coefficients strictly above the smaller of the prefix and inner mollifier lengths. -/
theorem graham_prefix_product_energy_le {q U V N : ℕ} [NeZero q] (hUV : U ≤ V) (a T : ℝ)
    (hT : 1 ≤ T) :
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))) *
        (∑ n ∈ Finset.Icc 1 V, w n * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ)))
    (∑ χ, ∫ t in (-T)..T, ‖P χ t‖ ^ 2) ≤
      8 * Real.pi * (6 * (N * V : ℕ) + 4 * (2 + q) * T) *
        ∑ n ∈ (Finset.Icc 1 (N * V)).filter (fun n ↦ n = 1 ∨ min N U < n),
          ‖prefixWeightCoeff w N V n * (n : ℂ) ^ (-(a : ℂ))‖ ^ 2 := by
  intro w P
  apply (prefix_weight_hybrid_le (q := q) w N V a T hT).trans_eq
  congr 1
  apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
  intro n hn hnot
  have hh := not_or.mp (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn, h⟩))
  have hl := le_min_iff.mp (le_of_not_gt hh.2)
  change ‖prefixWeightCoeff w N V n * (n : ℂ) ^ (-(a : ℂ))‖ ^ 2 = 0
  rw [show prefixWeightCoeff w N V n = 0 from
      graham_prefix_coeff_zero (lt_of_le_of_ne (Finset.mem_Icc.mp hn).1 (Ne.symm hh.1)) hl.1 hl.2
        hUV,
    zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- Subtracting the constant term from the product of the prefix and the Graham
mollifier leaves a hybrid polynomial supported strictly above the cancellation range. -/
theorem graham_centered_product_le {q U V N : ℕ} [NeZero q] (hN : 0 < N) (hU : 0 < U) (hUV : U ≤ V)
    (a T : ℝ) (hT : 1 ≤ T) :
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let P := fun (χ : DirichletCharacter ℂ q) (t : ℝ) ↦
      (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ))) *
        (∑ n ∈ Finset.Icc 1 V, w n * χ n * (n : ℂ) ^ (-(⟨a, t⟩ : ℂ)))
    let b := fun n : ℕ ↦ prefixWeightCoeff w N V n * (n : ℂ) ^ (-(a : ℂ))
    (∑ χ, ∫ t in (-T)..T, ‖P χ t - w 1‖ ^ 2) ≤
      8 * Real.pi * (6 * (N * V : ℕ) + 4 * (2 + q) * T) *
        ∑ n ∈ Finset.Ioc (min N U) (N * V), ‖b n‖ ^ 2 := by
  intro w P b
  let S := Finset.Icc 1 (N * V)
  let D := Finset.Ioc (min N U) (N * V)
  have he (χ : DirichletCharacter ℂ q) (t : ℝ) :
    P χ t = hybridDirichletPoly S (fun n ↦ b n * χ n) t := by
    rw [show P χ t = _ from prefix_mul_weight_eq χ w N V ⟨a, t⟩, hybridDirichletPoly]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    have hz : -(⟨a, t⟩ : ℂ) = -(a : ℂ) + (-(t : ℂ) * Complex.I) := by
      apply Complex.ext <;>
        simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          neg_zero, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    rw [hz, Complex.cpow_add _ _ h₀, Complex.cpow_def_of_ne_zero h₀ (-(t : ℂ) * Complex.I), ←
      Complex.natCast_log]
    dsimp only [b]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    ring_nf
  have hc (χ : DirichletCharacter ℂ q) (t : ℝ) :
    P χ t - w 1 = hybridDirichletPoly D (fun n ↦ b n * χ n) t := by
    rw [he, hybridDirichletPoly, hybridDirichletPoly]
    have h₁ : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, Nat.mul_pos hN (hU.trans_le hUV)⟩
    rw [← Finset.sum_erase_add S _ h₁]
    have hb₁ : b 1 = w 1 := by
      simp only [b, prefixWeightCoeff_eq_divisor_sum w Nat.zero_lt_one hN (hU.trans_le hUV),
        Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow, mul_one]
    simp only [hb₁, Nat.cast_one, map_one, Real.log_one, mul_zero, neg_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one, add_sub_cancel_right]
    apply (Finset.sum_subset _ _).symm
    · intro n hn
      obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hn
      have hp := (le_min hN hU).trans_lt hl
      exact Finset.mem_erase.mpr ⟨hp.ne', Finset.mem_Icc.mpr ⟨hp.le, hh⟩⟩
    · intro n hn hd
      obtain ⟨hn₁, hnS⟩ := Finset.mem_erase.mp hn
      have h := Finset.mem_Icc.mp hnS
      have hm := le_of_not_gt (fun hl ↦ hd (Finset.mem_Ioc.mpr ⟨hl, h.2⟩))
      have hz :=
        graham_prefix_coeff_zero (lt_of_le_of_ne h.1 hn₁.symm) (hm.trans (min_le_left _ _))
          (hm.trans (min_le_right _ _)) hUV
      simp only [b, w, hz, zero_mul]
  simp only [hc]
  exact
    fixed_level_hybrid_le D
      (fun n hn ↦
        Finset.mem_Ioc.mpr
          ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2⟩)
      T hT b

/-- At a primitive L-function zero in the open critical strip, a prefix of fixed length
times the mollifier is controlled by the primitive character sum and the strip bound. -/
theorem primitive_prefix_product_at_zero {q U V N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N)
    (hU : 0 < U) (hUV : U ≤ V) {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) {s : ℂ}
    (hs : 0 < s.re) (hs' : s.re < 1) (hz : χ.LFunction s = 0) :
    let P := ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)
    let M := ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-s)
    ‖P * M‖ ≤
      (Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re)) *
        (Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - s.re) / (1 - s.re))) := by
  intro P M
  have hb (n : ℕ) (hn : n < q) : ‖∑ j ∈ Finset.Icc 1 n, χ j‖ ≤ Real.sqrt q * (1 + Real.log q) :=
    (Finset.le_sup' (s := Finset.range q) (fun k ↦ ‖∑ j ∈ Finset.Icc 1 k, χ j‖)
          (Finset.mem_range.mpr hn)).trans
      (primitive_prefix_log_le hq χ hp)
  have he := abel_error_of_prefix_bound hq (primitive_ne_principal hq hp) hs hN hb
  rw [hz, sub_zero] at he
  rw [norm_mul]
  exact
    mul_le_mul he (graham_mollifier_strip_norm χ hU hUV s hs.le hs') (norm_nonneg M)
      ((norm_nonneg P).trans he)

/-- A normalized Abel budget of one half forces the centered mixed polynomial
at every primitive zero satisfying the budget to have size at least half the first weight. -/
theorem primitive_centered_zero_detect {q U V N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N)
    (hU : 0 < U) (hUV : U ≤ V) {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) {s : ℂ}
    (hs : 0 < s.re) (hs' : s.re < 1) (hz : χ.LFunction s = 0)
    (hb :
      (Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re)) *
          ((V : ℝ) ^ (1 - s.re) / (1 - s.re)) ≤
        1 / 2) :
    let P := ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)
    let M := ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-s)
    Real.log ((V : ℝ) / U) / 2 ≤ ‖P * M - (Arithmetic.grahamWeight U V 1 : ℂ)‖ := by
  intro P M
  have hl :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hU : 0 < (U : ℝ))).2 (Nat.cast_le.mpr hUV))
  have he := primitive_prefix_product_at_zero hq hN hU hUV hp hs hs' hz
  have hc := mul_le_mul_of_nonneg_left hb hl
  have hw : ‖(Arithmetic.grahamWeight U V 1 : ℂ)‖ = Real.log ((V : ℝ) / U) := by
    simp only [Arithmetic.grahamWeight_of_le Nat.zero_lt_one hU hUV,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl]
  have ht := norm_sub_norm_le (Arithmetic.grahamWeight U V 1 : ℂ) (P * M)
  rw [hw, norm_sub_rev] at ht
  change ‖P * M‖ ≤ _ at he
  linarith only [ht,
    he.trans
      (by
        convert hc using 1; ring)]

/-- A single left edge controls the mollifier throughout the half-plane to its right. -/
theorem graham_mollifier_left_edge_le {q U V : ℕ} (χ : DirichletCharacter ℂ q) (hU : 0 < U)
    (hUV : U ≤ V) (z : ℂ) {σ : ℝ} (ha : 0 ≤ σ) (ha' : σ < 1) (hs : σ ≤ z.re) :
    ‖∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-z)‖ ≤
      Real.log ((V : ℝ) / U) * ((V : ℝ) ^ (1 - σ) / (1 - σ)) := by
  have hl := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hU)).2 (Nat.cast_le.mpr hUV))
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (prefix_rpow_le_integral V ha ha') hl)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
  have he := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos (α := ℝ).mpr h₁) (-z)
  simp only [Complex.ofReal_natCast, Complex.neg_re] at he
  rw [norm_mul, norm_mul, he, Complex.norm_real, Real.norm_eq_abs]
  exact
    mul_le_mul
      ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
        (Arithmetic.abs_grahamWeight_le hU hUV h₁ h₂))
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h₁) (neg_le_neg hs))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hl

/-- A cutoff budget depending only on the strip endpoints detects every primitive zero
in the closed rectangle, including real part one. -/
theorem primitive_strip_zero_detect {q U V N : ℕ} [NeZero q] (hq : 1 < q) (hN : 0 < N) (hU : 0 < U)
    (hUV : U ≤ V) {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) {s : ℂ} {σ T : ℝ} (hσ : 0 < σ)
    (hσ' : σ < 1) (hs : σ ≤ s.re) (hs' : s.re ≤ 1) (ht : |s.im| ≤ T) (hz : χ.LFunction s = 0)
    (hb :
      (Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-σ) * (1 + (1 + T) / σ)) *
          ((V : ℝ) ^ (1 - σ) / (1 - σ)) ≤
        1 / 2) :
    let P := ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)
    let M := ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-s)
    Real.log ((V : ℝ) / U) / 2 ≤ ‖P * M - (Arithmetic.grahamWeight U V 1 : ℂ)‖ := by
  intro P M
  have hl :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hU : 0 < (U : ℝ))).2 (Nat.cast_le.mpr hUV))
  have hn : ‖s‖ ≤ 1 + T :=
    (Complex.norm_le_abs_re_add_abs_im s).trans
      (add_le_add (by simpa only [abs_of_pos (hσ.trans_le hs)] using hs') ht)
  have hb' (n : ℕ) (hn' : n < q) : ‖∑ j ∈ Finset.Icc 1 n, χ j‖ ≤ Real.sqrt q * (1 + Real.log q) :=
    (Finset.le_sup' (s := Finset.range q) (fun k ↦ ‖∑ j ∈ Finset.Icc 1 k, χ j‖)
          (Finset.mem_range.mpr hn')).trans
      (primitive_prefix_log_le hq χ hp)
  have hp' := abel_error_of_prefix_bound hq (primitive_ne_principal hq hp) (hσ.trans_le hs) hN hb'
  rw [hz, sub_zero] at hp'
  have hlog := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hq.le)
  have hs₀ := hσ.trans_le hs
  have hp'' : ‖P‖ ≤ Real.sqrt q * (1 + Real.log q) * (N : ℝ) ^ (-σ) * (1 + (1 + T) / σ) :=
    hp'.trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (neg_le_neg hs))
          (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one hlog)))
        (add_le_add le_rfl (div_le_div₀ ((norm_nonneg s).trans hn) hn hσ hs))
        (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hs₀.le))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one hlog))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have he :=
    mul_le_mul hp'' (graham_mollifier_left_edge_le χ hU hUV s hσ.le hσ' hs) (norm_nonneg M)
      ((norm_nonneg P).trans hp'')
  have hc := mul_le_mul_of_nonneg_left hb hl
  have hw : ‖(Arithmetic.grahamWeight U V 1 : ℂ)‖ = Real.log ((V : ℝ) / U) := by
    simp only [Arithmetic.grahamWeight_of_le Nat.zero_lt_one hU hUV,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl]
  have ht := norm_sub_norm_le (Arithmetic.grahamWeight U V 1 : ℂ) (P * M)
  rw [hw, norm_sub_rev] at ht
  change ‖P‖ * ‖M‖ ≤ _ at he
  rw [← norm_mul] at he
  linarith only [ht,
    he.trans
      (by
        convert hc using 1; ring)]

/-- The Abel budget at a positive real length is equivalent to a lower bound on
that length, for every nonnegative error coefficient and positive strip edge. -/
theorem prefix_budget_iff {A x σ : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hs : 0 < σ) :
    A * x ^ (-σ) ≤ 1 / 2 ↔ (2 * A) ^ (1 / σ) ≤ x := by
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hx σ)]
  rw [one_div σ, Real.rpow_inv_le_iff_of_pos (mul_nonneg zero_le_two hA) hx.le hs]
  constructor <;> intro h <;> linarith only [h]

/-- A common integer cutoff detects every primitive zero in the rectangle without
an individual error hypothesis. The cutoff is the rounded-up budget threshold, at least one. -/
theorem primitive_strip_cutoff_detect {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) {s : ℂ} {σ T : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hs : σ ≤ s.re) (hs' : s.re ≤ 1) (ht : |s.im| ≤ T) (hz : χ.LFunction s = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let P := ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)
    let M := ∑ n ∈ Finset.Icc 1 V, (Arithmetic.grahamWeight U V n : ℂ) * χ n * (n : ℂ) ^ (-s)
    Real.log ((V : ℝ) / U) / 2 ≤ ‖P * M - (Arithmetic.grahamWeight U V 1 : ℂ)‖ := by
  intro A N
  have hN : 0 < N := Nat.zero_lt_one.trans_le (le_max_left _ _)
  apply primitive_strip_zero_detect hq hN hU hUV hp hσ hσ' hs hs' ht hz
  have hT := (abs_nonneg _).trans ht
  have hlog := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hq.le)
  have hd := sub_pos.mpr hσ'
  have hA : 0 ≤ A := by
    exact
      mul_nonneg
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one hlog))
          (add_nonneg zero_le_one (div_nonneg (add_nonneg zero_le_one hT) hσ.le)))
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hd.le)
  have hb :=
    (prefix_budget_iff hA (Nat.cast_pos.mpr hN) hσ).2
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  convert hb using 1
  dsimp only [A]
  ring

/-- Subtracting the first Graham weight leaves exactly the mixed convolution over
indices above both the constant term and the initial cancellation interval. -/
theorem centered_eq_mixed_tail {q U V N : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (hN : 0 < N)
    (hU : 0 < U) (hUV : U ≤ V) :
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    (∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)) *
          (∑ n ∈ Finset.Icc 1 V, w n * χ n * (n : ℂ) ^ (-s)) -
        w 1 =
      ∑ n ∈ Finset.Ioc (min N U) (N * V), prefixWeightCoeff w N V n * (χ n * (n : ℂ) ^ (-s)) := by
  intro w
  rw [prefix_mul_weight_eq]
  have h₁ : 1 ∈ Finset.Icc 1 (N * V) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.mul_pos hN (hU.trans_le hUV)⟩
  rw [← Finset.sum_erase_add _ _ h₁]
  simp only [prefixWeightCoeff_eq_divisor_sum w Nat.zero_lt_one hN (hU.trans_le hUV),
    Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, map_one, Complex.one_cpow, mul_one,
    add_sub_cancel_right]
  apply (Finset.sum_subset _ _).symm
  · intro n hn
    obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hn
    have h := (le_min hN hU).trans_lt hl
    exact Finset.mem_erase.mpr ⟨h.ne', Finset.mem_Icc.mpr ⟨h.le, hh⟩⟩
  · intro n hn hd
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hn
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
    have hm := le_of_not_gt (fun h ↦ hd (Finset.mem_Ioc.mpr ⟨h, hh⟩))
    rw [show prefixWeightCoeff w N V n = 0 from
        graham_prefix_coeff_zero (lt_of_le_of_ne hl hne.symm) (hm.trans (min_le_left _ _))
          (hm.trans (min_le_right _ _)) hUV,
      zero_mul]

/-- At each primitive zero in the rectangle, the mixed polynomial on the surviving
support reaches half the first weight at the common explicit cutoff. -/
theorem primitive_mixed_tail_detect {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) {s : ℂ} {σ T : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hs : σ ≤ s.re) (hs' : s.re ≤ 1) (ht : |s.im| ≤ T) (hz : χ.LFunction s = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    Real.log ((V : ℝ) / U) / 2 ≤
      ‖∑ n ∈ Finset.Ioc (min N U) (N * V), prefixWeightCoeff w N V n * (χ n * (n : ℂ) ^ (-s))‖ := by
  intro A N w
  have hN : 0 < N := Nat.zero_lt_one.trans_le (le_max_left _ _)
  rw [← centered_eq_mixed_tail χ s hN hU hUV]
  exact primitive_strip_cutoff_detect hq hU hUV hp hσ hσ' hs hs' ht hz

/-- Each primitive zero is detected by an aligned dyadic block on the common
left edge. Both the truncation length and the number of dyadic scales are explicit. -/
theorem primitive_mixed_block_detect {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U ≤ V)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) {s : ℂ} {σ T : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hs : σ ≤ s.re) (hs' : s.re ≤ 1) (ht : |s.im| ≤ T) (hz : χ.LFunction s = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let k := Nat.clog 2 (N * V + 1)
    ∃ l ≤ k,
      ∃ b : ℕ,
        2 ^ l ∣ b ∧
          b + 2 ^ l ≤ 2 ^ k ∧
          Real.log ((V : ℝ) / U) / 2 ≤
            ((k : ℝ) + 1) *
              ‖∑ n ∈ (Finset.Ico b (b + 2 ^ l)).filter (fun n ↦ min N U < n ∧ n ≤ N * V),
                  prefixWeightCoeff w N V n * (χ n * (n : ℂ) ^ (-(⟨σ, s.im⟩ : ℂ)))‖ := by
  intro A N w k
  obtain ⟨l, hl, b, hb, hend, hm⟩ :=
    dirichlet_tail_dyadic_le (fun n ↦ prefixWeightCoeff w N V n * χ n) (min N U) (N * V) k s hs
      (Nat.le_pow_clog (by decide) _)
  simp only [mul_assoc] at hm
  exact
    ⟨l, hl, b, hb, hend, (primitive_mixed_tail_detect hq hU hUV hp hσ hσ' hs hs' ht hz).trans hm⟩

/-- Splitting the complex power on a positive support gives a hybrid polynomial
for arbitrary complex coefficients on the sampling line. -/
theorem weighted_line_eq_hybrid {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : ℕ → ℂ)
    (σ t : ℝ) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S, w n * (χ n * (n : ℂ) ^ (-(⟨σ, t⟩ : ℂ)))) =
      hybridDirichletPoly S (fun n ↦ (w n * (n : ℂ) ^ (-(σ : ℂ))) * χ n) t := by
  unfold hybridDirichletPoly
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS n hn).ne'
  have he : -(⟨σ, t⟩ : ℂ) = -(σ : ℂ) + (-(t : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
        mul_zero, mul_one, sub_zero, zero_add, add_zero]
  rw [he, Complex.cpow_add _ _ hz, Complex.cpow_def_of_ne_zero hz (-(t : ℂ) * Complex.I), ←
    Complex.natCast_log]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf

/-- Count primitive zeros detected by the mixed polynomial when the sampling window fits the
Jensen disk. The disk condition lets a smaller radius accommodate a wider real strip. -/
theorem primitive_mixed_order_disk_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hpos : 0 < σ)
    (hg : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hhi : σ < 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let k := Nat.clog 2 (N * V + 1)
    let X := N * V
    let a := fun n : ℕ ↦ prefixWeightCoeff w N V n * (n : ℂ) ^ (-(σ : ℂ))
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) *
        (B * (C * ∑ n ∈ Finset.Ioc (min N U) X, ‖a n‖ ^ 2) +
          2 * r ^ 2 *
            (B *
              (C * ∑ n ∈ Finset.Ioc (min N U) X, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  intro A N w k X a B C
  have hp₀ : Z 1 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ primitive_ne_principal hq (hZ 1 ρ hρ).1 rfl
  apply
    fixed_level_dyadic_disk_le hq _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le (min N U))) k T r σ _
      hT hr hg hhi.le (sq_nonneg _) Z hp₀ (fun χ ρ hρ ↦ (hZ χ ρ hρ).2)
  intro χ s hs
  obtain ⟨hχ, hσ, h₁, ht, hz⟩ := hZ χ s hs
  have hL : χ.LFunction s = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s
        (Or.inl (fun he ↦ (hpos.trans_le hσ).ne' (congrArg Complex.re he))),
      hz, zero_div]
  obtain ⟨l, hl, b, ⟨j, rfl⟩, _, hb⟩ :=
    primitive_mixed_block_detect (T := T) hq hU hUV.le hχ hpos hhi hσ h₁ (by linarith only [ht, hr])
      hL
  let D := (Finset.Ioc (min N U) X).filter (fun n ↦ n / 2 ^ l = j)
  rw [dyadic_filter_eq (min N U) X l j,
    weighted_line_eq_hybrid χ (prefixWeightCoeff w N V) σ s.im D
      (fun n hn ↦ (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1)] at hb
  have hL := Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hU)).mpr (Nat.cast_lt.mpr hUV))
  exact ⟨l, hl, j, detected_block_bound (k := k) (half_pos hL) hb⟩

/-- Count primitive zeros with multiplicity by summing the squared mixed coefficients
and their logarithmic derivative weights on the surviving support. -/
theorem primitive_mixed_order_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ < 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let k := Nat.clog 2 (N * V + 1)
    let X := N * V
    let a := fun n : ℕ ↦ prefixWeightCoeff w N V n * (n : ℂ) ^ (-(σ : ℂ))
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    r *
        ((∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) *
          (Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)) ^ 2) ≤
      ((k : ℝ) + 1) *
        (B * (C * ∑ n ∈ Finset.Ioc (min N U) X, ‖a n‖ ^ 2) +
          2 * r ^ 2 *
            (B *
              (C * ∑ n ∈ Finset.Ioc (min N U) X, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2))) := by
  apply
    primitive_mixed_order_disk_le hq hU hUV T r σ hT hr
      ((by norm_num only : (0 : ℝ) < 73 / 125).trans_le hlo) _ hhi Z hZ
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hr.le hr' 2
  linarith only [h₁, h₂]

/-- On positive integer indices at most X, differentiating a hybrid polynomial costs
at most the square of log X in its coefficient energy. -/
theorem mixed_log_energy_le (a : ℕ → ℂ) (L X : ℕ) :
    (∑ n ∈ Finset.Ioc L X, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2) ≤
      Real.log X ^ 2 * ∑ n ∈ Finset.Ioc L X, ‖a n‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  obtain ⟨hnL, hnX⟩ := Finset.mem_Ioc.mp hn
  have hn₀ := (Nat.zero_le L).trans_lt hnL
  have hl := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hn₀)
  simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hl, one_mul, mul_pow]
  exact
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hl (Real.log_le_log (Nat.cast_pos.mpr hn₀) (Nat.cast_le.mpr hnX)) 2)
      (sq_nonneg _)

/-- Count primitive zeros using a sampling window contained in the Jensen disk.
The real-part lower bound is used in the Dirichlet polynomial estimates. -/
theorem primitive_mixed_count_disk_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hσ : 0 < σ)
    (hg : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hhi : σ < 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let k := Nat.clog 2 (N * V + 1)
    let X := N * V
    let a := fun n : ℕ ↦ prefixWeightCoeff w N V n * (n : ℂ) ^ (-(σ : ℂ))
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let E := ∑ n ∈ Finset.Ioc (min N U) X, ‖a n‖ ^ 2
    let D := Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      (((k : ℝ) + 1) * B * C * (1 + 2 * r ^ 2 * Real.log X ^ 2) * E) / (r * D ^ 2) := by
  intro A N w k X a B C E D
  have hL := Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hU)).mpr (Nat.cast_lt.mpr hUV))
  have hD : 0 < D := by
    dsimp only [D]; exact div_pos (div_pos hL zero_lt_two) (Nat.cast_add_one_pos k)
  have hB : 0 ≤ B := by
    apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
    linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]
  have hC : 0 ≤ C := by
    dsimp only [C]; exact fixed_sieve_nonneg q X (zero_le_one.trans hT)
  apply (le_div_iff₀ (mul_pos hr (sq_pos_of_pos hD))).2
  rw [mul_left_comm]
  apply (primitive_mixed_order_disk_le hq hU hUV T r σ hT hr hσ hg hhi Z hZ).trans
  have hd := mixed_log_energy_le a (min N U) X
  apply
    le_trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC) hB)
            (mul_nonneg zero_le_two (sq_nonneg _))))
        ((Nat.cast_add_one_pos k).le))
  change ((k : ℝ) + 1) * (B * (C * E) + 2 * r ^ 2 * (B * (C * (Real.log X ^ 2 * E)))) ≤ _
  exact le_of_eq (by ring)

/-- The multiplicity count for the primitive mixed detector is bounded by one
coefficient energy, with the logarithmic derivative cost and sampling threshold explicit. -/
theorem primitive_mixed_count_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ < 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let k := Nat.clog 2 (N * V + 1)
    let X := N * V
    let a := fun n : ℕ ↦ prefixWeightCoeff w N V n * (n : ℂ) ^ (-(σ : ℂ))
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let E := ∑ n ∈ Finset.Ioc (min N U) X, ‖a n‖ ^ 2
    let D := Real.log ((V : ℝ) / U) / 2 / ((k : ℝ) + 1)
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      (((k : ℝ) + 1) * B * C * (1 + 2 * r ^ 2 * Real.log X ^ 2) * E) / (r * D ^ 2) := by
  apply primitive_mixed_count_disk_le hq hU hUV T r σ hT hr (by linarith only [hlo]) _ hhi Z hZ
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hr.le hr' 2
  linarith only [h₁, h₂]

/-- The squared mixed coefficients have linear prefix growth uniformly in the
unweighted prefix length, by injecting each factor pair into its weighted divisor. -/
theorem mixed_coeff_prefix_le {U V : ℕ} (hU : 0 < U) (hUV : U ≤ V) (N X : ℕ) :
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let L := Real.log ((V : ℝ) / U)
    (∑ n ∈ Finset.Ioc 0 X, ‖prefixWeightCoeff w N V n‖ ^ 2) ≤
      (L ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3) * X := by
  intro w L
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hU)).2 (Nat.cast_le.mpr hUV))
  let F (n : ℕ) := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 V)).filter (fun p ↦ p.1 * p.2 = n)
  let D (n : ℕ) := (Finset.Icc 1 V).filter (fun d ↦ d ∣ n)
  have hcard (n : ℕ) : (F n).card ≤ (D n).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
      exact
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm).2, ⟨p.1, he.symm.trans (Nat.mul_comm ..)⟩⟩
    · intro p hp b hb he
      obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hp
      apply Prod.ext _ he
      apply Nat.eq_of_mul_eq_mul_right (Finset.mem_Icc.mp (Finset.mem_product.mp hm).2).1
      exact hh.trans (he ▸ (Finset.mem_filter.mp hb).2.symm)
  have hc (n : ℕ) : ‖prefixWeightCoeff w N V n‖ ≤ (D n).card * L := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard n)) hL)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hd := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    exact (Complex.norm_real _).le.trans (Arithmetic.abs_grahamWeight_le hU hUV hd.1 hd.2)
  apply
    le_trans
      (Finset.sum_le_sum
        (fun n (_ : n ∈ Finset.Ioc 0 X) ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hc n) 2).trans_eq (by rw [mul_pow, mul_comm])))
  rw [← Finset.mul_sum]
  exact
    (mul_le_mul_of_nonneg_left (Arithmetic.short_divisor_count_square_le X V)
          (sq_nonneg L)).trans_eq
      (by ring)

/-- Partial summation of a linear coefficient bound gives a power-saving tail above U. -/
private theorem complex_energy_of_prefix (c : ℕ → ℂ) {U X : ℕ} (hU : 0 < U) (hUX : U ≤ X)
    {σ A B : ℝ} (hs : 1 / 2 < σ) (ha : 0 ≤ A)
    (hF : ∀ n : ℕ, (∑ j ∈ Finset.Ioc 0 n, ‖c j‖ ^ 2) ≤ A * n + B) :
    (∑ n ∈ Finset.Ioc U X, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) ≤
      (A * U + B) * (U : ℝ) ^ (-2 * σ) + A * ((U : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  let f (n : ℕ) := ‖c n‖ ^ 2
  let w (n : ℕ) := (n : ℝ) ^ (-2 * σ)
  have hu := Nat.cast_pos (α := ℝ).mpr hU
  have hex : -2 * σ < -1 := by linarith only [hs]
  have hpow {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : y ^ (-2 * σ) ≤ x ^ (-2 * σ) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith only [hex])
  have hsum :=
    weighted_tail_of_prefix f w U A B
      (fun n hn ↦ hpow (hu.trans_le (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr (Nat.le_succ n)))
      (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun n ↦ sq_nonneg _) hF X hUX
  have he (n : ℕ) (hn : n ∈ Finset.Ioc U X) : ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 = f n * w n := by
    have hn₀ := Nat.cast_pos (α := ℝ).mpr (hU.trans (Finset.mem_Ioc.mp hn).1)
    rw [norm_mul, mul_pow]
    have hnorm := Complex.norm_cpow_eq_rpow_re_of_pos hn₀ (-(σ : ℂ))
    simp only [Complex.ofReal_natCast, Complex.neg_re, Complex.ofReal_re] at hnorm
    rw [hnorm, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    simp only [f, w, Nat.cast_ofNat, neg_mul, mul_comm σ]
  rw [Finset.sum_congr rfl he]
  apply hsum.trans
  apply add_le_add_right (mul_le_mul_of_nonneg_left _ ha)
  have hm : AntitoneOn (fun x : ℝ ↦ x ^ (-2 * σ)) (Set.Icc (U : ℝ) X) := fun _ hx _ _ hxy ↦
    hpow (hu.trans_le hx.1) hxy
  have hi :=
    hm.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt hex hu)
      (fun x hx ↦ Real.rpow_nonneg (hu.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt hex hu, show -2 * σ + 1 = 1 - 2 * σ by ring,
    show 1 - 2 * σ = -(2 * σ - 1) by ring, neg_div_neg_eq] at hi
  simpa only [Finset.sum_Ico_add' (fun n ↦ w n), Finset.Ico_add_one_add_one_eq_Ioc, w,
    neg_sub] using hi

/-- Evaluate the Graham coefficient energy on a tail starting at any
positive cutoff. This keeps the lower endpoint of an individual block
instead of replacing it by the first possible detector index. -/
theorem mixed_coeff_local_tail_le {U V N L X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hL : 0 < L)
    (hLX : L ≤ X) {σ : ℝ} (hσ : 1 / 2 < σ) :
    let w := fun n ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    (∑ n ∈ Finset.Ioc L X, ‖prefixWeightCoeff w N V n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) ≤
      (A * L) * (L : ℝ) ^ (-2 * σ) + A * ((L : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  intro w A
  have ha : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (fixed_harmonic_nonneg V) _)
  simpa only [add_zero] using
    complex_energy_of_prefix (prefixWeightCoeff w N V) hL hLX hσ ha (B := 0)
      (fun n ↦ (mixed_coeff_prefix_le hU hUV N n).trans_eq (add_zero _).symm)

/-- Above the cancellation interval the mixed coefficient energy is bounded explicitly
by harmonic sums and powers of its lower endpoint for real parts greater than one half. -/
theorem mixed_coeff_tail_le {U V N X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hN : 0 < N) (hX : min N U ≤ X)
    {σ : ℝ} (hs : 1 / 2 < σ) :
    let w := fun n : ℕ ↦ (Arithmetic.grahamWeight U V n : ℂ)
    let A := Real.log ((V : ℝ) / U) ^ 2 * (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ^ 3
    let L := min N U
    (∑ n ∈ Finset.Ioc L X, ‖prefixWeightCoeff w N V n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) ≤
      (A * L) * (L : ℝ) ^ (-2 * σ) + A * ((L : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  exact mixed_coeff_local_tail_le hU hUV (lt_min hN hU) hX hs

/-- Count primitive zeros using a sampling window contained in the Jensen disk.
The real-part lower bound is used in the Dirichlet polynomial estimates. -/
theorem primitive_mixed_explicit_disk_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U)
    (hUV : U < V) (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hσ : 1 / 2 < σ)
    (hg : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hhi : σ < 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let k := Nat.clog 2 (N * V + 1)
    let X := N * V
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let L := (min N U : ℕ)
    let H := ∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      4 * ((k : ℝ) + 1) ^ 3 * B * C * (1 + 2 * r ^ 2 * Real.log X ^ 2) * H ^ 3 *
          ((L : ℝ) ^ (1 - 2 * σ) * (1 + 1 / (2 * σ - 1))) /
        r := by
  intro A N k X B C L H
  let W := Real.log ((V : ℝ) / U)
  have hw : 0 < W := Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hU)).mpr (Nat.cast_lt.mpr hUV))
  have hk : 0 < (k : ℝ) + 1 := Nat.cast_add_one_pos k
  have hN : 0 < N := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hLX : L ≤ X := (min_le_left N U).trans (Nat.le_mul_of_pos_right N (hU.trans hUV))
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (lt_min hN hU)
  have hs : 1 / 2 < σ := by linarith only [hσ]
  have hB : 0 ≤ B := by
    apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
    linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]
  have hC : 0 ≤ C := by
    dsimp only [C]; exact fixed_sieve_nonneg q X (zero_le_one.trans hT)
  have he := mixed_coeff_tail_le hU hUV.le hN hLX hs
  have hp : 0 < σ := by linarith only [hσ]
  apply (primitive_mixed_count_disk_le hq hU hUV T r σ hT hr hp hg hhi Z hZ).trans
  apply
    le_trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he
          (mul_nonneg (mul_nonneg (mul_nonneg hk.le hB) hC)
            (add_nonneg zero_le_one
              (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)))))
        (mul_nonneg hr.le (sq_nonneg _)))
  change
    ((k : ℝ) + 1) * B * C * (1 + 2 * r ^ 2 * Real.log X ^ 2) *
          ((W ^ 2 * H ^ 3 * L) * (L : ℝ) ^ (-2 * σ) +
            W ^ 2 * H ^ 3 * ((L : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))) /
        (r * (W / 2 / (k + 1)) ^ 2) ≤
      _
  have hex : (L : ℝ) ^ (1 - 2 * σ) = L * (L : ℝ) ^ (-2 * σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hl, Real.rpow_one, neg_mul]
  rw [hex]
  apply le_of_eq
  rw [mul_comm r, ← div_div, div_div _ 2, div_pow, div_div_eq_mul_div]
  congr 1
  apply (div_eq_iff (pow_ne_zero 2 hw.ne')).mpr
  ring

/-- An explicit multiplicity bound for primitive zeros in the strip. The squared
logarithmic width cancels between the mixed coefficient energy and the detection threshold. -/
theorem primitive_mixed_explicit_le {q U V : ℕ} [NeZero q] (hq : 1 < q) (hU : 0 < U) (hUV : U < V)
    (T r σ : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ < 1)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let k := Nat.clog 2 (N * V + 1)
    let X := N * V
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let L := (min N U : ℕ)
    let H := ∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      4 * ((k : ℝ) + 1) ^ 3 * B * C * (1 + 2 * r ^ 2 * Real.log X ^ 2) * H ^ 3 *
          ((L : ℝ) ^ (1 - 2 * σ) * (1 + 1 / (2 * σ - 1))) /
        r := by
  apply primitive_mixed_explicit_disk_le hq hU hUV T r σ hT hr (by linarith only [hlo]) _ hhi Z hZ
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hr.le hr' 2
  linarith only [h₁, h₂]

/-- Balancing the two lengths in the power part of the primitive mixed detector
gives total length q and an explicit exponent after the energy saving. The factor F
accounts for positive multiplicative losses in the cutoff before taking its power. -/
theorem mixed_balanced_length {q F σ : ℝ} (hq : 0 < q) (hF : 0 < F) (hs : 0 < σ) :
    let V := q ^ (σ - 1 / 2)
    let N := (F * Real.sqrt q * V ^ (1 - σ)) ^ (1 / σ)
    N * V = F ^ (1 / σ) * q ∧
      N * V * V ^ (1 - 2 * σ) = F ^ (1 / σ) * q ^ (1 - 2 * (σ - 1 / 2) ^ 2) := by
  intro V N
  have hlen : N * V = F ^ (1 / σ) * q := by
    dsimp only [N, V]
    rw [Real.mul_rpow (mul_nonneg hF.le (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (Real.rpow_nonneg hq.le _) _),
      Real.mul_rpow hF.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, ←
      Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 1
    apply Eq.trans _ (Real.rpow_one q)
    congr 1
    apply mul_right_cancel₀ hs.ne'
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hs.ne']
    ring
  refine ⟨hlen, ?_⟩
  rw [hlen, mul_assoc]
  congr 1
  dsimp only [V]
  rw [← Real.rpow_mul hq.le, mul_comm q, ← Real.rpow_add_one hq.ne']
  congr 1
  ring

/-- On the initial substrip through 0.59 the balanced exponent leaves a uniform
margin of 0.00061 below the target power, available for logarithmic factors. -/
theorem mixed_initial_exponent_gap {σ : ℝ} (hhi : σ ≤ 59 / 100) :
    1 - 2 * (σ - 1 / 2) ^ 2 + 61 / 100000 ≤ 2401 / 1000 * (1 - σ) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ 2401 / 1000 - 2 * (σ + 59 / 100 - 1) by linarith only [hhi])]

/-- The positive exponent margin absorbs any fixed real power of log q throughout
the initial substrip, with a common threshold for all real parts in that substrip. -/
theorem mixed_initial_log_absorption (b : ℝ) :
    ∀ᶠ q : ℝ in Filter.atTop,
      ∀ σ : ℝ,
        σ ≤ 59 / 100 →
          Real.log q ^ b * q ^ (1 - 2 * (σ - 1 / 2) ^ 2) ≤ q ^ (2401 / 1000 * (1 - σ)) := by
  have h := (isLittleO_log_rpow_rpow_atTop b (by norm_num only : (0 : ℝ) < 61 / 100000))
  filter_upwards [h.bound zero_lt_one, Filter.eventually_ge_atTop (1 : ℝ)] with q hq hq₁
  intro σ hh
  have hp := zero_lt_one.trans_le hq₁
  have hb : Real.log q ^ b ≤ q ^ (61 / 100000 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hq₁) _),
      abs_of_nonneg (Real.rpow_nonneg hp.le _), one_mul] using hq
  apply (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)).trans
  rw [← Real.rpow_add hp, add_comm]
  exact Real.rpow_le_rpow_of_exponent_le hq₁ (mixed_initial_exponent_gap hh)

/-- Rounding the balanced outer length down and the Abel cutoff up costs at most
a factor two in total length. The preceding integer retains half the real outer length
as the lower endpoint of the surviving coefficient support. -/
theorem mixed_rounded_lengths {q F σ : ℝ} (hq : 1 ≤ q) (hF : 1 ≤ F) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hy : 4 ≤ q ^ (σ - 1 / 2)) :
    let y := q ^ (σ - 1 / 2)
    let V := ⌊y⌋₊
    let U := V - 1
    let n := (F * Real.sqrt q * (V : ℝ) ^ (1 - σ)) ^ (1 / σ)
    let N := max 1 ⌈n⌉₊
    0 < U ∧ U < V ∧ y / 2 ≤ ((min N U : ℕ) : ℝ) ∧ ((N * V : ℕ) : ℝ) ≤ 2 * F ^ (1 / σ) * q := by
  intro y V U n N
  have hq₀ := zero_lt_one.trans_le hq
  have hF₀ := zero_lt_one.trans_le hF
  have hy₀ : 0 ≤ y := Real.rpow_nonneg hq₀.le _
  have hf := mul_nonneg hF₀.le (Real.sqrt_nonneg q)
  have hv : 4 ≤ V := (Nat.le_floor_iff hy₀).2 (by exact_mod_cast hy)
  have hV : (1 : ℝ) ≤ V := Nat.one_le_cast.mpr (le_trans (by decide : 1 ≤ 4) hv)
  have hbase : Real.sqrt q ≤ F * Real.sqrt q * (V : ℝ) ^ (1 - σ) :=
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) hF).trans
      (le_mul_of_one_le_right (hf) (Real.one_le_rpow hV (sub_nonneg.mpr hs')))
  have hsq : 1 ≤ Real.sqrt q := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  have hbn : F * Real.sqrt q * (V : ℝ) ^ (1 - σ) ≤ n := by
    apply le_trans (Real.rpow_one _).symm.le
    apply Real.rpow_le_rpow_of_exponent_le (hsq.trans hbase)
    exact (le_div_iff₀ hs).2 (by linarith only [hs'])
  have hvs : (V : ℝ) ≤ y := Nat.floor_le (hy₀)
  have hys : y ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hs'])
  have hn : n ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hvn : V ≤ N := by exact_mod_cast hvs.trans (hys.trans (hbase.trans (hbn.trans hn)))
  have hu : U < V := Nat.sub_lt (by linarith only [hv]) Nat.zero_lt_one
  refine ⟨Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 4) hv), hu, ?_, ?_⟩
  · rw [min_eq_right (hu.le.trans hvn)]
    change y / 2 ≤ ((V - 1 : ℕ) : ℝ)
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 4) hv), Nat.cast_one]
    have hh : y < (V : ℝ) + 1 := Nat.lt_floor_add_one y
    linarith only [hh, hy]
  · have hn₁ := hsq.trans (hbase.trans hbn)
    have hceil : 1 ≤ ⌈n⌉₊ := Nat.one_le_cast (α := ℝ) |>.mp (hn₁.trans (Nat.le_ceil n))
    have hN : (N : ℝ) ≤ 2 * n := by
      change ((max 1 ⌈n⌉₊ : ℕ) : ℝ) ≤ _
      rw [max_eq_right hceil]
      linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hn₁), hn₁]
    have hn' : n ≤ (F * Real.sqrt q * y ^ (1 - σ)) ^ (1 / σ) := by
      apply
        Real.rpow_le_rpow (mul_nonneg hf (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _
          (div_nonneg zero_le_one hs.le)
      exact
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hvs (sub_nonneg.mpr hs'))
          (hf)
    rw [Nat.cast_mul]
    apply
      (mul_le_mul (hN.trans (mul_le_mul_of_nonneg_left hn' (by norm_num only))) hvs
          (Nat.cast_nonneg _)
          (mul_nonneg zero_le_two
            (Real.rpow_nonneg (mul_nonneg hf (Real.rpow_nonneg hy₀ _)) _))).trans_eq
    rw [mul_assoc, (mixed_balanced_length hq₀ hF₀ hs).1, mul_assoc]

/-- The hybrid length factor is a sum of two nonnegative multiples
when both the power term and the height are nonnegative. This permits
enlarging the modulus and the sampling bound separately. -/
private theorem mixed_length_nonneg {x T : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) : 0 ≤ 12 * x + 12 * T := by
  exact add_nonneg (mul_nonneg (by norm_num only) hx) (mul_nonneg (by norm_num only) hT)

/-- With the actual height-dependent Abel cutoff, the hybrid length factor times
the surviving tail power has the balanced exponent, up to explicit height and log factors. -/
theorem mixed_rounded_hybrid_power {q T σ : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (hs : 1 / 2 ≤ σ)
    (hs' : σ < 1) (hy : 4 ≤ q ^ (σ - 1 / 2)) :
    let y := q ^ (σ - 1 / 2)
    let V := ⌊y⌋₊
    let U := V - 1
    let F := 2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    (6 * ((N * V : ℕ) : ℝ) + 4 * (2 + q) * T) * ((min N U : ℕ) : ℝ) ^ (1 - 2 * σ) ≤
      (12 * F ^ (1 / σ) + 12 * T) * 2 ^ (2 * σ - 1) * q ^ (1 - 2 * (σ - 1 / 2) ^ 2) := by
  intro y V U F A N
  have hs₀ : 0 < σ := by linarith only [hs]
  have hd := sub_pos.mpr hs'
  have hl := Real.log_nonneg hq
  have hh : 1 ≤ 1 + (1 + T) / σ := by
    linarith only [div_nonneg (show 0 ≤ 1 + T by linarith only [hT]) hs₀.le]
  have hf : 1 ≤ F :=
    (le_div_iff₀ hd).2 (by nlinarith only [hs, hl, hh, mul_nonneg hl (sub_nonneg.mpr hh)])
  have he : 2 * A = F * Real.sqrt q * (V : ℝ) ^ (1 - σ) := by
    dsimp only [A, F]; ring
  have h := mixed_rounded_lengths hq hf hs₀ hs'.le hy
  dsimp only at h
  rw [← he] at h
  change 0 < U ∧ U < V ∧ y / 2 ≤ ((min N U : ℕ) : ℝ) ∧ ((N * V : ℕ) : ℝ) ≤ 2 * F ^ (1 / σ) * q at h
  have hc : 6 * ((N * V : ℕ) : ℝ) + 4 * (2 + q) * T ≤ (12 * F ^ (1 / σ) + 12 * T) * q := by
    nlinarith only [h.2.2.2, mul_nonneg (sub_nonneg.mpr hq) (zero_le_one.trans hT)]
  have hp :=
    Real.rpow_le_rpow_of_nonpos
      (show 0 < y / 2 by
        exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hq) _) zero_lt_two)
      h.2.2.1 (show 1 - 2 * σ ≤ 0 by linarith only [hs])
  apply
    (mul_le_mul hc hp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg
          (mixed_length_nonneg (Real.rpow_nonneg (zero_le_one.trans hf) _) (zero_le_one.trans hT))
          (zero_le_one.trans hq))).trans_eq
  rw [Real.div_rpow
      (by
        dsimp only [y]; exact Real.rpow_nonneg (zero_le_one.trans hq) _)
      (by norm_num only : (0 : ℝ) ≤ 2)]
  rw [div_eq_mul_inv (y ^ (1 - 2 * σ)), ← Real.rpow_neg (by norm_num only : (0 : ℝ) ≤ 2), neg_sub]
  dsimp only [y]
  rw [← Real.rpow_mul (zero_le_one.trans hq)]
  have e : 1 - 2 * (σ - 1 / 2) ^ 2 = (σ - 1 / 2) * (1 - 2 * σ) + 1 := by ring
  rw [e, Real.rpow_add_one (zero_lt_one.trans_le hq).ne']
  ring

/-- The logarithmic weight in the sampling bound is at least zero for
all real radii and logarithms, since both variables occur squared. -/
private theorem mixed_log_weight_nonneg (r x : ℝ) : 0 ≤ 1 + 2 * r ^ 2 * x ^ 2 := by
  exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))

/-- The product of the row count, local weight and logarithmic factors is
nonnegative when the row and harmonic majorants, local weight and tail bound
are nonnegative. The final division preserves the sign for nonnegative radius. -/
private theorem mixed_sampling_nonneg {k B H b r : ℝ} (hk : 0 ≤ k) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ 32 * Real.pi * k ^ 3 * B * (1 + 2 * r ^ 2 * x ^ 2) * H ^ 3 * b / r := by
  have h : 0 ≤ 32 * Real.pi * k ^ 3 * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) (pow_nonneg hk 3)) hB
  exact
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg h (mixed_log_weight_nonneg r x)) (pow_nonneg hH 3)) hb) hr

/-- Count primitive zeros using a sampling window contained in the Jensen disk.
The real-part lower bound is used in the Dirichlet polynomial estimates. -/
theorem primitive_balanced_count_disk_le {q : ℕ} [NeZero q] (hq : 1 < q) (T r σ : ℝ) (hT : 1 ≤ T)
    (hr : 0 < r) (hσ : 1 / 2 < σ) (hg : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hhi : σ < 1)
    (hy : 4 ≤ (q : ℝ) ^ (σ - 1 / 2)) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let V := ⌊(q : ℝ) ^ (σ - 1 / 2)⌋₊
    let F := 2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let X := N * V
    let k := Nat.clog 2 (X + 1)
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let H := ∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)
    let K :=
      32 * Real.pi * ((k : ℝ) + 1) ^ 3 * B * (1 + 2 * r ^ 2 * Real.log X ^ 2) * H ^ 3 *
          (1 + 1 / (2 * σ - 1)) /
        r
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      K *
        ((12 * F ^ (1 / σ) + 12 * T) * 2 ^ (2 * σ - 1) * (q : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  intro V F A N X k B H K
  have hv : 4 ≤ V :=
    (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).2 (by exact_mod_cast hy)
  have hU : 0 < V - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 4) hv)
  have huv : V - 1 < V := Nat.sub_lt (by linarith only [hv]) Nat.zero_lt_one
  have hB : 0 ≤ B := by
    apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
    linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]
  have hs : 0 < 2 * σ - 1 := by linarith only [hσ]
  have hK : 0 ≤ K := by
    exact
      mixed_sampling_nonneg (Nat.cast_add_one_pos k).le hB (fixed_harmonic_nonneg V)
        (add_nonneg zero_le_one (div_nonneg zero_le_one hs.le)) hr.le _
  apply (primitive_mixed_explicit_disk_le hq hU huv T r σ hT hr hσ hg hhi Z hZ).trans
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left
        (mixed_rounded_hybrid_power (Nat.one_le_cast.mpr hq.le) hT (by linarith only [hσ]) hhi hy)
        hK)
  change
    4 * ((k : ℝ) + 1) ^ 3 * B * (8 * Real.pi * (6 * X + 4 * (2 + q) * T)) *
          (1 + 2 * r ^ 2 * Real.log X ^ 2) *
          H ^ 3 *
          (((min N (V - 1) : ℕ) : ℝ) ^ (1 - 2 * σ) * (1 + 1 / (2 * σ - 1))) /
        r ≤
      _
  dsimp only [K]
  change _ ≤ _ * ((6 * (X : ℝ) + 4 * (2 + q) * T) * ((min N (V - 1) : ℕ) : ℝ) ^ (1 - 2 * σ))
  exact le_of_eq (by ring)

/-- For balanced integer cutoffs the full primitive zero count separates into an
explicit sampling factor and the balanced power of the modulus. -/
theorem primitive_balanced_count_le {q : ℕ} [NeZero q] (hq : 1 < q) (T r σ : ℝ) (hT : 1 ≤ T)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ < 1)
    (hy : 4 ≤ (q : ℝ) ^ (σ - 1 / 2)) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let V := ⌊(q : ℝ) ^ (σ - 1 / 2)⌋₊
    let F := 2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    let X := N * V
    let k := Nat.clog 2 (X + 1)
    let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let H := ∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)
    let K :=
      32 * Real.pi * ((k : ℝ) + 1) ^ 3 * B * (1 + 2 * r ^ 2 * Real.log X ^ 2) * H ^ 3 *
          (1 + 1 / (2 * σ - 1)) /
        r
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      K *
        ((12 * F ^ (1 / σ) + 12 * T) * 2 ^ (2 * σ - 1) * (q : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  apply primitive_balanced_count_disk_le hq T r σ hT hr (by linarith only [hlo]) _ hhi hy Z hZ
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hr.le hr' 2
  linarith only [h₁, h₂]

/-- The multiplier is nonnegative inside the open strip for nonnegative
height and modulus logarithm. Both strip denominators are positive, so
its real power can be compared with the initial and narrow bounds. -/
private theorem mixed_factor_nonneg {x T σ : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hs : 0 < σ)
    (hd : 0 < 1 - σ) : 0 ≤ 2 * (1 + x) * (1 + (1 + T) / σ) / (1 - σ) := by
  exact
    div_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one hx))
        (add_nonneg zero_le_one (div_nonneg (add_nonneg zero_le_one hT) hs.le)))
      hd.le

/-- On the initial substrip the powered Abel cutoff multiplier costs at most
a quadratic polynomial in height times the squared logarithmic modulus factor. -/
private theorem mixed_multiplier_to_three_quarters {q T σ : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T)
    (hs : 1 / 2 ≤ σ) (hh : σ ≤ 3 / 4) :
    let F := 2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)
    F ^ (1 / σ) ≤ (30 * T * (1 + Real.log q)) ^ 2 := by
  intro F
  have hl := Real.log_nonneg hq
  have hs₀ : 0 < σ := by linarith only [hs]
  have hd : 0 < 1 - σ := by linarith only [hh]
  have ht : 0 ≤ T := zero_le_one.trans hT
  have hp : (3 / 16 : ℝ) ≤ σ * (1 - σ) := by
    have h₁ : 0 ≤ σ - 1 / 4 := by linarith only [hs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) h₁]
  have hnum : 1 + (1 + T) / σ = (σ + (1 + T)) / σ := by rw [add_div σ (1 + T) σ, div_self hs₀.ne']
  have hb : (1 + (1 + T) / σ) / (1 - σ) ≤ 15 * T := by
    rw [hnum, div_div]
    apply (div_le_iff₀ (mul_pos hs₀ hd)).mpr
    nlinarith only [hh, hT, mul_nonneg ht (sub_nonneg.mpr hp)]
  have hF : F ≤ 30 * T * (1 + Real.log q) := by
    apply
      le_trans _
        ((mul_le_mul_of_nonneg_left hb
              (mul_nonneg zero_le_two (add_nonneg zero_le_one hl))).trans_eq
          (by ring))
    exact
      le_of_eq
        (by
          dsimp only [F]; ring)
  have hbase : 1 ≤ 30 * T * (1 + Real.log q) := by nlinarith only [hT, hl, mul_nonneg ht hl]
  apply
    (Real.rpow_le_rpow
        (by
          dsimp only [F]; exact mixed_factor_nonneg hl ht hs₀ hd)
        hF (div_nonneg zero_le_one hs₀.le)).trans
  rw [← Real.rpow_natCast _ 2]
  apply Real.rpow_le_rpow_of_exponent_le hbase
  exact
    (div_le_iff₀ hs₀).2
      (by
        push_cast; linarith only [hs])

/-- The quadratic length allowance remains valid up to 19/20. Above 3/4 the
larger unpowered factor is compensated by the exponent at most 4/3. -/
theorem mixed_initial_multiplier_le {q T σ : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (hs : 1 / 2 ≤ σ)
    (hh : σ ≤ 19 / 20) :
    let F := 2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)
    F ^ (1 / σ) ≤ (30 * T * (1 + Real.log q)) ^ 2 := by
  by_cases h : σ ≤ 3 / 4
  · exact mixed_multiplier_to_three_quarters hq hT hs h
  intro F
  let S := T * (1 + Real.log q)
  have hlog := Real.log_nonneg hq
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hT (by linarith only [hlog])
  have hS₀ := zero_le_one.trans hS
  have hσ : 0 < σ := by linarith only [hs]
  have hd : 0 < 1 - σ := by linarith only [hh]
  have hT₀ := zero_le_one.trans hT
  have hdiv : (1 + T) / σ ≤ 4 / 3 * (1 + T) := by
    apply (div_le_iff₀ hσ).mpr
    have h₁ : 0 ≤ 1 + T := by linarith only [hT₀]
    nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr (le_of_not_ge h))]
  have hb : (1 + (1 + T) / σ) / (1 - σ) ≤ 75 * T := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hdiv, hT, mul_nonneg hT₀ (sub_nonneg.mpr hh)]
  have hF : F ≤ 150 * S :=
    (show F = (2 * (1 + Real.log q)) * ((1 + (1 + T) / σ) / (1 - σ)) by
          dsimp only [F]; ring).le.trans
      ((mul_le_mul_of_nonneg_left hb
            (mul_nonneg zero_le_two (add_nonneg zero_le_one hlog))).trans_eq
        (by
          dsimp only [S]; ring))
  have hcap : (150 * S) ^ (4 / 3 : ℝ) ≤ (30 * S) ^ 2 := by
    have h₀ : 0 ≤ 150 * S := mul_nonneg (by norm_num only) hS₀
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg h₀ _) (sq_nonneg _) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast h₀,
      show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num only, Real.rpow_natCast, ←
      pow_mul]
    calc
      (150 * S) ^ 4 ≤ 30 ^ 6 * S ^ 4 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num only) (pow_nonneg hS₀ _)
      _ ≤ (30 * S) ^ 6 := by
        rw [mul_pow (30 : ℝ) S 6]
        exact
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (by decide : 4 ≤ 6))
            (by norm_num only : (0 : ℝ) ≤ 30 ^ 6)
  have hbase : 1 ≤ 150 * S := by linarith only [hS]
  have hpower : 1 / σ ≤ (4 / 3 : ℝ) := (div_le_iff₀ hσ).mpr (by linarith only [h])
  have hF₀ : 0 ≤ F := by
    dsimp only [F]; exact mixed_factor_nonneg hlog hT₀ hσ hd
  calc
    _ ≤ (150 * S) ^ (1 / σ) := Real.rpow_le_rpow hF₀ hF (div_nonneg zero_le_one hσ.le)
    _ ≤ (150 * S) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hpower
    _ ≤ (30 * S) ^ 2 := hcap
    _ = _ := by
      dsimp only [S]; ring

/-- The local zero-count factor at height T has logarithmic growth in q times T. -/
theorem mixed_local_count_factor_le {q T : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) :
    Real.log (2 * max 1 (2 * q * (2 + T + 3 / 2))) / Real.log (30 / 29) ≤
      Real.log (18 * q * T) / Real.log (30 / 29) := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num only))
  apply Real.log_le_log (mul_pos zero_lt_two (zero_lt_one.trans_le (le_max_left _ _)))
  rw [mul_max_of_nonneg _ _ (by norm_num only : (0 : ℝ) ≤ 2)]
  apply max_le
  · nlinarith only [hq, hT, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hT)]
  · nlinarith only [mul_nonneg (zero_le_one.trans hq) (sub_nonneg.mpr hT)]

/-- The actual rounded polynomial length on the initial substrip is uniformly bounded
by the modulus times a quadratic height and logarithm factor. -/
private theorem mixed_length_of_multiplier {q T σ : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (hs : 1 / 2 ≤ σ)
    (hh : σ < 1) (hy : 4 ≤ q ^ (σ - 1 / 2)) {G : ℝ}
    (hG : (2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)) ^ (1 / σ) ≤ G) :
    let y := q ^ (σ - 1 / 2)
    let V := ⌊y⌋₊
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    ((N * V : ℕ) : ℝ) ≤ 2 * G * q := by
  intro y V A N
  let F := 2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)
  have hs₀ : 0 < σ := by linarith only [hs]
  have hd := sub_pos.mpr hh
  have hl := Real.log_nonneg hq
  have hfrac : 1 ≤ 1 + (1 + T) / σ := by
    linarith only [div_nonneg (show 0 ≤ 1 + T by linarith only [hT]) hs₀.le]
  have hf : 1 ≤ F :=
    (le_div_iff₀ hd).2 (by nlinarith only [hs, hl, hfrac, mul_nonneg hl (sub_nonneg.mpr hfrac)])
  have he : 2 * A = F * Real.sqrt q * (V : ℝ) ^ (1 - σ) := by
    dsimp only [A, F]; ring
  have h := mixed_rounded_lengths hq hf hs₀ hh.le hy
  dsimp only at h
  rw [← he] at h
  change
    0 < V - 1 ∧
      V - 1 < V ∧ y / 2 ≤ ((min N (V - 1) : ℕ) : ℝ) ∧ ((N * V : ℕ) : ℝ) ≤ 2 * F ^ (1 / σ) * q at h
  exact
    h.2.2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num only))
        (zero_le_one.trans hq))

/-- The quadratic multiplier bound also bounds the rounded polynomial length. -/
theorem mixed_initial_length_le {q T σ : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (hs : 1 / 2 ≤ σ)
    (hh : σ ≤ 19 / 20) (hy : 4 ≤ q ^ (σ - 1 / 2)) :
    let y := q ^ (σ - 1 / 2)
    let V := ⌊y⌋₊
    let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
    let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
    ((N * V : ℕ) : ℝ) ≤ 2 * (30 * T * (1 + Real.log q)) ^ 2 * q :=
  mixed_length_of_multiplier hq hT hs (by linarith only [hh]) hy
    (mixed_initial_multiplier_le hq hT hs hh)

/-- An upper bound on the real polynomial length simultaneously bounds the number
of dyadic scales and the logarithms in the differentiated detector. -/
theorem mixed_sampling_logs_le {X V : ℕ} (hV : 0 < V) (hVX : V ≤ X) {Y : ℝ} (hY : (X : ℝ) ≤ Y) :
    (Nat.clog 2 (X + 1) : ℝ) + 1 ≤ 2 + Real.log (Y + 1) / Real.log 2 ∧
      Real.log X ≤ Real.log Y ∧ (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ≤ 1 + Real.log Y := by
  have hx := Nat.cast_pos (α := ℝ).mpr (hV.trans_le hVX)
  have hl := Real.log_le_log hx hY
  refine ⟨?_, hl, ?_⟩
  · rw [← Real.natCeil_logb_natCast]
    have hn : 0 ≤ Real.logb (2 : ℕ) (X + 1 : ℕ) :=
      Real.logb_nonneg (by norm_num only [Nat.cast_ofNat]) (Nat.one_le_cast.mpr (Nat.succ_pos X))
    have hc := Nat.ceil_lt_add_one hn
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.logb] at hc ⊢
    have hh :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_add_one_pos X) (add_le_add hY (le_rfl : (1 : ℝ) ≤ 1)))
        (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2))
    linarith only [hc, hh]
  · have hh : (∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)) ≤ 1 + Real.log V := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
        harmonic_le_one_add_log V
    exact
      hh.trans
        (add_le_add le_rfl ((Real.log_le_log (Nat.cast_pos.mpr hV) (Nat.cast_le.mpr hVX)).trans hl))

/-- Use an explicit upper bound for the factor from the coefficient tail. -/
theorem mixed_sampling_factor_of_bound {X V : ℕ} (hV : 0 < V) (hVX : V ≤ X) {Y q T r σ : ℝ}
    (hY : (X : ℝ) ≤ Y) (hq : 1 ≤ q) (hT : 1 ≤ T) (hr : 0 < r) (hσ : 1 / 2 < σ) (B₀ : ℝ)
    (hB₀ : 1 + 1 / (2 * σ - 1) ≤ B₀) :
    let B := Real.log (2 * max 1 (2 * q * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let H := ∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)
    32 * Real.pi * ((Nat.clog 2 (X + 1) : ℝ) + 1) ^ 3 * B * (1 + 2 * r ^ 2 * Real.log X ^ 2) *
          H ^ 3 *
          (1 + 1 / (2 * σ - 1)) /
        r ≤
      32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
          (Real.log (18 * q * T) / Real.log (30 / 29)) *
          (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
          (1 + Real.log Y) ^ 3 *
          B₀ /
        r := by
  intro B H
  obtain ⟨hk, hx, hh⟩ := mixed_sampling_logs_le hV hVX hY
  have hx₀ := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (hV.trans_le hVX))
  have hB : 0 ≤ B :=
    div_nonneg (Real.log_nonneg (by linarith only [le_max_left 1 (2 * q * (2 + T + 3 / 2))]))
      (Real.log_nonneg (by norm_num only))
  have hH : 0 ≤ H := by
    dsimp only [H]; exact fixed_harmonic_nonneg V
  have hd : 0 < 2 * σ - 1 := by linarith only [hσ]
  have hb := mixed_local_count_factor_le hq hT
  have hb₀ := hB.trans hb
  have hy₀ := hx₀.trans hx
  have hk₀ := (Nat.cast_add_one_pos (α := ℝ) (Nat.clog 2 (X + 1))).le.trans hk
  gcongr

/-- All sampling factors for the initial strip are bounded in terms of a real upper
length Y, height, radius, and modulus, without the dyadic count or harmonic sum. -/
theorem mixed_sampling_factor_le {X V : ℕ} (hV : 0 < V) (hVX : V ≤ X) {Y q T r σ : ℝ}
    (hY : (X : ℝ) ≤ Y) (hq : 1 ≤ q) (hT : 1 ≤ T) (hr : 0 < r) (hlo : 73 / 125 ≤ σ) :
    let B := Real.log (2 * max 1 (2 * q * (2 + T + 3 / 2))) / Real.log (30 / 29)
    let H := ∑ j ∈ Finset.Icc 1 V, 1 / (j : ℝ)
    32 * Real.pi * ((Nat.clog 2 (X + 1) : ℝ) + 1) ^ 3 * B * (1 + 2 * r ^ 2 * Real.log X ^ 2) *
          H ^ 3 *
          (1 + 1 / (2 * σ - 1)) /
        r ≤
      32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
          (Real.log (18 * q * T) / Real.log (30 / 29)) *
          (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
          (1 + Real.log Y) ^ 3 *
          7 /
        r := by
  apply mixed_sampling_factor_of_bound hV hVX hY hq hT hr (by linarith only [hlo]) 7
  have hd : 0 < 2 * σ - 1 := by linarith only [hlo]
  have h := (div_le_iff₀ hd).2 (by linarith only [hlo] : 1 ≤ 6 * (2 * σ - 1))
  linarith only [h]

/-- Use an explicit upper bound for the factor from the coefficient tail. -/
private theorem primitive_disk_count_of_multiplier {q : ℕ} [NeZero q] (hq : 1 < q) (T r σ : ℝ)
    (hT : 1 ≤ T) (hr : 0 < r) (hσ : 1 / 2 < σ) (hhi : σ < 1) (G : ℝ)
    (hg : (2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)) ^ (1 / σ) ≤ G)
    (hg₀ : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (B₀ : ℝ) (hB₀ : 1 + 1 / (2 * σ - 1) ≤ B₀)
    (hy : 4 ≤ (q : ℝ) ^ (σ - 1 / 2)) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let Y := 2 * G * (q : ℝ)
    let K :=
      32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
          (Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)) *
          (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
          (1 + Real.log Y) ^ 3 *
          B₀ /
        r
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      K * ((12 * G + 12 * T) * 2 * (q : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  intro Y K
  let V := ⌊(q : ℝ) ^ (σ - 1 / 2)⌋₊
  let A := Real.sqrt q * (1 + Real.log q) * (1 + (1 + T) / σ) * ((V : ℝ) ^ (1 - σ) / (1 - σ))
  let N := max 1 ⌈(2 * A) ^ (1 / σ)⌉₊
  have hs : 1 / 2 ≤ σ := hσ.le
  have hq' := Nat.one_le_cast (α := ℝ).mpr hq.le
  have hv : 4 ≤ V :=
    (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).2 (by exact_mod_cast hy)
  have hV : 0 < V := Nat.lt_of_lt_of_le (by decide : 0 < 4) hv
  have hX : ((N * V : ℕ) : ℝ) ≤ Y := mixed_length_of_multiplier hq' hT hs hhi hy hg
  have hk :=
    mixed_sampling_factor_of_bound hV
      (Nat.le_mul_of_pos_left V (show 0 < N from Nat.zero_lt_one.trans_le (le_max_left _ _))) hX hq'
      hT hr hσ B₀ hB₀
  have he : (2 : ℝ) ^ (2 * σ - 1) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num only : (1 : ℝ) ≤ 2)
          (by linarith only [hhi] : 2 * σ - 1 ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hY :=
    (Nat.one_le_cast (α := ℝ).mpr
          (hV.trans_le
            (Nat.le_mul_of_pos_left V
              (show 0 < N from Nat.zero_lt_one.trans_le (le_max_left _ _))))).trans
      hX
  have hlog := Real.log_nonneg hY
  have hl := Real.log_nonneg (show 1 ≤ Y + 1 by linarith only [hY])
  have hb :=
    Real.log_nonneg
      (show 1 ≤ 18 * (q : ℝ) * T by
        nlinarith only [hq', hT, mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hT)])
  have hd : 0 < 2 * σ - 1 := by linarith only [hσ]
  have hB₀' := (add_nonneg zero_le_one (div_nonneg zero_le_one hd.le)).trans hB₀
  have hσ₀ : 0 < σ := by linarith only [hσ]
  have hf := mixed_factor_nonneg (Real.log_nonneg hq') (zero_le_one.trans hT) hσ₀ (sub_pos.mpr hhi)
  have hG : 0 ≤ G := (Real.rpow_nonneg hf _).trans hg
  have hK : 0 ≤ K := by
    exact
      mixed_sampling_nonneg
        (add_nonneg zero_le_two (div_nonneg hl (Real.log_nonneg (by norm_num only))))
        (div_nonneg hb (Real.log_nonneg (by norm_num only))) (add_nonneg zero_le_one hlog) hB₀'
        hr.le _
  apply (primitive_balanced_count_disk_le hq T r σ hT hr hσ hg₀ hhi hy Z hZ).trans
  apply
    mul_le_mul hk _
      (mul_nonneg
        (mul_nonneg (mixed_length_nonneg (Real.rpow_nonneg hf _) (zero_le_one.trans hT))
          (Real.rpow_nonneg zero_le_two _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hK
  gcongr

/-- Use an explicit upper bound for the factor from the coefficient tail. -/
theorem primitive_initial_count_disk_le {q : ℕ} [NeZero q] (hq : 1 < q) (T r σ : ℝ) (hT : 1 ≤ T)
    (hr : 0 < r) (hσ : 1 / 2 < σ) (hhi : σ ≤ 19 / 20)
    (hg₀ : (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (B₀ : ℝ) (hB₀ : 1 + 1 / (2 * σ - 1) ≤ B₀)
    (hy : 4 ≤ (q : ℝ) ^ (σ - 1 / 2)) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let G : ℝ := (30 * T * (1 + Real.log q)) ^ 2
    let Y := 2 * G * (q : ℝ)
    let K :=
      32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
          (Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)) *
          (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
          (1 + Real.log Y) ^ 3 *
          B₀ /
        r
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      K * ((12 * G + 12 * T) * 2 * (q : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) :=
  primitive_disk_count_of_multiplier hq T r σ hT hr hσ (by linarith only [hhi]) _
    (mixed_initial_multiplier_le (Nat.one_le_cast.mpr hq.le) hT hσ.le hhi) hg₀ B₀ hB₀ hy Z hZ

/-- On the initial substrip every factor outside the balanced power is bounded
uniformly in the real part by an explicit function of q, T, and the sampling radius. -/
theorem primitive_initial_count_le {q : ℕ} [NeZero q] (hq : 1 < q) (T r σ : ℝ) (hT : 1 ≤ T)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 59 / 100)
    (hy : 4 ≤ (q : ℝ) ^ (σ - 1 / 2)) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ :
      ∀ χ,
        ∀ ρ ∈ Z χ,
          χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) :
    let G : ℝ := (30 * T * (1 + Real.log q)) ^ 2
    let Y := 2 * G * (q : ℝ)
    let K :=
      32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
          (Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)) *
          (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
          (1 + Real.log Y) ^ 3 *
          7 /
        r
    (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      K * ((12 * G + 12 * T) * 2 * (q : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  apply
    primitive_initial_count_disk_le hq T r σ hT hr (by linarith only [hlo])
      (hhi.trans (by norm_num only)) _ 7 _ hy Z hZ
  · have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
    have h₂ := pow_le_pow_left₀ hr.le hr' 2
    linarith only [h₁, h₂]
  · have hd : 0 < 2 * σ - 1 := by linarith only [hlo]
    have h := (div_le_iff₀ hd).2 (by linarith only [hlo] : 1 ≤ 6 * (2 * σ - 1))
    linarith only [h]

/-- At fixed height the sampling length is eventually at most the square of the modulus.
The square of the logarithm grows strictly slower than the modulus. -/
theorem mixed_sampling_length_eventually (T : ℝ) :
    ∀ᶠ q : ℝ in Filter.atTop, 2 * (30 * T * (1 + Real.log q)) ^ 2 * q ≤ q ^ 2 := by
  let C := 7200 * T ^ 2 + 1
  have hc : 0 < C := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num only) (sq_nonneg _)) zero_lt_one
  have h :=
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (zero_lt_one : (0 : ℝ) < 1)).bound (inv_pos.mpr hc)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (1 : ℝ)] with q hb hl hq
  have hp : 0 ≤ q := zero_le_one.trans hq
  simp only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log q)),
    abs_of_nonneg hp] at hb
  have hb' : C * Real.log q ^ 2 ≤ q := by
    calc
      _ ≤ C * (C⁻¹ * q) := mul_le_mul_of_nonneg_left hb hc.le
      _ = q := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hs : (1 + Real.log q) ^ 2 ≤ (2 * Real.log q) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (zero_le_one.trans hl)) (by linarith only [hl]) 2
  have he : 2 * (30 * T * (1 + Real.log q)) ^ 2 ≤ q := by
    calc
      _ = 1800 * T ^ 2 * (1 + Real.log q) ^ 2 := by ring
      _ ≤ 1800 * T ^ 2 * (2 * Real.log q) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num only) (sq_nonneg _))
      _ ≤ C * Real.log q ^ 2 := by
        dsimp only [C]; nlinarith only [sq_nonneg (Real.log q)]
      _ ≤ q := hb'
  simpa only [pow_two] using mul_le_mul_of_nonneg_right he hp

/-- For fixed height at least one, both logarithms of the sampling length are eventually
bounded by three times the logarithm of the modulus. -/
theorem mixed_sampling_logs_eventually (T : ℝ) (hT : 1 ≤ T) :
    ∀ᶠ q : ℝ in Filter.atTop,
      let Y := 2 * (30 * T * (1 + Real.log q)) ^ 2 * q
      0 ≤ Real.log Y ∧ Real.log Y ≤ 3 * Real.log q ∧ Real.log (Y + 1) ≤ 3 * Real.log q := by
  filter_upwards [mixed_sampling_length_eventually T, Filter.eventually_ge_atTop (2 : ℝ)] with q hY
    hq
  intro Y
  have hl := Real.log_nonneg (show 1 ≤ q by linarith only [hq])
  have ha : 1 ≤ 30 * T * (1 + Real.log q) := by
    nlinarith only [hT, hl, mul_nonneg (zero_le_one.trans hT) hl]
  have hy : 1 ≤ Y := by
    dsimp only [Y]
    calc
      1 ≤ 2 * (1 : ℝ) ^ 2 * 2 := by norm_num only
      _ ≤ _ := by gcongr
  have hb : Y + 1 ≤ q ^ 3 := by
    calc
      _ ≤ q ^ 2 + 1 := add_le_add hY le_rfl
      _ ≤ q ^ 3 := by
        nlinarith only [hq, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq), sq_nonneg (q - 1)]
  have hc := Real.log_le_log (add_pos (zero_lt_one.trans_le hy) zero_lt_one) hb
  rw [Real.log_pow] at hc
  exact
    ⟨Real.log_nonneg hy,
      (Real.log_le_log (zero_lt_one.trans_le hy) (le_add_of_nonneg_right zero_le_one)).trans hc, hc⟩

/-- At fixed height and radius the prefactor in the initial count is eventually
bounded by the twelfth power of the logarithm of the modulus. -/
theorem mixed_initial_prefactor_le (T r : ℝ) (hT : 1 ≤ T) (hr : 0 < r) :
    ∀ᶠ q : ℝ in Filter.atTop,
      let G := (30 * T * (1 + Real.log q)) ^ 2
      let Y := 2 * G * q
      let K :=
        32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
            (Real.log (18 * q * T) / Real.log (30 / 29)) *
            (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
            (1 + Real.log Y) ^ 3 *
            7 /
          r
      K * ((12 * G + 12 * T) * 2) ≤ Real.log q ^ 12 := by
  let C :=
    32 * Real.pi * (2 + 3 / Real.log 2) ^ 3 * (2 / Real.log (30 / 29)) * (1 + 18 * r ^ 2) * 4 ^ 3 *
          7 /
        r *
      ((12 * (60 * T) ^ 2 + 12 * T) * 2)
  filter_upwards [mixed_sampling_logs_eventually T hT, Filter.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max C (max 1 (Real.log (18 * T))))] with q hy hq hb
  intro G Y K
  let x := Real.log q
  have hc : C ≤ x := (le_max_left _ _).trans hb
  have hx : 1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have ht := zero_lt_one.trans_le hT
  have hd := Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)
  have hl := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have ha : 2 + Real.log (Y + 1) / Real.log 2 ≤ (2 + 3 / Real.log 2) * x := by
    rw [add_mul, div_mul_eq_mul_div]
    exact add_le_add (by linarith only [hx]) (div_le_div_of_nonneg_right hy.2.2 hl.le)
  have hb' : Real.log (18 * q * T) / Real.log (30 / 29) ≤ (2 / Real.log (30 / 29)) * x := by
    rw [div_mul_eq_mul_div, mul_right_comm,
      Real.log_mul (mul_pos (by norm_num only) ht).ne' (zero_lt_one.trans_le hq).ne']
    apply div_le_div_of_nonneg_right _ hd.le
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    linarith only [this]
  have hs : 1 + 2 * r ^ 2 * Real.log Y ^ 2 ≤ (1 + 18 * r ^ 2) * x ^ 2 := by
    have hh := pow_le_pow_left₀ hy.1 hy.2.1 2
    have hx' := pow_le_pow_left₀ zero_le_one hx 2
    nlinarith only [hx', mul_le_mul_of_nonneg_left hh (mul_nonneg zero_le_two (sq_nonneg r))]
  have hg : G ≤ (60 * T) ^ 2 * x ^ 2 := by
    rw [← mul_pow]
    apply
      pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by norm_num only) ht.le)
          (add_nonneg zero_le_one (Real.log_nonneg hq)))
    nlinarith only [mul_le_mul_of_nonneg_left hx ht.le]
  have htx : T ≤ T * x ^ 2 := by
    simpa only [one_pow, mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hx 2) ht.le
  have hy' : 1 + Real.log Y ≤ 4 * x := by linarith only [hx, hy.2.1]
  have hg' : 12 * G + 12 * T ≤ (12 * (60 * T) ^ 2 + 12 * T) * x ^ 2 := by nlinarith only [hg, htx]
  calc
    _ ≤
        32 * Real.pi * ((2 + 3 / Real.log 2) * x) ^ 3 * ((2 / Real.log (30 / 29)) * x) *
              ((1 + 18 * r ^ 2) * x ^ 2) *
              (4 * x) ^ 3 *
              7 /
            r *
          (((12 * (60 * T) ^ 2 + 12 * T) * x ^ 2) * 2) :=
      by
      dsimp only [K]
      have hx₀ := zero_le_one.trans hx
      have hy₀ : 0 ≤ Real.log Y := hy.1
      have hqT : 1 ≤ 18 * q * T := by
        calc
          _ ≤ 18 * (1 : ℝ) * 1 := by norm_num only
          _ ≤ _ := by gcongr
      have hz := div_nonneg (Real.log_nonneg hqT) hd.le
      have hypos : 0 ≤ Y := by
        exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (zero_le_one.trans hq)
      have hlog := Real.log_nonneg (show 1 ≤ Y + 1 by linarith only [hypos])
      gcongr
    _ = C * x ^ 11 := by
      dsimp only [C]; ring
    _ ≤ x ^ 12 := by
      simpa only [pow_succ x 11, mul_comm] using
        mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hx) 11)

/-- Absorbing a logarithmic power still leaves a conductor saving of exponent 1/2000
on the initial substrip. This pays for summation over divisors of the ambient level. -/
theorem mixed_initial_conductor_saving (b : ℝ) :
    ∀ᶠ q : ℝ in Filter.atTop,
      ∀ σ : ℝ,
        σ ≤ 59 / 100 →
          Real.log q ^ b * q ^ (1 - 2 * (σ - 1 / 2) ^ 2) ≤
            q ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  have h := (isLittleO_log_rpow_rpow_atTop b (by norm_num only : (0 : ℝ) < 11 / 100000))
  filter_upwards [h.bound zero_lt_one, Filter.eventually_ge_atTop (1 : ℝ)] with q hq hq₁
  intro σ hh
  have hp := zero_lt_one.trans_le hq₁
  have hb : Real.log q ^ b ≤ q ^ (11 / 100000 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hq₁) _),
      abs_of_nonneg (Real.rpow_nonneg hp.le _), one_mul] using hq
  apply (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)).trans
  rw [← Real.rpow_add hp, add_comm]
  exact Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith only [mixed_initial_exponent_gap hh])

/-- The finite primitive family at fixed height admits a saving of 1/2000 in the
modulus exponent on the initial strip after absorbing the sampling losses. -/
theorem primitive_initial_density_saving (T r : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        73 / 125 ≤ σ →
          σ ≤ 59 / 100 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  have hp := mixed_initial_prefactor_le T r hT hr
  have ha := mixed_initial_conductor_saving ((12 : ℕ) : ℝ)
  have he :=
    (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 73 / 125 - 1 / 2)) |>.eventually_ge_atTop 4
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hcast.eventually hp, hcast.eventually ha,
    hcast.eventually he] with q hq hK hA hE
  intro _ σ hlo hhi Z hZ
  have hq' : 1 < q := hq
  have hq₁ := Nat.one_le_cast (α := ℝ).mpr hq'.le
  have hy := hE.trans (Real.rpow_le_rpow_of_exponent_le hq₁ (sub_le_sub_right hlo (1 / 2)))
  have h := primitive_initial_count_le hq' T r σ hT hr hr' hlo hhi hy Z hZ
  apply h.trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (zero_le_one.trans hq₁) _)).trans
  simpa only [Real.rpow_natCast (Real.log q) 12] using hA σ hhi

/-- At fixed height and radius, the primitive zero count with multiplicity satisfies
the density bound with coefficient 2.401 uniformly on the initial substrip for large moduli. -/
theorem primitive_initial_density (T r : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        73 / 125 ≤ σ →
          σ ≤ 59 / 100 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  filter_upwards [primitive_initial_density_saving T r hT hr hr'] with q h
  intro _ σ hlo hhi Z hZ
  exact
    (h σ hlo hhi Z hZ).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (NeZero.pos q)) (by linarith only))

/-- The full primitive rectangle retains the exponent saving of 1/2000 at fixed height
for every sufficiently large modulus, uniformly on the initial strip. -/
theorem primitive_height_density_saving (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 59 / 100 →
              primitiveHeightZeros M j σ t ≤
                ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  classical
  obtain ⟨Q, hQ⟩ :=
    Filter.eventually_atTop.mp
      (primitive_initial_density_saving (t + 1) (1 / 4) (by linarith only [ht]) (by norm_num only)
        le_rfl)
  refine ⟨Q, ?_⟩
  intro M j hj σ hlo hhi
  let Z (χ : DirichletCharacter ℂ (j.val + 1)) : Finset ℂ :=
    if hχ : χ ≠ 1 then
      if χ.IsPrimitive then
        DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - t * Complex.I)
          ((1 : ℂ) + t * Complex.I)
      else ∅
    else ∅
  have hZ (χ) (ρ) (hρ : ρ ∈ Z χ) :
    χ.IsPrimitive ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ t + 1 ∧ χ.completedLFunction ρ = 0 := by
    dsimp only [Z] at hρ
    split_ifs at hρ with hχ hp
    · obtain ⟨hl, hr, hb, ha, hz⟩ :=
        (DirichletL.mem_completedZeroCountRegion_iff (by linarith only [hhi]) ht).mp hρ
      exact ⟨hp, hl, hr, by linarith only [(abs_le.mpr ⟨hb, ha⟩)], hz⟩
    all_goals exact False.elim (Finset.notMem_empty _ hρ)
  apply le_trans _ (hQ (j.val + 1) hj σ hlo hhi Z hZ)
  unfold primitiveHeightZeros
  apply Finset.sum_le_sum
  intro χ _
  dsimp only [Z]
  split_ifs <;>
    simp only [DirichletL.completedZeroCount, DirichletL.completedMultiplicityCount,
      Finset.sum_empty, le_refl]

/-- At any fixed nonnegative height, all sufficiently large moduli satisfy the
initial-strip density estimate for the full primitive-character rectangle count. -/
theorem primitive_height_initial_density (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 59 / 100 →
              primitiveHeightZeros M j σ t ≤ ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨Q, h⟩ := primitive_height_density_saving t ht
  refine ⟨Q, ?_⟩
  intro M j hj σ hlo hhi
  exact
    (h M j hj σ hlo hhi).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos j.val))
        (by linarith only))

/-- A height-dependent constant extends the saved exponent to all conductor levels.
The finite initial levels are covered by a single family count. -/
theorem primitive_height_bound_saving (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            primitiveHeightZeros M j σ t ≤
              C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  obtain ⟨Q, hQ⟩ := primitive_height_density_saving t ht
  let N := max Q ⌈t⌉₊
  let C := max 1 (familyZeros N (73 / 125))
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C, hc, ?_⟩
  intro M j σ hlo hhi
  have hs : σ ≤ 1 := by linarith only [hhi]
  have hp : 1 ≤ ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.succ_pos j.val)) (by linarith only [hhi])
  by_cases hj : Q ≤ j.val + 1
  · exact (hQ M j hj σ hlo hhi).trans (le_mul_of_one_le_left (zero_le_one.trans hp) hc)
  · have hj' : j.val < N :=
      (Nat.lt_succ_self j.val).trans_le ((Nat.le_of_lt (lt_of_not_ge hj)).trans (le_max_left _ _))
    let k : Fin N := ⟨j.val, hj'⟩
    have htN : t ≤ (N : ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
    calc
      primitiveHeightZeros M j σ t = primitiveHeightZeros N k σ t := rfl
      _ ≤ familyZeros N σ := modulusHeight_family N k σ t hs ht htN
      _ ≤ familyZeros N (73 / 125) := family_antitone_sigma N hlo hs
      _ ≤ C := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hc) hp

/-- At fixed nonnegative height the initial-strip density estimate holds at every modulus.
A single family count at the lower endpoint covers all moduli below the asymptotic threshold. -/
theorem primitive_height_initial_bound (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            primitiveHeightZeros M j σ t ≤ C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨C, hc, h⟩ := primitive_height_bound_saving t ht
  refine ⟨C, hc, ?_⟩
  intro M j σ hlo hhi
  exact
    (h M j σ hlo hhi).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos j.val))
          (by linarith only))
        (zero_le_one.trans hc))

/-- One constant works simultaneously for every modulus, every height in a fixed
bounded interval, and every real part in the initial substrip. -/
theorem primitive_initial_bounded_heights (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            0 ≤ t →
            t ≤ H →
            primitiveHeightZeros M j σ t ≤ C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨C, hc, h⟩ := primitive_height_initial_bound H hH
  refine ⟨C, hc, ?_⟩
  intro M j σ t hlo hhi ht htH
  exact (modulus_height_mono M j σ (by linarith only [hhi]) ht htH).trans (h M j σ hlo hhi)

/-- At height log q, the sampling length and its successor have logarithms at most
ten times log q once log q reaches thirty. -/
theorem mixed_log_height_sampling {q : ℝ} (hq : 1 ≤ q) (hx : 30 ≤ Real.log q) :
    let x := Real.log q
    let Y := 2 * (30 * x * (1 + x)) ^ 2 * q
    0 ≤ Real.log Y ∧ Real.log Y ≤ 10 * x ∧ Real.log (Y + 1) ≤ 10 * x := by
  intro x Y
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hy : 1 ≤ Y := by
    dsimp only [Y]
    calc
      1 ≤ 2 * (30 * (1 : ℝ) * (1 + 1)) ^ 2 * 1 := by norm_num only
      _ ≤ _ := by gcongr
  have hp := zero_lt_one.trans_le hy
  have hq₀ := zero_lt_one.trans_le hq
  have he : Real.log Y = Real.log 2 + 2 * (Real.log 30 + Real.log x + Real.log (1 + x)) + x := by
    dsimp only [Y]
    have ht := mul_pos (by norm_num only : (0 : ℝ) < 30) hx₀
    have hs := add_pos zero_lt_one hx₀
    have hw := pow_pos (mul_pos ht hs) 2
    rw [Real.log_mul (mul_pos zero_lt_two hw).ne' hq₀.ne', Real.log_mul two_ne_zero hw.ne',
      Real.log_pow, Real.log_mul ht.ne' hs.ne', Real.log_mul (by norm_num only) hx₀.ne']
    rfl
  have ha := Real.log_le_log (add_pos hp zero_lt_one) (show Y + 1 ≤ 2 * Y by linarith only [hy])
  rw [Real.log_mul (by norm_num only) hp.ne'] at ha
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 30)
  have hl := Real.log_le_sub_one_of_pos hx₀
  have hl' := Real.log_le_sub_one_of_pos (add_pos zero_lt_one hx₀)
  exact
    ⟨Real.log_nonneg hy, by linarith only [he, h₂, h₃, hl, hl', hx], by
      linarith only [ha, he, h₂, h₃, hl, hl', hx]⟩

/-- Use an explicit upper bound for the factor from the coefficient tail. -/
theorem mixed_log_height_prefactor_of_bound (r : ℝ) (hr : 0 < r) (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ q : ℝ in Filter.atTop,
      let T := Real.log q
      let G := (30 * T * (1 + Real.log q)) ^ 2
      let Y := 2 * G * q
      let K :=
        32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
            (Real.log (18 * q * T) / Real.log (30 / 29)) *
            (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
            (1 + Real.log Y) ^ 3 *
            B₀ /
          r
      K * ((12 * G + 12 * T) * 2) ≤ Real.log q ^ 14 := by
  let C :=
    32 * Real.pi * (2 + 10 / Real.log 2) ^ 3 * (3 / Real.log (30 / 29)) * (1 + 200 * r ^ 2) *
          11 ^ 3 *
          B₀ /
        r *
      ((12 * (60 : ℝ) ^ 2 + 12) * 2)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max C 30)] with q hq hb
  intro T G Y K
  let x := Real.log q
  have hc : C ≤ x := (le_max_left _ _).trans hb
  have h30 : 30 ≤ x := (le_max_right _ _).trans hb
  have hx : 1 ≤ x := by linarith only [h30]
  have ht : 0 < T := zero_lt_one.trans_le hx
  have hT : 1 ≤ T := hx
  have hy := mixed_log_height_sampling hq h30
  have hd := Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)
  have hl := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have ha : 2 + Real.log (Y + 1) / Real.log 2 ≤ (2 + 10 / Real.log 2) * x := by
    rw [add_mul, div_mul_eq_mul_div]
    exact add_le_add (by linarith only [hx]) (div_le_div_of_nonneg_right hy.2.2 hl.le)
  have hb' : Real.log (18 * q * T) / Real.log (30 / 29) ≤ (3 / Real.log (30 / 29)) * x := by
    rw [div_mul_eq_mul_div, mul_right_comm,
      Real.log_mul (mul_pos (by norm_num only) ht).ne' (zero_lt_one.trans_le hq).ne']
    apply div_le_div_of_nonneg_right _ hd.le
    rw [Real.log_mul (by norm_num only) ht.ne']
    have hl₁ := Real.log_le_sub_one_of_pos ht
    have hl₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 18)
    change Real.log 18 + Real.log x + x ≤ 3 * x
    linarith only [hl₁, hl₂, h30]
  have hs : 1 + 2 * r ^ 2 * Real.log Y ^ 2 ≤ (1 + 200 * r ^ 2) * x ^ 2 := by
    have hh := pow_le_pow_left₀ hy.1 hy.2.1 2
    have hx' := pow_le_pow_left₀ zero_le_one hx 2
    nlinarith only [hx', mul_le_mul_of_nonneg_left hh (mul_nonneg zero_le_two (sq_nonneg r))]
  have hg : G ≤ 60 ^ 2 * x ^ 4 := by
    have hh :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (zero_le_one.trans hx))
        (show 1 + x ≤ 2 * x by linarith only [hx]) 2
    dsimp only [G]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (30 * x))]
  have htx : T ≤ x ^ 4 := by simpa only [pow_one] using (pow_le_pow_right₀ hx (by decide : 1 ≤ 4))
  have hy' : 1 + Real.log Y ≤ 11 * x := by linarith only [hx, hy.2.1]
  have hg' : 12 * G + 12 * T ≤ (12 * 60 ^ 2 + 12) * x ^ 4 := by nlinarith only [hg, htx]
  calc
    _ ≤
        32 * Real.pi * ((2 + 10 / Real.log 2) * x) ^ 3 * ((3 / Real.log (30 / 29)) * x) *
              ((1 + 200 * r ^ 2) * x ^ 2) *
              (11 * x) ^ 3 *
              B₀ /
            r *
          (((12 * 60 ^ 2 + 12) * x ^ 4) * 2) :=
      by
      dsimp only [K]
      have hx₀ := zero_le_one.trans hx
      have hy₀ : 0 ≤ Real.log Y := hy.1
      have hqT : 1 ≤ 18 * q * T := by
        calc
          _ ≤ 18 * (1 : ℝ) * 1 := by norm_num only
          _ ≤ _ := by gcongr
      have hz := div_nonneg (Real.log_nonneg hqT) hd.le
      have hypos : 0 ≤ Y := by
        exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (zero_le_one.trans hq)
      have hlog := Real.log_nonneg (show 1 ≤ Y + 1 by linarith only [hypos])
      gcongr
    _ = C * x ^ 13 := by
      dsimp only [C]; ring
    _ ≤ x ^ 14 := by
      simpa only [pow_succ x 13, mul_comm] using
        mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hx) 13)

/-- At height log q the initial-strip prefactor is eventually bounded by log q to
the fourteenth power for each fixed positive sampling radius. -/
theorem mixed_log_height_prefactor (r : ℝ) (hr : 0 < r) :
    ∀ᶠ q : ℝ in Filter.atTop,
      let T := Real.log q
      let G := (30 * T * (1 + Real.log q)) ^ 2
      let Y := 2 * G * q
      let K :=
        32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
            (Real.log (18 * q * T) / Real.log (30 / 29)) *
            (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
            (1 + Real.log Y) ^ 3 *
            7 /
          r
      K * ((12 * G + 12 * T) * 2) ≤ Real.log q ^ 14 := by
  exact mixed_log_height_prefactor_of_bound r hr 7 (by norm_num only)

/-- At logarithmic sampling height, the primitive zero count saves 1/2000 in the
conductor exponent uniformly over the initial strip. -/
theorem primitive_log_density_saving (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        73 / 125 ≤ σ →
          σ ≤ 59 / 100 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ Real.log q ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  have hp := mixed_log_height_prefactor r hr
  have ha := mixed_initial_conductor_saving ((14 : ℕ) : ℝ)
  have he :=
    (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 73 / 125 - 1 / 2)) |>.eventually_ge_atTop 4
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hcast.eventually hp, hcast.eventually ha,
    hcast.eventually he, hcast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with q hq
    hK hA hE hT
  intro _ σ hlo hhi Z hZ
  have hq' : 1 < q := hq
  have hq₁ := Nat.one_le_cast (α := ℝ).mpr hq'.le
  have hy := hE.trans (Real.rpow_le_rpow_of_exponent_le hq₁ (sub_le_sub_right hlo (1 / 2)))
  have h := primitive_initial_count_le hq' (Real.log q) r σ hT hr hr' hlo hhi hy Z hZ
  apply h.trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (zero_le_one.trans hq₁) _)).trans
  simpa only [Real.rpow_natCast (Real.log q) 14] using hA σ hhi

/-- For large moduli the initial-strip density exponent also holds at logarithmically
growing height, uniformly in the real part, for each fixed positive sampling radius. -/
theorem primitive_log_height_density (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        73 / 125 ≤ σ →
          σ ≤ 59 / 100 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ Real.log q ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  filter_upwards [primitive_log_density_saving r hr hr'] with q h
  intro _ σ hlo hhi Z hZ
  exact
    (h σ hlo hhi Z hZ).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (NeZero.pos q)) (by linarith only))

/-- The complete logarithmic rectangles retain the exponent saving for all sufficiently
large conductors, uniformly over the admissible heights. -/
theorem primitive_log_rectangle_saving :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 59 / 100 →
              0 ≤ t →
              t + 1 / 4 ≤ Real.log (j.val + 1 : ℕ) →
              primitiveHeightZeros M j σ t ≤
                ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  classical
  obtain ⟨Q, hQ⟩ :=
    Filter.eventually_atTop.mp (primitive_log_density_saving (1 / 4) (by norm_num only) le_rfl)
  refine ⟨Q, ?_⟩
  intro M j hj σ t hlo hhi ht hlog
  let Z (χ : DirichletCharacter ℂ (j.val + 1)) : Finset ℂ :=
    if hχ : χ ≠ 1 then
      if χ.IsPrimitive then
        DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - t * Complex.I)
          ((1 : ℂ) + t * Complex.I)
      else ∅
    else ∅
  have hZ (χ) (ρ) (hρ : ρ ∈ Z χ) :
    χ.IsPrimitive ∧
      σ ≤ ρ.re ∧
      ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ Real.log (j.val + 1 : ℕ) ∧ χ.completedLFunction ρ = 0 := by
    dsimp only [Z] at hρ
    split_ifs at hρ with hχ hp
    · obtain ⟨hl, hr, hb, ha, hz⟩ :=
        (DirichletL.mem_completedZeroCountRegion_iff (by linarith only [hhi]) ht).mp hρ
      exact ⟨hp, hl, hr, by linarith only [(abs_le.mpr ⟨hb, ha⟩), hlog], hz⟩
    all_goals exact False.elim (Finset.notMem_empty _ hρ)
  apply le_trans _ (hQ (j.val + 1) hj σ hlo hhi Z hZ)
  unfold primitiveHeightZeros
  apply Finset.sum_le_sum
  intro χ _
  dsimp only [Z]
  split_ifs <;>
    simp only [DirichletL.completedZeroCount, DirichletL.completedMultiplicityCount,
      Finset.sum_empty, le_refl]

/-- The full primitive zero count satisfies the initial-strip bound uniformly up to
height log q minus one quarter for all sufficiently large moduli q. -/
theorem primitive_initial_log_rectangle :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 59 / 100 →
              0 ≤ t →
              t + 1 / 4 ≤ Real.log (j.val + 1 : ℕ) →
              primitiveHeightZeros M j σ t ≤ ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨Q, hQ⟩ := primitive_log_rectangle_saving
  refine ⟨Q, fun M j hj σ t hlo hhi ht hlog ↦ (hQ M j hj σ t hlo hhi ht hlog).trans ?_⟩
  exact
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos j.val)) (by linarith only)

/-- For heights between one and q the sampling prefactor costs T squared times
an arbitrarily small power of q, uniformly in T. The comparison at modulus q cubed
bounds the logarithms while preserving the separate height factor. -/
private theorem mixed_power_prefactor (r B₀ ε : ℝ) (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hε : 0 < ε) :
    ∀ᶠ q : ℝ in Filter.atTop,
      ∀ T : ℝ,
        1 ≤ T →
          T ≤ q →
            let G := (30 * T * (1 + Real.log q)) ^ 2
            let Y := 2 * G * q
            let K :=
              32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
                  (Real.log (18 * q * T) / Real.log (30 / 29)) *
                  (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
                  (1 + Real.log Y) ^ 3 *
                  B₀ /
                r
            K * ((12 * G + 12 * T) * 2) ≤ T ^ 2 * q ^ ε := by
  let F : ℝ → ℝ := fun q ↦ q ^ (3 : ℝ)
  have hF : Filter.Tendsto F Filter.atTop Filter.atTop := tendsto_rpow_atTop (by norm_num only)
  have hK := hF.eventually (mixed_log_height_prefactor_of_bound r hr B₀ hB₀)
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop 14 hε).bound (inv_pos.mpr (by norm_num only : (0 : ℝ) < 3 ^ 14))
  filter_upwards [hK, hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (1 : ℝ)] with q hbound hpow hlog hq
  intro T hT hTq G Y K
  let Q := q ^ (3 : ℕ)
  let U := Real.log Q
  let W := 2 * (30 * U * (1 + U)) ^ 2 * Q
  have hq₀ := zero_lt_one.trans_le hq
  have hlog₀ := Real.log_nonneg hq
  have hU : U = 3 * Real.log q := by
    dsimp only [U, Q]
    rw [Real.log_pow, Nat.cast_ofNat]
  have hU₁ : 1 ≤ U := by linarith only [hU, hlog]
  have hqU : Real.log q ≤ U := by linarith only [hU, hlog]
  have hq₂ : q ^ 2 ≤ Q := by
    dsimp only [Q]
    exact pow_le_pow_right₀ hq (by decide)
  have hYW : Y ≤ W := by
    calc
      _ = 2 * (30 * (1 + Real.log q)) ^ 2 * (T ^ 2 * q) := by
        dsimp only [Y, G]; ring
      _ ≤ 2 * (30 * (1 + U)) ^ 2 * Q := by
        apply mul_le_mul
        · gcongr
        · dsimp only [Q]
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hT) hTq 2) hq₀.le
        · exact mul_nonneg (sq_nonneg _) hq₀.le
        · exact mul_nonneg zero_le_two (sq_nonneg _)
      _ ≤ W := by
        dsimp only [W]
        have hu : 30 * (1 + U) ≤ 30 * U * (1 + U) := by
          exact
            mul_le_mul_of_nonneg_right (by linarith only [hU₁])
              (add_nonneg zero_le_one (zero_le_one.trans hU₁))
        gcongr
  have hY : 1 ≤ Y := by
    dsimp only [Y, G]
    calc
      1 ≤ 2 * (30 * (1 : ℝ) * (1 + 0)) ^ 2 * 1 := by norm_num only
      _ ≤ _ := by gcongr
  have h18 : 1 ≤ 18 * q * T := by
    calc
      1 ≤ 18 * (1 : ℝ) * 1 := by norm_num only
      _ ≤ _ := by gcongr
  have h18W : 18 * q * T ≤ 18 * Q * U := by
    calc
      _ ≤ 18 * q ^ 2 := by
        rw [pow_two, ← mul_assoc]; gcongr
      _ ≤ 18 * Q * U := by
        exact
          (mul_le_mul_of_nonneg_left hq₂ (by norm_num only)).trans
            (le_mul_of_one_le_right
              (by
                dsimp only [Q]; exact mul_nonneg (by norm_num only) (pow_nonneg hq₀.le _))
              hU₁)
  have hG : G ≤ T ^ 2 * (30 * U * (1 + U)) ^ 2 := by
    calc
      _ = T ^ 2 * (30 * (1 + Real.log q)) ^ 2 := by
        dsimp only [G]; ring
      _ ≤ _ := by
        have hu : 30 * (1 + Real.log q) ≤ 30 * U * (1 + U) := by
          have h30 : (30 : ℝ) ≤ 30 * U := by linarith only [hU₁]
          exact
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hqU)
                  (by norm_num only : (0 : ℝ) ≤ 30)).trans
              (mul_le_mul_of_nonneg_right h30 (add_nonneg zero_le_one (zero_le_one.trans hU₁)))
        gcongr
  have hTU : T ≤ T ^ 2 * U := by
    rw [pow_two, mul_assoc]
    exact le_mul_of_one_le_right (zero_le_one.trans hT) (one_le_mul_of_one_le_of_one_le hT hU₁)
  have hlog₂ := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have hlog₃ := Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)
  have hylog := Real.log_nonneg hY
  have hwlog := Real.log_nonneg (hY.trans hYW)
  have hyadd := Real.log_nonneg (show 1 ≤ Y + 1 by linarith only [hY])
  have hwadd := Real.log_nonneg (show 1 ≤ W + 1 by linarith only [hY, hYW])
  have hl18 := Real.log_nonneg h18
  have hw18 := Real.log_nonneg (h18.trans h18W)
  let B :=
    32 * Real.pi * (2 + Real.log (W + 1) / Real.log 2) ^ 3 *
        (Real.log (18 * Q * U) / Real.log (30 / 29)) *
        (1 + 2 * r ^ 2 * Real.log W ^ 2) *
        (1 + Real.log W) ^ 3 *
        B₀ /
      r
  have hKB : K ≤ B := by
    dsimp only [K, B]; gcongr
  have hBn : 0 ≤ B := by
    exact
      mixed_sampling_nonneg (add_nonneg zero_le_two (div_nonneg hwadd hlog₂.le))
        (div_nonneg hw18 hlog₃.le) (add_nonneg zero_le_one hwlog) hB₀ hr.le _
  have hmult : (12 * G + 12 * T) * 2 ≤ T ^ 2 * ((12 * (30 * U * (1 + U)) ^ 2 + 12 * U) * 2) := by
    calc
      _ ≤ (12 * (T ^ 2 * (30 * U * (1 + U)) ^ 2) + 12 * (T ^ 2 * U)) * 2 := by gcongr
      _ = _ := by ring
  have hbound' : B * ((12 * (30 * U * (1 + U)) ^ 2 + 12 * U) * 2) ≤ U ^ 14 := by
    simpa only [Function.comp_apply, F, Real.rpow_ofNat, Q] using hbound
  have hpow' : U ^ 14 ≤ q ^ ε := by
    have h := hpow
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog₀ 14),
      abs_of_nonneg (Real.rpow_nonneg hq₀.le _), Real.rpow_ofNat] at h
    rw [hU, mul_pow]
    exact (le_inv_mul_iff₀ (by norm_num only : (0 : ℝ) < 3 ^ 14)).mp h
  calc
    _ ≤ B * (T ^ 2 * ((12 * (30 * U * (1 + U)) ^ 2 + 12 * U) * 2)) :=
      mul_le_mul hKB hmult
        (mul_nonneg (mixed_length_nonneg (sq_nonneg _) (zero_le_one.trans hT)) zero_le_two) hBn
    _ = T ^ 2 * (B * ((12 * (30 * U * (1 + U)) ^ 2 + 12 * U) * 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound'.trans hpow') (sq_nonneg T)

/-- Absorb the sampling prefactor at power height for any fixed admissible Jensen window. -/
private theorem primitive_power_density_of_disk (r δ σ₀ B₀ : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (hσ₀ : 1 / 2 < σ₀) (hB₀ : 0 ≤ B₀)
    (hg : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 59 / 100 → (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2)
    (hB : ∀ σ : ℝ, σ₀ ≤ σ → 1 + 1 / (2 * σ - 1) ≤ B₀) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        σ₀ ≤ σ →
          σ ≤ 59 / 100 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ (q : ℝ) ^ δ ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (δ * 14 + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  have ht := tendsto_rpow_atTop hδ
  have hp :=
    (Real.tendsto_exp_atTop.comp ht).eventually (mixed_log_height_prefactor_of_bound r hr B₀ hB₀)
  have hl := (isLittleO_log_rpow_atTop hδ).eventuallyLE
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := (tendsto_rpow_atTop (sub_pos.mpr hσ₀)).eventually_ge_atTop 4
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hcast.eventually hp, hcast.eventually hl,
    hcast.eventually he] with q hq hK hlog hE
  intro _ σ hlo hhi Z hZ
  have hq' : 1 < q := hq
  have hq₁ := Nat.one_le_cast (α := ℝ).mpr hq'.le
  let T := (q : ℝ) ^ δ
  have hT : 1 ≤ T := Real.one_le_rpow hq₁ hδ.le
  have hT₀ := zero_lt_one.trans_le hT
  have hlog₀ := Real.log_nonneg hq₁
  have hq₀ := zero_lt_one.trans_le hq₁
  have hlogT : Real.log q ≤ T := by
    change ‖Real.log (q : ℝ)‖ ≤ ‖T‖ at hlog
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog₀, abs_of_nonneg hT₀.le] using hlog
  have hqT : (q : ℝ) ≤ Real.exp T := (Real.log_le_iff_le_exp hq₀).mp hlogT
  have hy := hE.trans (Real.rpow_le_rpow_of_exponent_le hq₁ (sub_le_sub_right hlo (1 / 2)))
  have h :=
    primitive_initial_count_disk_le hq' T r σ hT hr (hσ₀.trans_le hlo)
      (hhi.trans (by norm_num only)) (hg σ hlo hhi) B₀ (hB σ hlo) hy Z hZ
  dsimp only [Function.comp_apply] at hK
  simp only [Real.log_exp] at hK
  apply h.trans
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ hK) (Real.rpow_nonneg hq₀.le _))
  · change T ^ 14 * _ ≤ _
    rw [← Real.rpow_natCast T 14, ← Real.rpow_mul hq₀.le, ← Real.rpow_add hq₀]
    exact le_rfl
  · let Y := 2 * (30 * T * (1 + Real.log q)) ^ 2 * q
    let W := 2 * (30 * T * (1 + T)) ^ 2 * Real.exp T
    have hY : 1 ≤ Y := by
      dsimp only [Y]
      calc
        1 ≤ 2 * (30 * (1 : ℝ) * (1 + 0)) ^ 2 * 1 := by norm_num only
        _ ≤ _ := by gcongr
    have hYW : Y ≤ W := by
      dsimp only [Y, W]; gcongr
    have hW := hY.trans hYW
    have hylog := Real.log_nonneg hY
    have hwlog := Real.log_nonneg hW
    have hyadd := Real.log_nonneg (show 1 ≤ Y + 1 by linarith only [hY])
    have hwadd := Real.log_nonneg (show 1 ≤ W + 1 by linarith only [hW])
    have h18 : 1 ≤ 18 * (q : ℝ) * T := by
      calc
        1 ≤ 18 * (1 : ℝ) * 1 := by norm_num only
        _ ≤ _ := by gcongr
    have hl18 := Real.log_nonneg h18
    have hwe := Real.log_nonneg (h18.trans (show 18 * (q : ℝ) * T ≤ 18 * Real.exp T * T by gcongr))
    have hl₂ := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
    have hl₃ := Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)
    gcongr

/-- The auxiliary height absorbs the numerical multiplier while retaining the
chosen height exponent α after squaring. -/
private noncomputable def narrowAuxHeight (T α : ℝ) : ℝ :=
  (20 / 3 : ℝ) * T ^ (α / 2)

/-- Separate the power of T in the auxiliary quadratic multiplier. -/
private theorem narrow_multiplier_factor {T : ℝ} (hT : 0 ≤ T) (q α : ℝ) :
    (30 * narrowAuxHeight T α * (1 + Real.log q)) ^ 2 = (200 * (1 + Real.log q)) ^ 2 * T ^ α := by
  have hpow : (T ^ (α / 2)) ^ 2 = T ^ α := by
    rw [← Real.rpow_mul_natCast hT]
    rw [show α / 2 * ((2 : ℕ) : ℝ) = α by
        norm_num only [Nat.cast_ofNat]; ring]
  calc
    _ = (200 * (1 + Real.log q)) ^ 2 * (T ^ (α / 2)) ^ 2 := by
      dsimp only [narrowAuxHeight]; ring
    _ = _ := by rw [hpow]

/-- For the narrow Jensen window, the lower threshold 17/30 bounds the
logarithmic multiplier, while the height retains its individual exponent 1/σ. -/
private theorem mixed_narrow_multiplier {q T σ : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (hs : 17 / 30 ≤ σ)
    (hh : σ ≤ 19 / 20) :
    (2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)) ^ (1 / σ) ≤
      (30 * narrowAuxHeight T (1 / σ) * (1 + Real.log q)) ^ 2 := by
  let F := 2 * (1 + Real.log q) * (1 + (1 + T) / σ) / (1 - σ)
  let D := 200 * (1 + Real.log q)
  have hqlog := Real.log_nonneg hq
  have hD : 1 ≤ D := by
    dsimp only [D]; linarith only [hqlog]
  have hD₀ := zero_le_one.trans hD
  have hT₀ := zero_le_one.trans hT
  have hp : 0 < σ := by linarith only [hs]
  have hd : 0 < 1 - σ := by linarith only [hh]
  have hdiv : (1 + T) / σ ≤ 2 * (1 + T) := by
    apply (div_le_iff₀ hp).mpr
    have h₁ : 0 ≤ 1 + T := by linarith only [hT₀]
    have h₂ : 0 ≤ σ - 1 / 2 := by linarith only [hs]
    nlinarith only [mul_nonneg h₁ h₂]
  have hb : (1 + (1 + T) / σ) / (1 - σ) ≤ 100 * T := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hdiv, hT, mul_nonneg hT₀ (sub_nonneg.mpr hh)]
  have hF : F ≤ D * T :=
    (show F = (2 * (1 + Real.log q)) * ((1 + (1 + T) / σ) / (1 - σ)) by
          dsimp only [F]; ring).le.trans
      ((mul_le_mul_of_nonneg_left hb
            (mul_nonneg zero_le_two (add_nonneg zero_le_one hqlog))).trans_eq
        (by
          dsimp only [D]; ring))
  have hpT : 1 / σ ≤ (30 / 17 : ℝ) := (div_le_iff₀ hp).mpr (by linarith only [hs])
  have hpD : 1 / σ ≤ (2 : ℝ) := hpT.trans (by norm_num only)
  rw [narrow_multiplier_factor hT₀]
  change F ^ (1 / σ) ≤ D ^ 2 * T ^ (1 / σ)
  calc
    _ ≤ (D * T) ^ (1 / σ) :=
      Real.rpow_le_rpow
        (by
          dsimp only [F]; exact mixed_factor_nonneg hqlog hT₀ hp hd)
        hF (div_nonneg zero_le_one hp.le)
    _ = D ^ (1 / σ) * T ^ (1 / σ) := Real.mul_rpow hD₀ hT₀
    _ ≤ _ := by
      rw [← Real.rpow_natCast D 2]
      have he : 1 / σ ≤ ((2 : ℕ) : ℝ) := by simpa only [Nat.cast_ofNat] using hpD
      exact
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD he) le_rfl (Real.rpow_nonneg hT₀ _)
          (Real.rpow_nonneg hD₀ _)

/-- For a large modulus, apply the quadratic prefactor at the auxiliary height.
The original height costs at most a factor four, absorbed by half the logarithmic allowance. -/
private theorem mixed_narrow_prefactor (r B₀ ε : ℝ) (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hε : 0 < ε) :
    ∀ᶠ q : ℝ in Filter.atTop,
      ∀ T α : ℝ,
        1 ≤ T →
          T ≤ q →
            1 ≤ α →
              α ≤ 30 / 17 →
                let G := (30 * narrowAuxHeight T α * (1 + Real.log q)) ^ 2
                let Y := 2 * G * q
                let K :=
                  32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 *
                      (Real.log (18 * q * T) / Real.log (30 / 29)) *
                      (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
                      (1 + Real.log Y) ^ 3 *
                      B₀ /
                    r
                K * ((12 * G + 12 * T) * 2) ≤ T ^ α * q ^ ε := by
  have hε₂ : 0 < ε / 2 := by linarith only [hε]
  have hu :=
    (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 2 / 17)).eventually_ge_atTop (20 / 3 : ℝ)
  have hc := (tendsto_rpow_atTop hε₂).eventually_ge_atTop (4 * (20 / 3 : ℝ) ^ 2)
  filter_upwards [mixed_power_prefactor r B₀ (ε / 2) hr hB₀ hε₂, hu, hc,
    Filter.eventually_ge_atTop (1 : ℝ)] with q hbound hu hc hq
  intro T α hT hTq hα hαhi G Y K
  let U := narrowAuxHeight T α
  have hq₀ := zero_lt_one.trans_le hq
  have hT₀ := zero_lt_one.trans_le hT
  have hU : 1 ≤ U :=
    one_le_mul_of_one_le_of_one_le (by norm_num only) (Real.one_le_rpow hT (by linarith only [hα]))
  have hUq : U ≤ q := by
    calc
      _ ≤ q ^ (2 / 17 : ℝ) * q ^ (15 / 17 : ℝ) :=
        mul_le_mul hu
          ((Real.rpow_le_rpow_of_exponent_le hT
                (by linarith only [hαhi] : α / 2 ≤ (15 / 17 : ℝ))).trans
            (Real.rpow_le_rpow hT₀.le hTq (by norm_num only)))
          (Real.rpow_nonneg hT₀.le _) (Real.rpow_nonneg hq₀.le _)
      _ = q := by
        rw [← Real.rpow_add hq₀]; norm_num only; rw [Real.rpow_one]
  have hU_sq : U ^ 2 = (20 / 3 : ℝ) ^ 2 * T ^ α := by
    dsimp only [U, narrowAuxHeight]
    rw [mul_pow, ← Real.rpow_mul_natCast hT₀.le]
    rw [show α / 2 * ((2 : ℕ) : ℝ) = α by
        norm_num only [Nat.cast_ofNat]; ring]
  have hTG : T ≤ G := by
    dsimp only [G]
    rw [narrow_multiplier_factor hT₀.le]
    have hlog := Real.log_nonneg hq
    have hB : 1 ≤ (200 * (1 + Real.log q)) ^ 2 := by exact one_le_pow₀ (by linarith only [hlog])
    exact
      ((Real.rpow_one T).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hT hα)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hT₀.le _) hB)
  have hlog : Real.log (18 * q * T) ≤ 2 * Real.log (18 * q * U) := by
    have hq18 := mul_pos (by norm_num only : (0 : ℝ) < 18) hq₀
    have hpos := mul_pos hq18 hT₀
    have hcomp : 18 * q * T ≤ (18 * q * U) ^ 2 := by
      calc
        _ ≤ 18 * q * q := mul_le_mul_of_nonneg_left hTq (hq18.le)
        _ ≤ (18 * q) ^ 2 := by nlinarith only [sq_nonneg q]
        _ ≤ _ := pow_le_pow_left₀ hq18.le (le_mul_of_one_le_right hq18.le hU) 2
    have he := Real.log_le_log hpos hcomp
    simpa only [Real.log_pow, Nat.cast_ofNat] using he
  let A :=
    32 * Real.pi * (2 + Real.log (Y + 1) / Real.log 2) ^ 3 * (1 + 2 * r ^ 2 * Real.log Y ^ 2) *
        (1 + Real.log Y) ^ 3 *
        B₀ /
      (Real.log (30 / 29) * r)
  have hY : 1 ≤ Y := by
    dsimp only [Y]
    have hG := hT.trans hTG
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num only) hG) hq
  have hlogY := Real.log_nonneg hY
  have hlogY' := Real.log_nonneg (by linarith only [hY] : 1 ≤ Y + 1)
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num only)
    have hl₃ : 0 < Real.log (30 / 29) := Real.log_pos (by norm_num only)
    exact
      div_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
                (pow_nonneg (add_nonneg zero_le_two (div_nonneg hlogY' hl₂.le)) _))
              (mixed_log_weight_nonneg _ _))
            (pow_nonneg (add_nonneg zero_le_one hlogY) _))
          hB₀)
        (mul_nonneg hl₃.le hr.le)
  have hK : K = A * Real.log (18 * q * T) := by
    dsimp only [K, A]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hlogU : 0 ≤ Real.log (18 * q * U) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num only) hq) hU
  have hterm : (12 * G + 12 * T) * 2 ≤ 2 * ((12 * G + 12 * U) * 2) := by linarith only [hTG, hU]
  have haux : A * Real.log (18 * q * U) * ((12 * G + 12 * U) * 2) ≤ U ^ 2 * q ^ (ε / 2) := by
    refine le_trans ?_ (hbound U hU hUq)
    dsimp only [A, Y, G, U]
    exact
      le_of_eq
        (by
          simp only [div_eq_mul_inv, mul_inv_rev]; ring)
  calc
    _ ≤ (2 * (A * Real.log (18 * q * U))) * (2 * ((12 * G + 12 * U) * 2)) := by
      apply mul_le_mul
      · rw [hK, mul_left_comm 2 A]
        exact mul_le_mul_of_nonneg_left hlog hA
      · exact hterm
      · exact mul_nonneg (mixed_length_nonneg (hT₀.le.trans hTG) hT₀.le) zero_le_two
      · exact mul_nonneg zero_le_two (mul_nonneg hA hlogU)
    _ = 4 * (A * Real.log (18 * q * U) * ((12 * G + 12 * U) * 2)) := by ring
    _ ≤ 4 * (U ^ 2 * q ^ (ε / 2)) := mul_le_mul_of_nonneg_left haux (by norm_num only)
    _ = T ^ α * ((4 * (20 / 3 : ℝ) ^ 2) * q ^ (ε / 2)) := by
      rw [hU_sq]; ring
    _ ≤ _ := by
      have hpow : q ^ ε = q ^ (ε / 2) * q ^ (ε / 2) := by
        rw [← Real.rpow_add hq₀]; congr 1; ring
      rw [hpow]
      exact
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hq₀.le _))
          (Real.rpow_nonneg hT₀.le _)

/-- For heights between one and the conductor, retain the actual height
factor in the primitive detector estimate. The logarithmic allowance and
the cutoff in the conductor are uniform over those heights. -/
private theorem primitive_height_density_sharp (r σ₀ B₀ ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hσ₀ : 1 / 2 < σ₀) (hB₀ : 0 ≤ B₀) (hmin : 17 / 30 ≤ σ₀)
    (hg : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 19 / 20 → (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2)
    (hB : ∀ σ : ℝ, σ₀ ≤ σ → 1 + 1 / (2 * σ - 1) ≤ B₀) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        σ₀ ≤ σ →
          σ ≤ 19 / 20 →
          ∀ T : ℝ,
            1 ≤ T →
              T ≤ q →
              ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
                (∀ χ,
                    ∀ ρ ∈ Z χ,
                      χ.IsPrimitive ∧
                        σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ T ∧ χ.completedLFunction ρ = 0) →
                  (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                    T ^ (1 / σ) * (q : ℝ) ^ (ε + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := hcast.eventually (mixed_narrow_prefactor r B₀ ε hr hB₀ hε)
  have he := hcast.eventually ((tendsto_rpow_atTop (sub_pos.mpr hσ₀)).eventually_ge_atTop 4)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hp, he] with q hq hK hE
  intro _ σ hlo hhi T hT hTq Z hZ
  have hq' : 1 < q := hq
  have hq₁ := Nat.one_le_cast (α := ℝ).mpr hq'.le
  have hq₀ := zero_lt_one.trans_le hq₁
  have hy := hE.trans (Real.rpow_le_rpow_of_exponent_le hq₁ (sub_le_sub_right hlo (1 / 2)))
  have h :=
    primitive_disk_count_of_multiplier hq' T r σ hT hr (hσ₀.trans_le hlo) (by linarith only [hhi]) _
      (mixed_narrow_multiplier hq₁ hT (hmin.trans hlo) hhi) (hg σ hlo hhi) B₀ (hB σ hlo) hy Z hZ
  apply h.trans
  have hσ : 0 < σ := by linarith only [hσ₀, hlo]
  have hα : 1 ≤ 1 / σ := (le_div_iff₀ hσ).mpr (by linarith only [hhi])
  have hαhi : 1 / σ ≤ (30 / 17 : ℝ) := (div_le_iff₀ hσ).mpr (by linarith only [hmin, hlo])
  rw [← mul_assoc]
  apply
    (mul_le_mul_of_nonneg_right (hK T (1 / σ) hT hTq hα hαhi) (Real.rpow_nonneg hq₀.le _)).trans_eq
  rw [Real.rpow_add hq₀, mul_assoc]

/-- At power height q^δ with δ at most one, the explicit detector costs
δ/σ in the conductor exponent and any prescribed positive allowance ε for logarithms. -/
private theorem primitive_power_density_sharp (r δ σ₀ B₀ ε : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hr : 0 < r) (hε : 0 < ε) (hσ₀ : 1 / 2 < σ₀) (hB₀ : 0 ≤ B₀) (hmin : 17 / 30 ≤ σ₀)
    (hg : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 19 / 20 → (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2)
    (hB : ∀ σ : ℝ, σ₀ ≤ σ → 1 + 1 / (2 * σ - 1) ≤ B₀) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        σ₀ ≤ σ →
          σ ≤ 19 / 20 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ (q : ℝ) ^ δ ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (δ * (1 / σ) + ε + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  have h := primitive_height_density_sharp r σ₀ B₀ ε hr hε hσ₀ hB₀ hmin hg hB
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with q hq hq₁
  intro _ σ hlo hhi Z hZ
  have hbase : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq₁
  have hq₀ := zero_lt_one.trans_le hbase
  let T := (q : ℝ) ^ δ
  have hT : 1 ≤ T := Real.one_le_rpow hbase hδ.le
  have hTq : T ≤ q := (Real.rpow_le_rpow_of_exponent_le hbase hδ₁).trans_eq (Real.rpow_one _)
  refine (hq σ hlo hhi T hT hTq Z hZ).trans_eq ?_
  dsimp only [T]
  rw [← Real.rpow_mul hq₀.le, ← Real.rpow_add hq₀]
  congr 1
  ring

/-- At height q^δ with δ positive, the primitive multiplicity count on the initial strip
has conductor exponent 1 - 2(σ - 1/2)^2 + 14δ for sufficiently large q. Comparing the
sampling prefactor at exp(q^δ) retains the real-part dependence of the balanced estimate. -/
theorem primitive_power_density_bound (r δ : ℝ) (hδ : 0 < δ) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        73 / 125 ≤ σ →
          σ ≤ 59 / 100 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ (q : ℝ) ^ δ ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (δ * 14 + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  apply primitive_power_density_of_disk r δ (73 / 125) 7 hδ hr (by norm_num only) (by norm_num only)
  · intro σ hlo hhi
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
    have h₂ := pow_le_pow_left₀ hr.le hr' 2
    linarith only [h₁, h₂]
  · intro σ hlo
    have hd : 0 < 2 * σ - 1 := by linarith only [hlo]
    have h := (div_le_iff₀ hd).2 (by linarith only [hlo] : 1 ≤ 6 * (2 * σ - 1))
    linarith only [h]

/-- On the initial strip the primitive count retains its conductor saving at height
q^(11/1400000). Compare the explicit sampling prefactor with its logarithmic-height
bound at the larger real scale exp(q^(11/1400000)). -/
theorem primitive_power_density_saving (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∀ᶠ q : ℕ in Filter.atTop,
      ∀ [NeZero q] (σ : ℝ),
        73 / 125 ≤ σ →
          σ ≤ 59 / 100 →
          ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
            (∀ χ,
                ∀ ρ ∈ Z χ,
                  χ.IsPrimitive ∧
                    σ ≤ ρ.re ∧
                    ρ.re ≤ 1 ∧
                    |ρ.im| + r ≤ (q : ℝ) ^ (11 / 1400000 : ℝ) ∧ χ.completedLFunction ρ = 0) →
              (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                (q : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  have h := primitive_power_density_bound r (11 / 1400000) (by norm_num only) hr hr'
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with q hq hq₁
  intro _ σ hlo hhi Z hZ
  apply (hq σ hlo hhi Z hZ).trans
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₁)
  linarith only [mixed_initial_exponent_gap hhi]

/-- Apply the power-height estimate to all primitive rectangle zeros with a fixed window. -/
private theorem primitive_power_rectangle_of_count (δ r σ₀ σ₁ : ℝ) (E : ℝ → ℝ) (hσ₁ : σ₁ ≤ 1)
    (hcount :
      ∀ᶠ q : ℕ in Filter.atTop,
        ∀ [NeZero q] (σ : ℝ),
          σ₀ ≤ σ →
            σ ≤ σ₁ →
            ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
              (∀ χ,
                  ∀ ρ ∈ Z χ,
                    χ.IsPrimitive ∧
                      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + r ≤ (q : ℝ) ^ δ ∧ χ.completedLFunction ρ = 0) →
                (∑ χ, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
                  (q : ℝ) ^ (E σ + (1 - 2 * (σ - 1 / 2) ^ 2))) :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            σ₀ ≤ σ →
              σ ≤ σ₁ →
              0 ≤ t →
              t + r ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ →
              primitiveHeightZeros M j σ t ≤
                ((j.val + 1 : ℕ) : ℝ) ^ (E σ + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  classical
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hcount
  refine ⟨Q, ?_⟩
  intro M j hj σ t hlo hhi ht hlog
  let Z (χ : DirichletCharacter ℂ (j.val + 1)) : Finset ℂ :=
    if hχ : χ ≠ 1 then
      if χ.IsPrimitive then
        DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - t * Complex.I)
          ((1 : ℂ) + t * Complex.I)
      else ∅
    else ∅
  have hZ (χ) (ρ) (hρ : ρ ∈ Z χ) :
    χ.IsPrimitive ∧
      σ ≤ ρ.re ∧
      ρ.re ≤ 1 ∧ |ρ.im| + r ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ ∧ χ.completedLFunction ρ = 0 := by
    dsimp only [Z] at hρ
    split_ifs at hρ with hχ hp
    · obtain ⟨hl, hr, hb, ha, hz⟩ :=
        (DirichletL.mem_completedZeroCountRegion_iff (hhi.trans hσ₁) ht).mp hρ
      exact ⟨hp, hl, hr, by linarith only [(abs_le.mpr ⟨hb, ha⟩), hlog], hz⟩
    all_goals exact False.elim (Finset.notMem_empty _ hρ)
  apply le_trans _ (hQ (j.val + 1) hj σ hlo hhi Z hZ)
  unfold primitiveHeightZeros
  apply Finset.sum_le_sum
  intro χ _
  dsimp only [Z]
  split_ifs <;>
    simp only [DirichletL.completedZeroCount, DirichletL.completedMultiplicityCount,
      Finset.sum_empty, le_refl]

/-- Apply the original power-height estimate to a rectangle with an admissible fixed window. -/
private theorem primitive_power_rectangle_of_disk (δ r σ₀ B₀ : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (hσ₀ : 1 / 2 < σ₀) (hB₀ : 0 ≤ B₀)
    (hg : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 59 / 100 → (2 - σ) ^ 2 + r ^ 2 ≤ (29 / 20 : ℝ) ^ 2)
    (hB : ∀ σ : ℝ, σ₀ ≤ σ → 1 + 1 / (2 * σ - 1) ≤ B₀) :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            σ₀ ≤ σ →
              σ ≤ 59 / 100 →
              0 ≤ t →
              t + r ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ →
              primitiveHeightZeros M j σ t ≤
                ((j.val + 1 : ℕ) : ℝ) ^ (δ * 14 + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  exact
    primitive_power_rectangle_of_count δ r σ₀ (59 / 100) (fun _ ↦ δ * 14) (by norm_num only)
      (primitive_power_density_of_disk r δ σ₀ B₀ hδ hr hσ₀ hB₀ hg hB)

/-- For each fixed δ > 0 and sufficiently large conductor q, the primitive zero count
on the initial strip up to t + 1/4 ≤ q^δ has exponent 14δ + 1 - 2(σ - 1/2)^2.
Apply the power-height estimate to all rectangle zeros with their multiplicities. -/
theorem primitive_power_rectangle_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 59 / 100 →
              0 ≤ t →
              t + 1 / 4 ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ →
              primitiveHeightZeros M j σ t ≤
                ((j.val + 1 : ℕ) : ℝ) ^ (δ * 14 + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  apply
    primitive_power_rectangle_of_disk δ (1 / 4) (73 / 125) 7 hδ (by norm_num only)
      (by norm_num only) (by norm_num only)
  · intro σ hlo hhi
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
    norm_num only at h₁ ⊢
    linarith only [h₁]
  · intro σ hlo
    have hd : 0 < 2 * σ - 1 := by linarith only [hlo]
    have h := (div_le_iff₀ hd).2 (by linarith only [hlo] : 1 ≤ 6 * (2 * σ - 1))
    linarith only [h]

/-- Conductor exponent of the narrow-window estimate at real threshold σ
and height growing as the δ power of the conductor. -/
noncomputable def leftPowerExponent (δ σ : ℝ) : ℝ :=
  δ * (1 / σ) + 1 / 1000000 + (1 - 2 * (σ - 1 / 2) ^ 2)

/-- The exact exponent comparison at the right endpoint propagates left on the
initial strip. The comparison itself forces the height power δ to be small. -/
theorem left_power_exp_le_of_gap {δ σ σ₁ : ℝ} (hδ : 0 ≤ δ) (hlo : 17 / 30 ≤ σ) (hσ₁ : σ₁ ≤ 59 / 100)
    (hhi : σ ≤ σ₁) (hgap : leftPowerExponent δ σ₁ ≤ 30 / 13 * (1 - σ₁)) :
    leftPowerExponent δ σ ≤ 30 / 13 * (1 - σ) := by
  have hlo₁ := hlo.trans hhi
  have hs : 0 < σ := by linarith only [hlo]
  have ht : 0 < σ₁ := by linarith only [hlo₁]
  have hsq :=
    pow_le_pow_left₀ (show 0 ≤ σ₁ - 1 / 2 by linarith only [hlo₁]) (sub_le_sub_right hσ₁ (1 / 2)) 2
  have hrec : 1 ≤ 1 / σ₁ := (le_div_iff₀ ht).mpr (by linarith only [hσ₁])
  have hδsmall : δ ≤ 1 / 50 := by
    unfold leftPowerExponent at hgap
    have hcharge := mul_le_mul_of_nonneg_left hrec hδ
    linarith only [hgap, hsq, hlo₁, hcharge]
  have hprod : δ ≤ σ * σ₁ := by
    have h₁ : (1 / 2 : ℝ) ≤ σ := by linarith only [hlo]
    have h₂ : (1 / 2 : ℝ) ≤ σ₁ := h₁.trans hhi
    have h₂₅ := mul_le_mul h₁ h₂ (by norm_num only : (0 : ℝ) ≤ 1 / 2) hs.le
    linarith only [hδsmall, h₂₅]
  have heq : 1 / σ - 1 / σ₁ = (σ₁ - σ) / (σ * σ₁) := by
    simpa only [one_mul, mul_one] using div_sub_div (1 : ℝ) (1 : ℝ) hs.ne' ht.ne'
  have hcost : δ * (1 / σ - 1 / σ₁) ≤ σ₁ - σ := by
    rw [heq, mul_div_left_comm]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hhi) ((div_le_one (mul_pos hs ht)).mpr hprod)
  have hmono :=
    mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ (30 / 13 : ℝ) - 1 - 2 * (σ + σ₁ - 1) by linarith only [hhi, hσ₁])
  unfold leftPowerExponent at hgap ⊢
  nlinarith only [hgap, hmono, hcost]

/-- Keep the actual conductor exponent on the full strip covered by the
narrow Jensen window at power height, for sufficiently large conductors. -/
theorem primitive_left_rectangle_raw {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            17 / 30 ≤ σ →
              σ ≤ 19 / 20 →
              0 ≤ t →
              t + 1 / 5 ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ →
              primitiveHeightZeros M j σ t ≤ ((j.val + 1 : ℕ) : ℝ) ^ leftPowerExponent δ σ := by
  have hd :=
    primitive_power_density_sharp (1 / 5) δ (17 / 30) 9 (1 / 1000000) hδ hδ₁ (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (fun σ hlo hhi ↦ by
        have h₁ :=
          pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
        norm_num only at h₁ ⊢
        linarith only [h₁])
      (fun σ hlo ↦ by
        have hd : 0 < 2 * σ - 1 := by linarith only [hlo]
        have h := (div_le_iff₀ hd).2 (by linarith only [hlo] : 1 ≤ 8 * (2 * σ - 1))
        linarith only [h])
  exact primitive_power_rectangle_of_count _ _ _ _ _ (by norm_num only) hd

/-- At conductor `d` sufficiently large, a rectangle of height `t` costs
`max 1 (t + 1/5) ^ (1/σ)` times the conductor contribution. The same
conductor cutoff works for every height with `t + 1/5 ≤ d`. -/
theorem primitive_left_height_actual :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            17 / 30 ≤ σ →
              σ ≤ 19 / 20 →
              0 ≤ t →
              t + 1 / 5 ≤ (j.val + 1 : ℕ) →
              primitiveHeightZeros M j σ t ≤
                (max 1 (t + 1 / 5)) ^ (1 / σ) *
                  ((j.val + 1 : ℕ) : ℝ) ^ (1 / 1000000 + (1 - 2 * (σ - 1 / 2) ^ 2)) := by
  classical
  have hd :=
    primitive_height_density_sharp (1 / 5) (17 / 30) 9 (1 / 1000000) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) le_rfl
      (fun σ hlo hhi ↦ by
        have h := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
        norm_num only at h ⊢
        linarith only [h])
      (fun σ hlo ↦ by
        have h :=
          (div_le_iff₀ (show 0 < 2 * σ - 1 by linarith only [hlo])).2
            (by linarith only [hlo] : 1 ≤ 8 * (2 * σ - 1))
        linarith only [h])
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hd
  refine ⟨Q, ?_⟩
  intro M j hj σ t hlo hhi ht hT
  let Z (χ : DirichletCharacter ℂ (j.val + 1)) : Finset ℂ :=
    if hχ : χ ≠ 1 then
      if χ.IsPrimitive then
        DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - t * Complex.I)
          ((1 : ℂ) + t * Complex.I)
      else ∅
    else ∅
  have hZ (χ) (ρ) (hρ : ρ ∈ Z χ) :
    χ.IsPrimitive ∧
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 5 ≤ max 1 (t + 1 / 5) ∧ χ.completedLFunction ρ = 0 := by
    dsimp only [Z] at hρ
    split_ifs at hρ with hχ hp
    · obtain ⟨hl, hr, hb, ha, hz⟩ :=
        (DirichletL.mem_completedZeroCountRegion_iff (hhi.trans (by norm_num only)) ht).mp hρ
      exact ⟨hp, hl, hr, (add_le_add (abs_le.mpr ⟨hb, ha⟩) le_rfl).trans (le_max_right _ _), hz⟩
    all_goals exact False.elim (Finset.notMem_empty _ hρ)
  refine
    le_trans ?_
      (hQ (j.val + 1) hj σ hlo hhi _ (le_max_left _ _)
        (max_le (Nat.one_le_cast.mpr (Nat.succ_pos _)) hT) Z hZ)
  unfold primitiveHeightZeros
  apply Finset.sum_le_sum
  intro χ _
  dsimp only [Z]
  split_ifs <;>
    simp only [DirichletL.completedZeroCount, DirichletL.completedMultiplicityCount,
      Finset.sum_empty, le_refl]

/-- A left-strip power-height rectangle fits the target exponent whenever
the exponent comparison holds at the right endpoint of the strip. -/
theorem primitive_left_rectangle_of_gap {δ σ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ₁ : σ₁ ≤ 59 / 100)
    (hgap : δ * (1 / σ₁) + 1 / 1000000 + (1 - 2 * (σ₁ - 1 / 2) ^ 2) ≤ 30 / 13 * (1 - σ₁)) :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            17 / 30 ≤ σ →
              σ ≤ σ₁ →
              0 ≤ t →
              t + 1 / 5 ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ →
              primitiveHeightZeros M j σ t ≤ ((j.val + 1 : ℕ) : ℝ) ^ (30 / 13 * (1 - σ)) := by
  obtain ⟨Q, hQ⟩ := primitive_left_rectangle_raw hδ hδ₁
  refine ⟨Q, fun M j hj σ t hlo hhi ht hheight ↦ ?_⟩
  apply (hQ M j hj σ t hlo (hhi.trans (hσ₁.trans (by norm_num only))) ht hheight).trans
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos _))
  apply left_power_exp_le_of_gap hδ.le hlo hσ₁ hhi hgap

/-- For sufficiently large conductor, the primitive rectangle count up to
`t + 1/5 ≤ q^(1/1000)` is bounded by `q^((30/13)(1-σ))` on `[17/30, 142513/250000]`.
A narrower Jensen window allows the balanced estimate to reach this left strip. -/
theorem primitive_power_rectangle_left :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            17 / 30 ≤ σ →
              σ ≤ 142513 / 250000 →
              0 ≤ t →
              t + 1 / 5 ≤ ((j.val + 1 : ℕ) : ℝ) ^ (1 / 1000 : ℝ) →
              primitiveHeightZeros M j σ t ≤ ((j.val + 1 : ℕ) : ℝ) ^ (30 / 13 * (1 - σ)) :=
  primitive_left_rectangle_of_gap (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- At every sufficiently large conductor, the full initial-strip rectangle retains
the exponent saving up to height q^(11/1400000) minus one quarter. -/
theorem primitive_power_rectangle_saving :
    ∃ Q : ℕ,
      ∀ (M : ℕ) (j : Fin M),
        Q ≤ j.val + 1 →
          ∀ σ t : ℝ,
            73 / 125 ≤ σ →
              σ ≤ 59 / 100 →
              0 ≤ t →
              t + 1 / 4 ≤ ((j.val + 1 : ℕ) : ℝ) ^ (11 / 1400000 : ℝ) →
              primitiveHeightZeros M j σ t ≤
                ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  obtain ⟨Q, hQ⟩ := primitive_power_rectangle_bound (11 / 1400000) (by norm_num only)
  refine ⟨Q, fun M j hj σ t hlo hhi ht hT => (hQ M j hj σ t hlo hhi ht hT).trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos _))
  linarith only [mixed_initial_exponent_gap hhi]

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
