/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCKernelIntegral
public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCCofactor
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import PseudoPrime.LLS.DecimalLogBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Appendix C prime sum and its Abel lower bound -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite twisted Mangoldt sum of Appendix C, where the shift
`S = log X + 219/200` determines the support and `χ` is the real twist. -/
@[expose]
noncomputable def pairPrimeSum (X : ℝ) (χ : ℕ → ℝ) : ℝ :=
  let S := Real.log X + 219 / 200
  ∑ n ∈ Finset.Ioc 1 ⌊Real.exp S⌋₊, χ n * pairPrimeWeight S n * ArithmeticFunction.vonMangoldt n

private theorem pair_abel_interval {S a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, pairPrimeWeight S n * ArithmeticFunction.vonMangoldt n) -
        (∫ t : ℝ in a..b, pairPrimeWeight S t) =
      (Chebyshev.psi b - b) * pairPrimeWeight S b - (Chebyshev.psi a - a) * pairPrimeWeight S a -
        ∫ t : ℝ in a..b, (Chebyshev.psi t - t) * deriv (pairPrimeWeight S) t := by
  let f := pairPrimeWeight S
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (pair_prime_weight_deriv (S := S) (ha.trans_le ht.1)).differentiableAt
  have hc : ContinuousOn (deriv f) (Set.Icc a b) :=
    pair_prime_weight_deriv_cont.mono (fun _ h ↦ ha.trans_le h.1)
  have hcu : ContinuousOn (deriv f) (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
  have hp :=
    (Chebyshev.psi_mono.intervalIntegrable (μ := MeasureTheory.volume)).mul_continuousOn hcu
  have ht : IntervalIntegrable (fun t : ℝ ↦ t * deriv f t) MeasureTheory.volume a b :=
    (continuous_id.continuousOn.mul hcu).intervalIntegrable
  have hAbel :=
    sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt ha.le hab hd hc.integrableOn_Icc
  simp only [← Chebyshev.psi_eq_sum_Icc, ← intervalIntegral.integral_of_le hab] at hAbel
  have hFTC :=
    intervalIntegral.integral_deriv_mul_eq_sub (u := fun t : ℝ ↦ t) (u' := fun _ ↦ (1 : ℝ)) (v := f)
      (v' := deriv f) (fun t _ ↦ hasDerivAt_id t)
      (fun t ht ↦ (hd t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
      intervalIntegrable_const hcu.intervalIntegrable
  simp only [one_mul, intervalIntegral.integral_add hf ht] at hFTC
  have he :
    (∫ t in a..b, (Chebyshev.psi t - t) * deriv f t) =
      (∫ t in a..b, deriv f t * Chebyshev.psi t) - ∫ t in a..b, t * deriv f t := by
    simp only [sub_mul, intervalIntegral.integral_sub hp ht]
    rw [show (fun t ↦ Chebyshev.psi t * deriv f t) = fun t ↦ deriv f t * Chebyshev.psi t from
        funext fun _ ↦ mul_comm _ _]
  change
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * ArithmeticFunction.vonMangoldt n) - (∫ t in a..b, f t) =
      (Chebyshev.psi b - b) * f b - (Chebyshev.psi a - a) * f a -
        ∫ t in a..b, (Chebyshev.psi t - t) * deriv f t
  rw [he, hAbel]
  nlinarith only [hFTC]

private theorem pair_abel_integral_error {S a b E : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ t ∈ Set.Icc a b, |Chebyshev.psi t - t| ≤ E * Real.sqrt t) →
      |∫ t : ℝ in a..b, (Chebyshev.psi t - t) * deriv (pairPrimeWeight S) t| ≤
        E * (∫ t : ℝ in a..b, Real.sqrt t * |deriv (pairPrimeWeight S) t|) := by
  intro herr
  have hd : ContinuousOn (deriv (pairPrimeWeight S)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact pair_prime_weight_deriv_cont.mono (fun _ h ↦ ha.trans_le h.1)
  have hp := (Chebyshev.psi_mono.intervalIntegrable (μ := MeasureTheory.volume)).mul_continuousOn hd
  have ht :
    IntervalIntegrable (fun t : ℝ ↦ t * deriv (pairPrimeWeight S) t) MeasureTheory.volume a b :=
    (continuous_id.continuousOn.mul hd).intervalIntegrable
  have he :
    IntervalIntegrable (fun t ↦ (Chebyshev.psi t - t) * deriv (pairPrimeWeight S) t)
      MeasureTheory.volume a b := by
    simpa only [sub_mul] using hp.sub ht
  have hc :=
    (Real.continuous_sqrt.continuousOn.mul hd.abs).intervalIntegrable (μ := MeasureTheory.volume)
  calc
    _ ≤ ∫ t in a..b, |(Chebyshev.psi t - t) * deriv (pairPrimeWeight S) t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦
          (Chebyshev.psi t - t) * deriv (pairPrimeWeight S) t) (μ := MeasureTheory.volume) hab
    _ ≤ ∫ t in a..b, E * (Real.sqrt t * |deriv (pairPrimeWeight S) t|) := by
      refine intervalIntegral.integral_mono_on hab he.abs (hc.const_mul E) fun t ht ↦ ?_
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (herr t ht) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul _ _

private theorem pair_twist_comparison {X : ℝ} (hX : 1 ≤ X) (χ : ℕ → ℝ) (hχ : ∀ n, -1 ≤ χ n)
    (hχsmall : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → χ n = 1) :
    let S := Real.log X + 219 / 200
    (∑ n ∈ Finset.Ioc 1 ⌊X⌋₊, pairPrimeWeight S n * ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Real.exp S⌋₊,
          pairPrimeWeight S n * ArithmeticFunction.vonMangoldt n) ≤
      pairPrimeSum X χ := by
  let S := Real.log X + 219 / 200
  let B := Real.exp S
  let f (n : ℕ) := pairPrimeWeight S n * ArithmeticFunction.vonMangoldt n
  have hpos : 0 < X := zero_lt_one.trans_le hX
  have hXB : X ≤ B := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num only))
  have hb : 1 ≤ B := hX.trans hXB
  have hm : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (zero_le_one.trans hX)).mpr (by exact_mod_cast hX)
  change (∑ n ∈ Finset.Ioc 1 ⌊X⌋₊, f n) - (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊B⌋₊, f n) ≤ _
  have hs :
    (∑ n ∈ Finset.Ioc 1 ⌊B⌋₊, (if (n : ℝ) ≤ X then 1 else -1) * f n) =
      (∑ n ∈ Finset.Ioc 1 ⌊X⌋₊, f n) - (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊B⌋₊, f n) := by
    rw [← Finset.sum_Ioc_consecutive _ hm (Nat.floor_mono hXB), sub_eq_add_neg, ←
      Finset.sum_neg_distrib]
    congr 1
    · exact
        Finset.sum_congr rfl fun n hn ↦ by
          rw [ite_eq_left ((Nat.le_floor_iff hpos.le).mp (Finset.mem_Ioc.mp hn).2), one_mul]
    · exact
        Finset.sum_congr rfl fun n hn ↦ by
          rw [ite_eq_right
              (fun hnX ↦ (Finset.mem_Ioc.mp hn).1.not_ge ((Nat.le_floor_iff hpos.le).mpr hnX)),
            neg_one_mul]
  rw [← hs, pairPrimeSum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (Finset.mem_Ioc.mp hn).1)
  have hnB := (Nat.le_floor_iff (zero_le_one.trans hb)).mp (Finset.mem_Ioc.mp hn).2
  unfold f
  rw [← mul_assoc]
  exact
    mul_le_mul_of_nonneg_right
      (pair_prime_signed_weight_le hpos hnpos (hχ n) (hχsmall n (Finset.mem_Ioc.mp hn).1.le) hnB)
      ArithmeticFunction.vonMangoldt_nonneg

/-- Given a uniform Chebyshev error `E √t` on the support above one,
the signed main integral bounds the twisted Mangoldt sum up to the
certified variation and the residual boundary term at one. -/
theorem pair_prime_sum_integral_lower {X E : ℝ} (hX : 1 ≤ X) (hE : 0 ≤ E) (χ : ℕ → ℝ)
    (hχ : ∀ n, -1 ≤ χ n) (hχsmall : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → χ n = 1)
    (herr :
      ∀ t ∈ Set.Icc 1 (Real.exp (Real.log X + 219 / 200)),
        |Chebyshev.psi t - t| ≤ E * Real.sqrt t) :
    let S := Real.log X + 219 / 200
    (∫ t : ℝ in 1..X, pairPrimeWeight S t) - (∫ t : ℝ in X..Real.exp S, pairPrimeWeight S t) -
        (273000 * E + |pairPrimeWeight S 1|) ≤
      pairPrimeSum X χ := by
  let S := Real.log X + 219 / 200
  let B := Real.exp S
  let f := pairPrimeWeight S
  let e (t : ℝ) := (Chebyshev.psi t - t) * deriv f t
  let w (t : ℝ) := Real.sqrt t * |deriv f t|
  have hpos : 0 < X := zero_lt_one.trans_le hX
  have hXB : X ≤ B := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num only))
  have hleft := pair_abel_interval (S := S) zero_lt_one hX
  have hright := pair_abel_interval (S := S) hpos hXB
  simp only [Nat.floor_one, Chebyshev.psi_one, zero_sub, neg_one_mul] at hleft
  rw [pair_prime_weight_exp, mul_zero, zero_sub] at hright
  have he₁ :=
    pair_abel_integral_error (S := S) (E := E) zero_lt_one hX
      (fun t ht ↦ herr t ⟨ht.1, ht.2.trans hXB⟩)
  have he₂ :=
    pair_abel_integral_error (S := S) (E := E) hpos hXB (fun t ht ↦ herr t ⟨hX.trans ht.1, ht.2⟩)
  have hx' : -(E * |pairKernelDensity (219 / 200)|) ≤ (Chebyshev.psi X - X) * f X := by
    have h := mul_le_mul_of_nonneg_right (herr X ⟨hX, hXB⟩) (abs_nonneg (f X))
    rw [mul_assoc, pair_prime_weight_at_switch hpos, ← abs_mul] at h
    exact (abs_le.mp h).1
  have hc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable w MeasureTheory.volume a b := by
    have hd : ContinuousOn (deriv f) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact pair_prime_weight_deriv_cont.mono (fun _ ht ↦ ha.trans_le ht.1)
    exact (Real.continuous_sqrt.continuousOn.mul hd.abs).intervalIntegrable
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals (hc 1 X zero_lt_one hX) (hc X B hpos hXB)
  have hv := (pair_prime_weight_variation (S := S) zero_lt_one (hX.trans hXB) le_rfl).le
  change (∫ t in (1 : ℝ)..B, w t) + 2 * |pairKernelDensity (219 / 200)| ≤ 273000 at hv
  rw [← hadd] at hv
  have hbudget := mul_le_mul_of_nonneg_left hv hE
  have hl := pair_twist_comparison hX χ hχ hχsmall
  dsimp only at hl ⊢
  change _ - _ = _ - (∫ t in (1 : ℝ)..X, e t) at hleft
  change _ - _ = _ - (∫ t in X..B, e t) at hright
  change |∫ t in (1 : ℝ)..X, e t| ≤ E * ∫ t in (1 : ℝ)..X, w t at he₁
  change |∫ t in X..B, e t| ≤ E * ∫ t in X..B, w t at he₂
  nlinarith only [hleft, hright, (abs_le.mp he₁).2, (abs_le.mp he₂).1, hx', hbudget,
    neg_abs_le (f 1), hl]

private noncomputable def pairMainIntegrand (v : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v

private theorem pair_prime_weight_integral {S a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t : ℝ in a..b, pairPrimeWeight S t) =
      Real.exp (S / 2) * ∫ v : ℝ in S - Real.log b..S - Real.log a, pairMainIntegrand v := by
  let g (u : ℝ) := Real.exp (S / 2) * pairMainIntegrand (S - u)
  have hc : Continuous g := by
    unfold g pairMainIntegrand pairKernelDensity
    fun_prop
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  have hsub : (∫ t : ℝ in a..b, g (Real.log t) * t⁻¹) = ∫ u : ℝ in Real.log a..Real.log b, g u :=
    intervalIntegral.integral_comp_mul_deriv (fun t ht ↦ Real.hasDerivAt_log (hpos t ht).ne')
      (fun t ht ↦ (continuousAt_inv₀ (hpos t ht).ne').continuousWithinAt) hc
  rw [← intervalIntegral.integral_comp_sub_left, ← intervalIntegral.integral_const_mul]
  change _ = ∫ u : ℝ in Real.log a..Real.log b, g u
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hp := hpos t ht
  unfold g pairMainIntegrand pairPrimeWeight
  rw [← mul_assoc (Real.exp (S / 2)), ← Real.exp_add,
    show S / 2 + -(1 / 2 : ℝ) * (S - Real.log t) = Real.log t * (1 / 2) by ring, ←
    Real.rpow_def_of_pos hp, mul_right_comm, ← Real.rpow_neg_one t, ← Real.rpow_add hp,
    show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num only]

private theorem pair_main_tail_bound {S : ℝ} (hS : 0 ≤ S) :
    |Real.exp (S / 2) * ∫ v in Set.Ioi S, pairMainIntegrand v| ≤ 2 * (pairKernelMass : ℝ) := by
  have hi := pair_weighted_density_integrable.mono_set (Set.Ioi_subset_Ioi hS)
  have hd (v : ℝ) : Real.exp (-(1 / 2 : ℝ) * v) ≥ 0 := (Real.exp_pos _).le
  have he :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦ (pairKernelMass : ℝ) * Real.exp (-(1 / 2 : ℝ) * v))
      (Set.Ioi S) := by
    have hm :=
      (Analysis.exponential_moment_integrable (by norm_num only : (0 : ℝ) < 1 / 2) 0).mono_set
        (Set.Ioi_subset_Ioi hS)
    simp only [pow_zero, one_mul] at hm
    exact hm.const_mul _
  have hnorm :
    |∫ v in Set.Ioi S, pairMainIntegrand v| ≤
      ∫ v in Set.Ioi S, (pairKernelMass : ℝ) * Real.exp (-(1 / 2 : ℝ) * v) := by
    refine
      (by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm (μ :=
                MeasureTheory.volume.restrict (Set.Ioi S)) pairMainIntegrand :
            |∫ v in Set.Ioi S, pairMainIntegrand v| ≤ ∫ v in Set.Ioi S, |pairMainIntegrand v|).trans
        ?_
    apply MeasureTheory.setIntegral_mono_on hi.abs he measurableSet_Ioi
    intro v hv
    rw [abs_mul, abs_of_nonneg (hd v), mul_comm (pairKernelMass : ℝ)]
    exact mul_le_mul_of_nonneg_left (pair_kernel_density_abs_le (hS.trans hv.le)) (hd v)
  have heval := Analysis.exponential_moment_tail (by norm_num only : (0 : ℝ) < 1 / 2) hS 0
  simp only [pow_zero, one_mul, Analysis.logPowerTailPoly] at heval
  rw [MeasureTheory.integral_const_mul, heval] at hnorm
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans_eq ?_
  calc
    _ = Real.exp (S / 2 + -(1 / 2 : ℝ) * S) * (pairKernelMass : ℝ) * 2 := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [show S / 2 + -(1 / 2 : ℝ) * S = 0 by ring, Real.exp_zero, one_mul, mul_comm]

private theorem pair_prime_main_lower {X : ℝ} (hX : 1 ≤ X) :
    let S := Real.log X + 219 / 200
    (pairKernelMass : ℝ) * pairKernelConstant * √X - 2 * (pairKernelMass : ℝ) ≤
      (∫ t : ℝ in 1..X, pairPrimeWeight S t) - ∫ t : ℝ in X..Real.exp S, pairPrimeWeight S t := by
  let S := Real.log X + 219 / 200
  let T : ℝ := 219 / 200
  have hpos : 0 < X := zero_lt_one.trans_le hX
  have hT : 0 ≤ T := by norm_num only [T]
  have hTS : T ≤ S := le_add_of_nonneg_left (Real.log_nonneg hX)
  have hXB : X ≤ Real.exp S := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right hT)
  dsimp only
  rw [pair_prime_weight_integral zero_lt_one hX, pair_prime_weight_integral hpos hXB]
  change
    _ ≤
      Real.exp (S / 2) * (∫ v in S - Real.log X..S - Real.log 1, pairMainIntegrand v) -
        Real.exp (S / 2) * ∫ v in S - Real.log (Real.exp S)..S - Real.log X, pairMainIntegrand v
  rw [Real.log_one, Real.log_exp, sub_zero, sub_self,
    show S - Real.log X = T from add_sub_cancel_left _ _]
  have hi : MeasureTheory.IntegrableOn pairMainIntegrand (Set.Ioi (0 : ℝ)) :=
    pair_weighted_density_integrable
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi hT)) hTS, ←
    intervalIntegral.integral_Ioi_sub_Ioi hi hT]
  have hmain := pair_kernel_signed_moment
  change
    (pairKernelMass : ℝ) * pairKernelConstant =
      Real.exp (219 / 400) *
        (2 * (∫ v in Set.Ioi T, pairMainIntegrand v) -
          ∫ v in Set.Ioi (0 : ℝ), pairMainIntegrand v) at hmain
  rw [← show T / 2 = 219 / 400 by norm_num only [T]] at hmain
  have hscale : Real.exp (S / 2) = √X * Real.exp (T / 2) := by
    rw [show S / 2 = Real.log X * (1 / 2) + T / 2 by
        dsimp only [S, T]; ring,
      Real.exp_add, ← Real.rpow_def_of_pos hpos, Real.sqrt_eq_rpow]
  have h := (abs_le.mp (pair_main_tail_bound (hT.trans hTS))).2
  calc
    _ ≤
        (pairKernelMass : ℝ) * pairKernelConstant * √X -
          Real.exp (S / 2) * (∫ v in Set.Ioi S, pairMainIntegrand v) :=
      sub_le_sub_left h _
    _ = _ := by
      rw [hmain, hscale]; ring

/-- Given a square-root Chebyshev bound on the support, the finite
twisted Mangoldt sum is at least the certified main term minus the
variation cost and the explicit cost of starting at one. -/
theorem pair_prime_sum_lower {X E : ℝ} (hX : 1 ≤ X) (hE : 1 ≤ E) (χ : ℕ → ℝ) (hχ : ∀ n, -1 ≤ χ n)
    (hχsmall : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → χ n = 1)
    (herr :
      ∀ t ∈ Set.Icc 1 (Real.exp (Real.log X + 219 / 200)),
        |Chebyshev.psi t - t| ≤ E * Real.sqrt t) :
    (pairKernelMass : ℝ) * pairKernelConstant * √X - 273006 * E ≤ pairPrimeSum X χ := by
  have h₁ := pair_prime_sum_integral_lower hX (zero_le_one.trans hE) χ hχ hχsmall herr
  have h₂ := pair_prime_main_lower hX
  dsimp only at h₁ h₂
  have h₃ : |pairPrimeWeight (Real.log X + 219 / 200) 1| ≤ (pairKernelMass : ℝ) := by
    rw [pairPrimeWeight, Real.one_rpow, Real.log_one, one_mul, sub_zero]
    exact pair_kernel_density_abs_le (add_nonneg (Real.log_nonneg hX) (by norm_num only))
  have hq : pairKernelMass ≤ (2 : ℚ) := by decide +kernel
  have hr : (pairKernelMass : ℝ) ≤ 2 := (Rat.cast_le (K := ℝ)).mpr hq
  linarith only [h₁, h₂, h₃, hr, hE]

private theorem pair_psi_error_budget {S : ℝ} (hS : 82 ≤ S) :
    (100 : ℝ) ≤ S ^ 2 / (8 * Real.pi) := by
  rw [le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)]
  have h := mul_nonneg (sub_nonneg.mpr hS) (show 0 ≤ S + 82 by linarith only [hS])
  nlinarith only [Real.pi_lt_four, h]

private theorem pair_psi_error_of_rh (hRH : RiemannHypothesis) {S t : ℝ} (hS : 82 ≤ S) (ht : 1 ≤ t)
    (htS : t ≤ Real.exp S) : |Chebyshev.psi t - t| ≤ (S ^ 2 / (8 * Real.pi)) * √t := by
  have htp : 0 < t := zero_lt_one.trans_le ht
  by_cases hb : 101 ≤ t
  · have h := AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH hRH hb
    have hlog := Real.log_le_log htp htS
    rw [Real.log_exp] at hlog
    have he : Real.exp 1 ≤ t :=
      Real.exp_one_lt_d9.le.trans ((by norm_num only : (2.7182818286 : ℝ) ≤ 101).trans hb)
    have hloglog : 0 ≤ Real.log (Real.log t) := Real.log_nonneg ((Real.le_log_iff_exp_le htp).2 he)
    have hlog0 := Real.log_nonneg ht
    have hn : Real.log t * (Real.log t - Real.log (Real.log t)) ≤ S ^ 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_self _ hloglog) hlog0).trans
        (by simpa only [pow_two] using mul_le_mul hlog hlog hlog0 (hlog0.trans hlog))
    exact
      (div_le_iff₀ (Real.sqrt_pos.2 htp)).mp
        (h.trans (div_le_div_of_nonneg_right hn (mul_nonneg (by norm_num only) Real.pi_pos.le)))
  · have hsmall := le_of_not_ge hb
    have hψ := Chebyshev.psi_le_const_mul_self htp.le
    have h4 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)
    have h7 := mul_le_mul_of_nonneg_right (show Real.log 4 + 4 ≤ 7 by linarith only [h4]) htp.le
    have herr : |Chebyshev.psi t - t| ≤ 6 * t := by
      rw [abs_le]
      constructor
      · linarith only [Chebyshev.psi_nonneg t, htp]
      · linarith only [hψ.trans h7]
    have hs : √t ≤ 11 := (Real.sqrt_le_left (by norm_num only)).2 (hsmall.trans (by norm_num only))
    have hprod := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg t)
    rw [← pow_two, Real.sq_sqrt htp.le] at hprod
    have hcoef : (66 : ℝ) ≤ S ^ 2 / (8 * Real.pi) :=
      (by norm_num only : (66 : ℝ) ≤ 100).trans (pair_psi_error_budget hS)
    exact
      herr.trans
        ((by linarith only [hprod] : 6 * t ≤ 66 * √t).trans
          (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg t)))

/-- Under RH the Appendix C lower estimate holds for the twisted prime
sum. The Lee–Nosal bound for arguments at least 101 and the elementary
bound below 101 together supply the required Chebyshev error. -/
theorem pair_prime_sum_lower_of_rh (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 ≤ X)
    (hS : 82 ≤ Real.log X + 219 / 200) (χ : ℕ → ℝ) (hχ : ∀ n, -1 ≤ χ n)
    (hχsmall : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → χ n = 1) :
    let S := Real.log X + 219 / 200
    (pairKernelMass : ℝ) * pairKernelConstant * √X - 6000000000 * (S ^ 2 / (8 * Real.pi)) ≤
      pairPrimeSum X χ := by
  let S := Real.log X + 219 / 200
  let E := S ^ 2 / (8 * Real.pi)
  have hE : 1 ≤ E := (by norm_num only : (1 : ℝ) ≤ 100).trans (pair_psi_error_budget hS)
  have h₁ :=
    pair_prime_sum_lower hX hE χ hχ hχsmall (fun _ ht ↦ pair_psi_error_of_rh hRH hS ht.1 ht.2)
  have h₂ : (273006 : ℝ) * E ≤ 6000000000 * E :=
    mul_le_mul_of_nonneg_right (by norm_num only) (zero_le_one.trans hE)
  exact (sub_le_sub_left h₂ _).trans h₁

private theorem pair_cutoff_height {c L : ℝ} (hc : 1 / 4 ≤ c) (hL : (10 : ℝ) ^ 18 ≤ L) :
    1 ≤ c * L ^ 2 ∧ 82 ≤ Real.log (c * L ^ 2) + 219 / 200 := by
  have hbase : ((10 : ℝ) ^ 18 / 2) ^ 2 ≤ c * L ^ 2 := by
    calc
      _ = (1 / 4 : ℝ) * ((10 : ℝ) ^ 18) ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * L ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL 2) (by norm_num only)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg L)
  refine ⟨(by norm_num only : (1 : ℝ) ≤ ((10 : ℝ) ^ 18 / 2) ^ 2).trans hbase, ?_⟩
  have hlog := Real.log_le_log (by norm_num only : (0 : ℝ) < ((10 : ℝ) ^ 18 / 2) ^ 2) hbase
  rw [Real.log_pow, Real.log_div (by norm_num only) (by norm_num only), Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog, LLS.log_ten_gt_twenty_three_tenths, Real.log_two_lt_d9]

/-- At the four Appendix C scales the direct conductor correction is
below 100 whenever the logarithmic conductor is at most `L`. -/
theorem pair_cutoff_conductor_correction {c L d : ℝ} (hc : 1 / 4 ≤ c) (hL : (10 : ℝ) ^ 18 ≤ L)
    (hdL : d ≤ L) : d * |pairKernelDensity (Real.log (c * L ^ 2) + 219 / 200)| < 100 := by
  obtain ⟨hX, hS⟩ := pair_cutoff_height hc hL
  have hXp := zero_lt_one.trans_le hX
  have hsq : (L / 2) ^ 2 ≤ c * L ^ 2 := by
    rw [show (L / 2) ^ 2 = (1 / 4 : ℝ) * L ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg L)
  have hroot := Real.le_sqrt_of_sq_le hsq
  apply pair_conductor_correction hS
  rw [add_sub_cancel_right, show Real.log (c * L ^ 2) / 2 = Real.log (c * L ^ 2) * (1 / 2) by ring,
    ← Real.rpow_def_of_pos hXp, ← Real.sqrt_eq_rpow]
  linarith only [hdL, hroot]

/-- Under RH, the four cofactor conclusions follow from the upper bound
on the single-pair Mangoldt sum and the character values through the
cutoff. The lower estimate is supplied by the certified Abel argument. -/
theorem pair_cofactor_of_prime_upper (hRH : RiemannHypothesis) {n p q r : ℕ} (hn : n = p * q * r)
    (hp : 1 < p) (hpq : p < q) (hqr : q < r) (hr : r.Prime) (hdiv : r - 1 ∣ n - 1)
    (hL : (10 : ℝ) ^ 18 ≤ Real.log n) (i : Fin 4) (χ : ℕ → ℝ) (hχ : ∀ m, -1 ≤ χ m)
    (hχsmall :
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ ((pairCounterexampleCutoff i).1 : ℝ) * (Real.log n) ^ 2 → χ m = 1)
    (hupper :
      pairPrimeSum (((pairCounterexampleCutoff i).1 : ℝ) * (Real.log n) ^ 2) χ ≤
        (pairKernelMass : ℝ) * Real.log ((p : ℝ) * q) + 50000000000) :
    (n : ℝ) ^ ((pairCounterexampleCutoff i).2 : ℝ) < (((p * q - 1) / (r - 1) : ℕ) : ℝ) := by
  have ⟨hX, hS⟩ := pair_cutoff_height (pair_cutoff_ge_quarter i) hL
  have hlower := pair_prime_sum_lower_of_rh hRH hX hS χ hχ hχsmall
  apply pair_cofactor_cutoff hn hp hpq hqr hr hdiv hL i
  dsimp only at hlower ⊢
  rw [pairKernelError, mul_div_assoc]
  linarith only [hlower, hupper]

end PseudoPrime.PrimeTestBounds.MillerRabin
