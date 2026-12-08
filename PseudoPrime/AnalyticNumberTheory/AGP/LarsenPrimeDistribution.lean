/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenDistribution
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Unweighted prime counts in Larsen's progression distribution -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Count a prime in the residue class by weight one and all other integers by zero. -/
private noncomputable def countWeight (q a p : ℕ) : ℝ :=
  if p.Prime ∧ p % q = a % q then 1 else 0

/-- Give a prime in the residue class its logarithmic weight, and all other integers zero. -/
private noncomputable def thetaWeight (q a p : ℕ) : ℝ :=
  if p.Prime ∧ p % q = a % q then Real.log (p : ℝ) else 0

/-- The kernel `1 / (t * (log t)^2)` used in prime-count partial summation.
On the integration domain `t ≥ 2` it is positive and is the negative derivative of `1/log t`. -/
@[expose] public noncomputable def logKernel (t : ℝ) : ℝ :=
  1 / (t * Real.log t ^ 2)

/-- Express the real cast of the prime count as a sum of indicator weights. -/
private theorem prime_count_eq_sum (y : ℝ) (q a : ℕ) :
    (primeCountInProgression ⌊y⌋₊ q a : ℝ) =
      ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊, countWeight q a p := by
  rw [primeCountInProgression]
  have h : ((Finset.range (⌊y⌋₊ + 1)).filter (fun p ↦ p.Prime ∧ p % q = a % q)) =
      (Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % q = a % q) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun hp ↦ ⟨⟨hp.2.1.pos, Nat.le_of_lt_succ hp.1⟩, hp.2⟩,
      fun hp ↦ ⟨Nat.lt_succ_of_le hp.1.2, hp.2⟩⟩
  rw [h, Finset.card_filter]
  simp only [countWeight, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Express the progression theta sum as the inclusive coefficient prefix for Abel summation. -/
private theorem theta_eq_weight_prefix (t : ℝ) (q a : ℕ) :
    thetaInProgressionReal t q a = ∑ p ∈ Finset.Icc 0 ⌊t⌋₊, thetaWeight q a p := by
  rw [thetaInProgressionReal, Finset.filter_filter]
  have h : (Finset.Ioc 0 ⌊t⌋₊).filter (fun p ↦ p % q = a % q ∧ p.Prime) =
      (Finset.Icc 0 ⌊t⌋₊).filter (fun p ↦ p.Prime ∧ p % q = a % q) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun hp ↦ ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2.2, hp.2.1⟩,
      fun hp ↦ ⟨⟨hp.2.1.pos, hp.1.2⟩, hp.2.2, hp.2.1⟩⟩
  rw [h, Finset.sum_filter]
  rfl

/-- The derivative of the reciprocal logarithm at `t > 1` is the negative kernel. -/
private theorem hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-logKernel t) t := by
  have h := (Real.hasDerivAt_log (zero_lt_one.trans ht).ne').inv (Real.log_pos ht).ne'
  convert h using 1
  rw [logKernel, div_eq_mul_inv, one_mul, mul_inv_rev]
  ring

/-- The kernel is continuous on a closed interval whose lower endpoint is at least two. -/
private theorem continuousOn_log_kernel {u v : ℝ} (hu : 2 ≤ u) :
    ContinuousOn logKernel (Set.Icc u v) := by
  have hlog : ContinuousOn Real.log (Set.Icc u v) :=
    Real.continuousOn_log.mono fun t ht ↦ show t ≠ 0 from
      ((by norm_num only : (0 : ℝ) < 2).trans_le (hu.trans ht.1)).ne'
  exact continuousOn_const.div (continuousOn_id.mul (hlog.pow 2)) fun t ht ↦
    mul_ne_zero ((by norm_num only : (0 : ℝ) < 2).trans_le (hu.trans ht.1)).ne'
      (pow_ne_zero _ (Real.log_pos ((by norm_num only : (1 : ℝ) < 2).trans_le (hu.trans ht.1))).ne')

/-- The reciprocal logarithm is continuous on a closed interval above one. -/
private theorem continuousOn_inv_log {u v : ℝ} (hu : 2 ≤ u) :
    ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Set.Icc u v) := by
  apply ContinuousOn.inv₀
  · exact Real.continuousOn_log.mono fun t ht ↦ show t ≠ 0 from
      ((by norm_num only : (0 : ℝ) < 2).trans_le (hu.trans ht.1)).ne'
  · exact fun t ht ↦
      (Real.log_pos ((by norm_num only : (1 : ℝ) < 2).trans_le (hu.trans ht.1))).ne'

/-- The kernel is nonnegative on nonnegative real arguments. -/
private theorem log_kernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ logKernel t :=
  one_div_nonneg.mpr (mul_nonneg ht (sq_nonneg _))

/-- The kernel is integrable on each ordered interval with lower endpoint at least two. -/
private theorem log_kernel_integrable {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable logKernel MeasureTheory.volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le huv]
  exact continuousOn_log_kernel hu

/-- Multiplying the finite theta prefix by the kernel preserves interval integrability. -/
private theorem theta_kernel_integrable {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) (q a : ℕ) :
    IntervalIntegrable (fun t ↦ logKernel t * thetaInProgressionReal t q a)
      MeasureTheory.volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
  simp only [theta_eq_weight_prefix]
  exact integrableOn_mul_sum_Icc (thetaWeight q a) ((by norm_num only : (0 : ℝ) ≤ 2).trans hu)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp (log_kernel_integrable hu huv))

/-- Apply Abel summation with reciprocal logarithmic weight to count primes in `(u,v]`. -/
private theorem count_abel {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) (q a : ℕ) :
    (primeCountInProgression ⌊v⌋₊ q a : ℝ) - (primeCountInProgression ⌊u⌋₊ q a : ℝ) =
      (Real.log v)⁻¹ * thetaInProgressionReal v q a -
        (Real.log u)⁻¹ * thetaInProgressionReal u q a +
          ∫ t in u..v, logKernel t * thetaInProgressionReal t q a := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc u v) :
      HasDerivAt (fun x : ℝ ↦ (Real.log x)⁻¹) (-logKernel t) t :=
    hasDerivAt_inv_log ((by norm_num only : (1 : ℝ) < 2).trans_le (hu.trans ht.1))
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp
    (log_kernel_integrable hu huv).neg).congr_fun
      (fun t ht ↦ (hd t ht).deriv.symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul (thetaWeight q a)
    ((by norm_num only : (0 : ℝ) ≤ 2).trans hu) huv (fun t ht ↦ (hd t ht).differentiableAt) hi
  rw [← intervalIntegral.integral_of_le huv] at h
  simp only [← theta_eq_weight_prefix] at h
  have he : (∫ t in u..v, deriv (fun x : ℝ ↦ (Real.log x)⁻¹) t * thetaInProgressionReal t q a) =
      -(∫ t in u..v, logKernel t * thetaInProgressionReal t q a) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv (fun x : ℝ ↦ (Real.log x)⁻¹) t * thetaInProgressionReal t q a =
      -(logKernel t * thetaInProgressionReal t q a)
    rw [(hd t (Set.uIcc_of_le huv ▸ ht)).deriv, neg_mul]
  rw [he, sub_neg_eq_add] at h
  rw [← h, prime_count_eq_sum, prime_count_eq_sum, ← Finset.sum_Ioc_consecutive
    (countWeight q a) (Nat.zero_le _) (Nat.floor_le_floor huv), add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime ∧ p % q = a % q
  · simp only [countWeight, thetaWeight, ite_eq_left hp, inv_mul_cancel₀
      (Real.log_pos (Nat.one_lt_cast.mpr hp.1.one_lt)).ne']
  · simp only [countWeight, thetaWeight, ite_eq_right hp, mul_zero]

/-- Integrate the reciprocal logarithm by parts, using the same kernel as in the count. -/
private theorem log_integral_abel {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (∫ t in u..v, (Real.log t)⁻¹) =
      (Real.log v)⁻¹ * v - (Real.log u)⁻¹ * u + ∫ t in u..v, logKernel t * t := by
  have hf : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact continuousOn_inv_log hu
  have hg : IntervalIntegrable (fun t : ℝ ↦ logKernel t * t) MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact (continuousOn_log_kernel hu).mul continuousOn_id
  have h : (∫ t in u..v, (Real.log t)⁻¹ - logKernel t * t) =
      (Real.log v)⁻¹ * v - (Real.log u)⁻¹ * u := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hf.sub hg)
    intro t ht
    have ht' : t ∈ Set.Icc u v := Set.uIcc_of_le huv ▸ ht
    convert (hasDerivAt_inv_log ((by norm_num only : (1 : ℝ) < 2).trans_le
      (hu.trans ht'.1))).mul (hasDerivAt_id t) using 1
    · rfl
    · change (Real.log t)⁻¹ - logKernel t * t = -logKernel t * t + (Real.log t)⁻¹ * 1
      ring
  rw [intervalIntegral.integral_sub hf hg] at h
  exact sub_eq_iff_eq_add.mp h

/-- The centered theta error multiplied by the kernel is integrable on the count interval. -/
private theorem kernel_error_integrable {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) (q a : ℕ) :
    IntervalIntegrable (fun t ↦ logKernel t *
      (thetaInProgressionReal t q a - t / (q.totient : ℝ))) MeasureTheory.volume u v := by
  simp only [mul_sub]
  apply (theta_kernel_integrable hu huv q a).sub
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le huv]
  exact (continuousOn_log_kernel hu).mul (continuousOn_id.div_const _)

/-- Express the unweighted error of a prime count in `(u,v]` for `2 ≤ u ≤ v`.
Subtract the logarithmic integral divided by the totient. The centered theta errors
at the endpoints and their kernel integral give the exact result. -/
public theorem prime_count_interval_error_eq {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) (q a : ℕ) :
    (primeCountInProgression ⌊v⌋₊ q a : ℝ) - (primeCountInProgression ⌊u⌋₊ q a : ℝ) -
      (∫ t in u..v, (Real.log t)⁻¹) / (q.totient : ℝ) =
      (Real.log v)⁻¹ * (thetaInProgressionReal v q a - v / (q.totient : ℝ)) -
        (Real.log u)⁻¹ * (thetaInProgressionReal u q a - u / (q.totient : ℝ)) +
          ∫ t in u..v, logKernel t * (thetaInProgressionReal t q a - t / (q.totient : ℝ)) := by
  rw [count_abel hu huv, log_integral_abel hu huv]
  have hg : IntervalIntegrable (fun t : ℝ ↦ logKernel t * (t / (q.totient : ℝ)))
      MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact (continuousOn_log_kernel hu).mul (continuousOn_id.div_const _)
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (theta_kernel_integrable hu huv q a) hg]
  simp only [← mul_div_assoc, intervalIntegral.integral_div]
  ring

/-- The integral of the kernel is the difference of reciprocal logarithms at the endpoints. -/
private theorem log_kernel_integral {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (∫ t in u..v, logKernel t) = (Real.log u)⁻¹ - (Real.log v)⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ Set.uIcc u v) :
      HasDerivAt (fun z : ℝ ↦ (Real.log z)⁻¹) (-logKernel t) t := by
    have htu : t ∈ Set.Icc u v := Set.uIcc_of_le huv ▸ ht
    exact hasDerivAt_inv_log ((by norm_num only : (1 : ℝ) < 2).trans_le (hu.trans htu.1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (log_kernel_integrable hu huv).neg
  rw [intervalIntegral.integral_neg] at h
  linarith only [h]

/-- Above two, the reciprocal logarithm is at most two. -/
private theorem inv_log_le_two {t : ℝ} (ht : 2 ≤ t) : (Real.log t)⁻¹ ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ Real.log t :=
    (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num only : (0 : ℝ) < 2) ht)
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num only : (0 : ℝ) < 1 / 2) h).trans_eq
    (by norm_num only)

/-- The norm of the kernel-weighted theta error integral on a subinterval is bounded
by the absolute error integral on the common interval `[2,X]`. -/
private theorem weighted_error_integral_le {u v X : ℝ}
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ X) (e : ℝ → ℝ)
    (hi : IntervalIntegrable (fun t ↦ logKernel t * e t) MeasureTheory.volume 2 X) :
    |∫ t in u..v, logKernel t * e t| ≤ ∫ t in 2..X, |logKernel t * e t| := by
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := fun t ↦ logKernel t * e t) huv).trans
      (intervalIntegral.integral_mono_interval hu huv hv
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hi.norm)

/-- Bound one unweighted error by the two absolute theta endpoint errors and the
common positive integral with the triangle inequality. -/
private theorem prime_count_interval_error_le {u v X d : ℝ}
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ X) (e : ℝ → ℝ)
    (hi : IntervalIntegrable (fun t ↦ logKernel t * e t) MeasureTheory.volume 2 X)
    (hd : d = (Real.log v)⁻¹ * e v - (Real.log u)⁻¹ * e u +
      ∫ t in u..v, logKernel t * e t) :
    |d| ≤ 2 * |e v| + 2 * |e u| + ∫ t in 2..X, |logKernel t * e t| := by
  rw [hd]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_)
    (weighted_error_integral_le hu huv hv e hi))
  rw [abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.log_nonneg ((by norm_num only :
      (1 : ℝ) ≤ 2).trans (hu.trans huv)))),
    abs_of_nonneg (inv_nonneg.mpr (Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 2).trans hu)))]
  exact add_le_add (mul_le_mul_of_nonneg_right (inv_log_le_two (hu.trans huv)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (inv_log_le_two hu) (abs_nonneg _))

/-- Bound the sum of unweighted interval errors by six times a uniform theta mean.
The two endpoint sums and the integral over the common interval each cost at most twice
the theta bound. -/
private theorem prime_interval_mean_le {S : Finset ℕ} {X B : ℝ} (hX : 2 ≤ X) (hB : 0 ≤ B)
    (u v F : ℕ → ℝ) (E : ℕ → ℝ → ℝ)
    (h : ∀ q ∈ S, 2 ≤ u q ∧ u q ≤ v q ∧ v q ≤ X)
    (hi : ∀ q, IntervalIntegrable (fun t ↦ logKernel t * E q t) MeasureTheory.volume 2 X)
    (hF : ∀ q ∈ S, F q = (Real.log (v q))⁻¹ * E q (v q) -
      (Real.log (u q))⁻¹ * E q (u q) + ∫ t in u q..v q, logKernel t * E q t)
    (hθ : ∀ y : ℕ → ℝ, (∀ q ∈ S, 2 ≤ y q ∧ y q ≤ X) →
      (∑ q ∈ S, |E q (y q)|) ≤ B) :
    (∑ q ∈ S, |F q|) ≤ 6 * B := by
  let W (q : ℕ) (t : ℝ) := |logKernel t * E q t|
  have hW (q : ℕ) : IntervalIntegrable (W q) MeasureTheory.volume 2 X := by
    simpa only [W, Real.norm_eq_abs] using (hi q).norm
  have hmass : (∑ q ∈ S, ∫ t in 2..X, W q t) ≤ 2 * B := by
    rw [← intervalIntegral.integral_finsetSum (fun q _ ↦ hW q)]
    have hi : IntervalIntegrable (fun t ↦ ∑ q ∈ S, W q t) MeasureTheory.volume 2 X := by
      convert IntervalIntegrable.sum S (fun q _ ↦ hW q) using 1
      funext t
      rw [Finset.sum_apply]
    have hk := log_kernel_integrable le_rfl hX
    refine (intervalIntegral.integral_mono_on hX hi (hk.mul_const B) (fun t ht ↦ ?_)).trans ?_
    · have ht₀ : 0 ≤ t := (by norm_num only : (0 : ℝ) ≤ 2).trans ht.1
      simp only [W, abs_mul, abs_of_nonneg (log_kernel_nonneg ht₀), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hθ (fun _ ↦ t) (fun _ _ ↦ ht))
        (log_kernel_nonneg ht₀)
    · rw [intervalIntegral.integral_mul_const, log_kernel_integral le_rfl hX]
      have h₂ : (Real.log 2)⁻¹ - (Real.log X)⁻¹ ≤ 2 :=
        (sub_le_self _ (inv_nonneg.mpr (Real.log_nonneg
          ((by norm_num only : (1 : ℝ) ≤ 2).trans hX)))).trans (inv_log_le_two le_rfl)
      exact mul_le_mul_of_nonneg_right h₂ hB
  have hu : (∑ q ∈ S, |E q (u q)|) ≤ B := hθ u (fun q hq ↦
    ⟨(h q hq).1, (h q hq).2.1.trans (h q hq).2.2⟩)
  have hv : (∑ q ∈ S, |E q (v q)|) ≤ B := hθ v (fun q hq ↦
    ⟨(h q hq).1.trans (h q hq).2.1, (h q hq).2.2⟩)
  calc
    _ ≤ ∑ q ∈ S, (2 * |E q (v q)| + 2 * |E q (u q)| + ∫ t in 2..X, W q t) :=
      Finset.sum_le_sum fun q hq ↦ prime_count_interval_error_le
        (h q hq).1 (h q hq).2.1 (h q hq).2.2 (E q) (hi q) (hF q hq)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num only))
        (mul_le_mul_of_nonneg_left hu (by norm_num only))) hmass).trans_eq (by ring)

/-- For each fixed natural `n`, bound the total prime-count error by `C*X/(log X)^n`
for all sufficiently large `X`. The moduli are at most `X^(2/5)` outside the multiples
of the exception set, with one reduced residue and subinterval of `[2,X]` per modulus.
Use the logarithmic integral on each interval as its main term. -/
public theorem larsen_prime_interval_distribution (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
        ∀ (u v : ℕ → ℝ) (a : ℕ → ℕ),
          (∀ q ∈ S, 2 ≤ u q ∧ u q ≤ v q ∧ v q ≤ X ∧ (a q).Coprime q) →
          (∑ q ∈ S, |(primeCountInProgression ⌊v q⌋₊ q (a q) : ℝ) -
            (primeCountInProgression ⌊u q⌋₊ q (a q) : ℝ) -
              (∫ t in u q..v q, (Real.log t)⁻¹) / (q.totient : ℝ)|) ≤
            C * (X : ℝ) / Real.log X ^ n := by
  obtain ⟨C, hC, hθ⟩ := larsen_theta_distribution_log_power n
  refine ⟨6 * C, mul_nonneg (by norm_num only) hC,
    (hθ.and (Filter.eventually_ge_atTop (2 : ℕ))).mono ?_⟩
  intro X ⟨hθX, hX⟩ T E Q S hQ hS u v a h
  have hB : 0 ≤ C * (X : ℝ) / Real.log X ^ n :=
    div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg (Real.log_natCast_nonneg _) _)
  refine (prime_interval_mean_le (by exact_mod_cast hX) hB u v _
    (fun q t ↦ thetaInProgressionReal t q (a q) - t / (q.totient : ℝ))
    (fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2.1⟩)
    (fun q ↦ kernel_error_integrable le_rfl (by exact_mod_cast hX) q (a q))
    (fun q hq ↦ prime_count_interval_error_eq (h q hq).1 (h q hq).2.1 q (a q)) (fun y hy ↦
      hθX S hQ hS y a (fun q hq ↦ ⟨⟨(by norm_num only : (1 : ℝ) ≤ 2).trans (hy q hq).1,
        (hy q hq).2⟩, (h q hq).2.2.2⟩))).trans_eq ?_
  ring

/-- Count prime values of a positive-slope affine form on parameters in `(L,U]`
with one residue modulo `d`. The image is the corresponding prime progression
at modulus `A*d`, between the two affine endpoints. -/
public theorem affine_prime_interval_count_eq {A B L U d r : ℕ}
    (hA : 0 < A) (hLU : L ≤ U) :
    (((Finset.Ioc L U).filter
        (fun t ↦ (A * t + B).Prime ∧ t % d = r % d)).card : ℝ) =
      (primeCountInProgression (A * U + B) (A * d) (A * r + B) : ℝ) -
        (primeCountInProgression (A * L + B) (A * d) (A * r + B) : ℝ) := by
  let S := (Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime ∧ t % d = r % d)
  let T := (Finset.Ioc (A * L + B) (A * U + B)).filter
    (fun p ↦ p.Prime ∧ p % (A * d) = (A * r + B) % (A * d))
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun t _ ↦ A * t + B) ?_ ?_ ?_
    · intro t ht
      obtain ⟨hI, hp, hm⟩ := Finset.mem_filter.mp ht
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hl hA) _,
          Nat.add_le_add_right (Nat.mul_le_mul_left A hu) _⟩,
        hp, (Nat.ModEq.mul_left' A hm).add_right B⟩
    · intro t _ s _ h
      exact Nat.eq_of_mul_eq_mul_left hA (Nat.add_right_cancel h)
    · intro p hp
      obtain ⟨hI, hpP, hm⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hI
      have hB : B ≤ p := (Nat.le_add_left B (A * L)).trans hl.le
      have hm' : p - B ≡ A * r [MOD A * d] := by
        have h : p - B ≡ A * r + B - B [MOD A * d] :=
          Nat.ModEq.sub hB (Nat.le_add_left _ _) hm Nat.ModEq.rfl
        rw [Nat.add_sub_cancel] at h
        exact h
      have hdiv : A ∣ p - B := (hm'.dvd_iff (dvd_mul_right A d)).mpr (dvd_mul_right A r)
      let t := (p - B) / A
      have ht : A * t = p - B := Nat.mul_div_cancel' hdiv
      have he : A * t + B = p := by rw [ht, Nat.sub_add_cancel hB]
      have htL : L < t := by
        apply Nat.lt_of_not_ge
        intro htL
        exact hl.not_ge (he ▸ Nat.add_le_add_right (Nat.mul_le_mul_left A htL) B)
      have htU : t ≤ U := by
        apply Nat.le_of_not_gt
        intro htU
        exact hu.not_gt (he ▸ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left htU hA) B)
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨htL, htU⟩, ?_, ?_⟩, he⟩
      · rwa [he]
      · exact Nat.ModEq.mul_left_cancel' hA.ne' (ht.symm ▸ hm')
  have hf (t : ℕ) : (primeCountInProgression t (A * d) (A * r + B) : ℝ) =
      ∑ p ∈ Finset.Ioc 0 t, countWeight (A * d) (A * r + B) p := by
    simpa only [Nat.floor_natCast] using prime_count_eq_sum (t : ℝ) (A * d) (A * r + B)
  rw [hf, hf, ← Finset.sum_Ioc_consecutive (countWeight (A * d) (A * r + B))
    (Nat.zero_le _) (Nat.add_le_add_right (Nat.mul_le_mul_left A hLU) B), add_sub_cancel_left]
  change (S.card : ℝ) = _
  rw [hcard]
  simp only [countWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, T]

/-- For one positive-slope affine form, average the prime-count errors over
parameter moduli `d` with `A*d ≤ Q ≤ X^(2/5)` and one admissible residue per modulus.
The affine image lies in `[2,X]` and its ambient moduli avoid the exception set.
The errors from the logarithmic-integral main terms sum to `C*X/(log X)^n` for
any fixed natural `n` and sufficiently large `X`. -/
public theorem larsen_affine_prime_distribution (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {A B L U Q : ℕ} (D : Finset ℕ),
        0 < A → L ≤ U → 2 ≤ A * L + B → A * U + B ≤ X →
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ d ∈ D, 0 < d ∧ A * d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ A * d) →
        ∀ r : ℕ → ℕ, (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
          (∑ d ∈ D, |(((Finset.Ioc L U).filter
            (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card : ℝ) -
              (∫ t in (A * L + B : ℕ)..(A * U + B : ℕ), (Real.log t)⁻¹) /
                ((A * d).totient : ℝ)|) ≤ C * (X : ℝ) / Real.log X ^ n := by
  obtain ⟨C, hC, h⟩ := larsen_prime_interval_distribution n
  refine ⟨C, hC, h.mono ?_⟩
  intro X hX T E A B L U Q D hA hLU hL hU hQ hD r hr
  let S := D.image (fun d ↦ A * d)
  let a (q : ℕ) := A * r (q / A) + B
  have hS (q : ℕ) (hq : q ∈ S) : 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨Nat.mul_pos hA (hD d hd).1, (hD d hd).2⟩
  have ha (q : ℕ) (hq : q ∈ S) : (a q).Coprime q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [a]
    rw [Nat.mul_div_cancel_left _ hA]
    exact hr d hd
  have hθ := hX S hQ hS (fun _ ↦ (A * L + B : ℕ)) (fun _ ↦ (A * U + B : ℕ)) a
    (fun q hq ↦ ⟨by exact_mod_cast hL,
      Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left A hLU) B),
      Nat.cast_le.mpr hU, ha q hq⟩)
  dsimp only [S] at hθ
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hA h)] at hθ
  simp only [Nat.floor_natCast, a, Nat.mul_div_cancel_left _ hA] at hθ
  refine (le_of_eq (Finset.sum_congr rfl fun d _ ↦ ?_)).trans hθ
  rw [affine_prime_interval_count_eq hA hLU]

/-- Subtract the actual prime count at modulus one from the progression count,
with totient normalization. Abel summation expresses the difference using the
theta error centered at the same modulus-one reference. -/
public theorem prime_count_relative_error_eq {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) (q a : ℕ) :
    (primeCountInProgression ⌊v⌋₊ q a : ℝ) - (primeCountInProgression ⌊u⌋₊ q a : ℝ) -
      ((primeCountInProgression ⌊v⌋₊ 1 0 : ℝ) - (primeCountInProgression ⌊u⌋₊ 1 0 : ℝ)) /
        (q.totient : ℝ) =
      (Real.log v)⁻¹ * (thetaInProgressionReal v q a -
        thetaInProgressionReal v 1 0 / (q.totient : ℝ)) -
      (Real.log u)⁻¹ * (thetaInProgressionReal u q a -
        thetaInProgressionReal u 1 0 / (q.totient : ℝ)) +
        ∫ t in u..v, logKernel t * (thetaInProgressionReal t q a -
          thetaInProgressionReal t 1 0 / (q.totient : ℝ)) := by
  rw [count_abel hu huv q a, count_abel hu huv 1 0]
  simp only [mul_sub, ← mul_div_assoc]
  rw [intervalIntegral.integral_sub (theta_kernel_integrable hu huv q a)
    ((theta_kernel_integrable hu huv 1 0).div_const _), intervalIntegral.integral_div]
  ring

/-- Bound the total interval count error relative to the actual prime counts
divided by the totients. Keep the exponential nonprincipal saving and the Euler-factor
and prime-power corrections at the ambient modulus cap. The intervals and reduced
residues may vary by modulus. -/
public theorem larsen_prime_interval_relative_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
        ∀ (u v : ℕ → ℝ) (a : ℕ → ℕ),
          (∀ q ∈ S, 2 ≤ u q ∧ u q ≤ v q ∧ v q ≤ X ∧ (a q).Coprime q) →
          (∑ q ∈ S, |(primeCountInProgression ⌊v q⌋₊ q (a q) : ℝ) -
            (primeCountInProgression ⌊u q⌋₊ q (a q) : ℝ) -
              ((primeCountInProgression ⌊v q⌋₊ 1 0 : ℝ) -
                (primeCountInProgression ⌊u q⌋₊ 1 0 : ℝ)) / (q.totient : ℝ)|) ≤
            6 * ((Q : ℝ) ^ 2 * Real.log X + 36 * (Q : ℝ) * Real.sqrt X +
              4 * (1 + Real.log Q) * ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) *
                Real.sqrt (Real.log X)))) := by
  refine (larsen_theta_relative_mean.and (Filter.eventually_ge_atTop (2 : ℕ))).mono ?_
  intro X ⟨hθ, hX⟩ T E Q S hQ hS u v a h
  have hreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hB : 0 ≤ (Q : ℝ) ^ 2 * Real.log X + 36 * (Q : ℝ) * Real.sqrt X +
      4 * (1 + Real.log Q) * ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) *
        Real.sqrt (Real.log X))) :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num only)
        (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))
        (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
  refine prime_interval_mean_le hreal hB u v _
    (fun q t ↦ thetaInProgressionReal t q (a q) -
      thetaInProgressionReal t 1 0 / (q.totient : ℝ))
    (fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2.1⟩) ?_
    (fun q hq ↦ prime_count_relative_error_eq (h q hq).1 (h q hq).2.1 q (a q)) ?_
  · intro q
    simp only [mul_sub, ← mul_div_assoc]
    exact (theta_kernel_integrable le_rfl hreal q (a q)).sub
      ((theta_kernel_integrable le_rfl hreal 1 0).div_const _)
  · exact fun y hy ↦ hθ S hQ hS y a (fun q hq ↦
      ⟨⟨(by norm_num only : (1 : ℝ) ≤ 2).trans (hy q hq).1, (hy q hq).2⟩, (h q hq).2.2.2⟩)

/-- Average the relative errors of prime values of a positive-slope affine form.
Reindex the parameter moduli `d` by `A*d`. The reference is the actual prime count
between the affine endpoints divided by the totient of the ambient modulus.
The exceptions and the exponential nonprincipal rate are preserved. -/
public theorem larsen_affine_prime_relative_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {A B L U Q : ℕ} (D : Finset ℕ),
        0 < A → L ≤ U → 2 ≤ A * L + B → A * U + B ≤ X →
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ d ∈ D, 0 < d ∧ A * d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ A * d) →
        ∀ r : ℕ → ℕ, (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
          (∑ d ∈ D, |(((Finset.Ioc L U).filter
            (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card : ℝ) -
              ((primeCountInProgression (A * U + B) 1 0 : ℝ) -
                (primeCountInProgression (A * L + B) 1 0 : ℝ)) / ((A * d).totient : ℝ)|) ≤
            6 * ((Q : ℝ) ^ 2 * Real.log X + 36 * (Q : ℝ) * Real.sqrt X +
              4 * (1 + Real.log Q) * ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) *
                Real.sqrt (Real.log X)))) := by
  refine larsen_prime_interval_relative_mean.mono ?_
  intro X hX T E A B L U Q D hA hLU hL hU hQ hD r hr
  let S := D.image (fun d ↦ A * d)
  let a (q : ℕ) := A * r (q / A) + B
  have hS (q : ℕ) (hq : q ∈ S) : 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨Nat.mul_pos hA (hD d hd).1, (hD d hd).2⟩
  have ha (q : ℕ) (hq : q ∈ S) : (a q).Coprime q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [a]
    rw [Nat.mul_div_cancel_left _ hA]
    exact hr d hd
  have hθ := hX S hQ hS (fun _ ↦ (A * L + B : ℕ)) (fun _ ↦ (A * U + B : ℕ)) a
    (fun q hq ↦ ⟨by exact_mod_cast hL,
      Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left A hLU) B),
      Nat.cast_le.mpr hU, ha q hq⟩)
  dsimp only [S] at hθ
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hA h)] at hθ
  simp only [Nat.floor_natCast, a, Nat.mul_div_cancel_left _ hA] at hθ
  refine (le_of_eq (Finset.sum_congr rfl fun d _ ↦ ?_)).trans hθ
  rw [affine_prime_interval_count_eq hA hLU]

end PseudoPrime.AnalyticNumberTheory.AGP
