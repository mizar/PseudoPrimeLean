/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianAbelErrorBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelCellCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelProfile
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelTail
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelSquare
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186ForwardAbel
public import PseudoPrime.Analysis.ExponentialMomentTail

import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186ForwardAbel
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186AbelSquareInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleTailBudget

/-! # Weighted integral budgets for the K186 Abel residual -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The log-weighted error anchored at one in the Abel residual. -/
private noncomputable def anchoredError (t : ℝ) : ℝ :=
  AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum t -
      (t - Real.log (2 * Real.pi) * Real.log t) +
    1

/-- Pointwise control by the square root transfers to a weighted integral. -/
private theorem anchored_integral_le {Q : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hQ : IntervalIntegrable (fun t ↦ Real.sqrt t * |Q t|) MeasureTheory.volume a b)
    (h : ∀ t ∈ Set.Icc a b, |anchoredError t| ≤ C * Real.sqrt t) :
    |∫ t in a..b, anchoredError t * Q t| ≤ C * (∫ t in a..b, Real.sqrt t * |Q t|) := by
  rw [← intervalIntegral.integral_const_mul]
  apply
    intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (f := fun t ↦
      anchoredError t * Q t) hab ?_ (hQ.const_mul C)
  exact
    Filter.Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)

/-- The anchored integrand is interval integrable above one. This allows
adjacent pieces to be joined before estimating their absolute values. -/
private theorem anchored_mul_integrable {Q : ℝ → ℝ} (hQ : ContinuousOn Q (Set.Ioi 0)) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ anchoredError t * Q t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  have hpos : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ zero_lt_one.trans_le (ha.trans ht.1)
  have hs : ContinuousOn AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (Set.Icc a b) := by
    have hc :=
      AnalyticNumberTheory.Arithmetic.continuousOn_logWeightedMangoldtSum_scaled (x := 1)
        (by norm_num only) b
    simp only [one_mul] at hc
    exact hc.mono fun _ ht ↦ ⟨(zero_le_one.trans ha).trans ht.1, ht.2⟩
  have hl := Real.continuousOn_log.mono (fun t ht ↦ (hpos ht).ne')
  exact
    ((hs.sub (continuousOn_id.sub (continuousOn_const.mul hl))).add continuousOn_const).mul
      (hQ.mono hpos)

/-- The one-sided anchored bounds give separate costs for the positive and
negative parts of a continuous weight above one million. -/
private theorem anchored_integral_signed (hRH : RiemannHypothesis) {Q : ℝ → ℝ}
    (hQ : ContinuousOn Q (Set.Ioi 0)) {a b : ℝ} (ha : 10 ^ 6 ≤ a) (hab : a ≤ b) :
    -(∫ t in a..b, Real.sqrt t * (max (Q t) 0 / 20 + 3043 / 60000 * max (-Q t) 0)) ≤
      ∫ t in a..b, anchoredError t * Q t := by
  have ha₁ := (by norm_num only : (1 : ℝ) ≤ 10 ^ 6).trans ha
  have hp : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ zero_lt_one.trans_le (ha₁.trans ht.1)
  have hQ' := hQ.mono hp
  have hc :
    ContinuousOn (fun t ↦ Real.sqrt t * (max (Q t) 0 / 20 + 3043 / 60000 * max (-Q t) 0))
      (Set.Icc a b) :=
    Real.continuous_sqrt.continuousOn.mul
      (((hQ'.sup continuousOn_const).div_const 20).add
        (continuousOn_const.mul (hQ'.neg.sup continuousOn_const)))
  rw [← intervalIntegral.integral_neg]
  apply
    intervalIntegral.integral_mono_on hab (hc.neg.intervalIntegrable_of_Icc hab)
      (anchored_mul_integrable hQ ha₁ hab)
  intro t ht
  change -(Real.sqrt t * (max (Q t) 0 / 20 + 3043 / 60000 * max (-Q t) 0)) ≤ anchoredError t * Q t
  have hT := ha.trans ht.1
  have hl : -Real.sqrt t / 20 ≤ anchoredError t :=
    anchored_log_error_lower hRH ((by norm_num only : (2 : ℝ) ≤ 10 ^ 6).trans hT)
  have hu : anchoredError t ≤ 3043 / 60000 * Real.sqrt t :=
    (abs_le.mp (anchored_log_error_le_large_sharp hRH hT)).2
  by_cases hq : 0 ≤ Q t
  · rw [max_eq_left hq, max_eq_right (neg_nonpos.mpr hq), mul_zero, add_zero]
    linarith only [mul_le_mul_of_nonneg_right hl hq]
  · have hn := le_of_not_ge hq
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_div, zero_add]
    linarith only [mul_le_mul_of_nonpos_right hu hn]

/-- The asymmetric cost is a linear combination of the absolute and signed
integrals. Numerical certificates can reuse the existing absolute moment. -/
theorem abel_signed_cost_eq {Q : ℝ → ℝ} {a b : ℝ} (hQ : ContinuousOn Q (Set.uIcc a b)) :
    (∫ t in a..b, Real.sqrt t * (max (Q t) 0 / 20 + 3043 / 60000 * max (-Q t) 0)) =
      6043 / 120000 * (∫ t in a..b, Real.sqrt t * |Q t|) -
        43 / 120000 * (∫ t in a..b, Real.sqrt t * Q t) := by
  have ha : IntervalIntegrable (fun t ↦ Real.sqrt t * |Q t|) MeasureTheory.volume a b :=
    (Real.continuous_sqrt.continuousOn.mul hQ.abs).intervalIntegrable
  have hs : IntervalIntegrable (fun t ↦ Real.sqrt t * Q t) MeasureTheory.volume a b :=
    (Real.continuous_sqrt.continuousOn.mul hQ).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ←
    intervalIntegral.integral_sub (ha.const_mul _) (hs.const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  change
    Real.sqrt t * (max (Q t) 0 / 20 + 3043 / 60000 * max (-Q t) 0) =
      6043 / 120000 * (Real.sqrt t * |Q t|) - 43 / 120000 * (Real.sqrt t * Q t)
  by_cases h : 0 ≤ Q t
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    ring
  · have h₀ := le_of_not_ge h
    rw [max_eq_right h₀, max_eq_left (neg_nonneg.mpr h₀), abs_of_nonpos h₀]
    ring

/-- A split at a point above one million
reduces the Abel residual to three weighted absolute integrals and one value. -/
private theorem k186_abel_split_of_error (hRH : RiemannHypothesis) {x T A C₁ C₂ E K : ℝ}
    (hT : 10 ^ 6 ≤ T) (hTX : T ≤ Real.exp x) (hK : 0 ≤ K)
    (herror : ∀ t, 10 ^ 6 ≤ t → |anchoredError t| ≤ K * Real.sqrt t)
    (h :
      let X := Real.exp x
      let Y := Real.exp (x + 5)
      let W :=
        middlePrincipalWeight HighGaussianKernel.k186.realProfile
          (Real.exp (-(11 / 4 : ℝ) * (x + 5))) (x + 5) (9 / 4)
      let P := fun t ↦ t * deriv W t
      let f := fun t ↦ Real.sqrt t * |deriv P t|
      (∫ t in (1 : ℝ)..T, f t) ≤ A ∧
        (∫ t in T..X, f t) ≤ C₁ ∧ (∫ t in X..Y, f t) ≤ C₂ ∧ Real.sqrt X * |P X| ≤ E) :
    -(3 * A + K * (3 * C₁ + C₂ + 4 * E)) ≤ k186AbelResidual x := by
  let X := Real.exp x
  let Y := Real.exp (x + 5)
  let B := HighGaussianKernel.k186.realProfile
  let W := middlePrincipalWeight B (Real.exp (-(11 / 4 : ℝ) * (x + 5))) (x + 5) (9 / 4)
  let P := fun t ↦ t * deriv W t
  let Q := deriv P
  let f := fun t ↦ Real.sqrt t * |Q t|
  have hT₁ : 1 ≤ T := (by norm_num only : (1 : ℝ) ≤ 10 ^ 6).trans hT
  change T ≤ X at hTX
  have hXY : X ≤ Y := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num only))
  have hQ : ContinuousOn Q (Set.Ioi 0) := middle_principal_moment_cont B _ _ _
  have hf (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable f MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact
      Real.continuous_sqrt.continuousOn.mul
        (hQ.abs.mono fun _ ht ↦ zero_lt_one.trans_le (ha.trans ht.1))
  obtain ⟨ha, hb, hc, hp⟩ := h
  have hA :=
    anchored_integral_le (Q := Q) (C := 1) hT₁ (hf 1 T le_rfl hT₁)
      (fun t ht ↦ by simpa only [anchoredError, one_mul] using anchored_log_error_le_sqrt hRH ht.1)
  have hB :=
    anchored_integral_le (Q := Q) hTX (hf T X hT₁ hTX) (fun _ ht ↦ herror _ (hT.trans ht.1))
  have hC :=
    anchored_integral_le (Q := Q) hXY (hf X Y (hT₁.trans hTX) hXY)
      (fun _ ht ↦ herror _ ((hT.trans hTX).trans ht.1))
  have hP := mul_le_mul_of_nonneg_right (herror X (hT.trans hTX)) (abs_nonneg (P X))
  change |anchoredError X| * |P X| ≤ (K * Real.sqrt X) * |P X| at hP
  rw [← abs_mul, mul_comm (anchoredError X) (P X), mul_assoc] at hP
  have hF :=
    intervalIntegral.integral_add_adjacent_intervals (anchored_mul_integrable hQ le_rfl hT₁)
      (anchored_mul_integrable hQ hT₁ hTX)
  have hG :=
    intervalIntegral.integral_add_adjacent_intervals
      (anchored_mul_integrable hQ le_rfl (hT₁.trans hTX))
      (anchored_mul_integrable hQ (hT₁.trans hTX) hXY)
  change
    _ ≤
      4 * (∫ t in (1 : ℝ)..X, anchoredError t * Q t) - (∫ t in (1 : ℝ)..Y, anchoredError t * Q t) -
        4 * (P X * anchoredError X)
  have hb' := mul_le_mul_of_nonneg_left hb hK
  have hc' := mul_le_mul_of_nonneg_left hc hK
  have hp' := mul_le_mul_of_nonneg_left hp hK
  change K * (∫ t in T..X, f t) ≤ K * C₁ at hb'
  change K * (∫ t in X..Y, f t) ≤ K * C₂ at hc'
  change K * (Real.sqrt X * |P X|) ≤ K * E at hp'
  rw [← hG, ← hF]
  linarith only [ha, hb', hc', hp', (abs_le.mp hA).1, (abs_le.mp hB).1, (abs_le.mp hC).2,
    (abs_le.mp hP).2]

/-- A split at a point above one million
reduces the Abel residual to three weighted absolute integrals and one value. -/
theorem k186_abel_residual_split_le (hRH : RiemannHypothesis) {x T A C₁ C₂ E : ℝ} (hT : 10 ^ 6 ≤ T)
    (hTX : T ≤ Real.exp x)
    (h :
      let X := Real.exp x
      let Y := Real.exp (x + 5)
      let W :=
        middlePrincipalWeight HighGaussianKernel.k186.realProfile
          (Real.exp (-(11 / 4 : ℝ) * (x + 5))) (x + 5) (9 / 4)
      let P := fun t ↦ t * deriv W t
      let f := fun t ↦ Real.sqrt t * |deriv P t|
      (∫ t in (1 : ℝ)..T, f t) ≤ A ∧
        (∫ t in T..X, f t) ≤ C₁ ∧ (∫ t in X..Y, f t) ≤ C₂ ∧ Real.sqrt X * |P X| ≤ E) :
    -(3 * A + 51 / 1000 * (3 * C₁ + C₂ + 4 * E)) ≤ k186AbelResidual x :=
  k186_abel_split_of_error hRH hT hTX (by norm_num only : (0 : ℝ) ≤ 51 / 1000)
    (fun _ ht ↦ anchored_log_error_le_large hRH ht) h

/-- Above the split point the K186 Abel residual pays for the positive
and negative parts of its two signed weights at separate rates. Below
the split and at the endpoint, it retains the symmetric bounds. -/
theorem k186_abel_signed_split (hRH : RiemannHypothesis) {x T : ℝ} (hT : 10 ^ 6 ≤ T)
    (hTX : T ≤ Real.exp x) :
    let X := Real.exp x
    let Y := Real.exp (x + 5)
    let W :=
      middlePrincipalWeight HighGaussianKernel.k186.realProfile (Real.exp (-(11 / 4 : ℝ) * (x + 5)))
        (x + 5) (9 / 4)
    let P := fun t ↦ t * deriv W t
    let Q := deriv P
    let cost := fun q t ↦ Real.sqrt t * (max (q t) 0 / 20 + 3043 / 60000 * max (-q t) 0);
    -(3 * (∫ t in (1 : ℝ)..T, Real.sqrt t * |Q t|) + 3 * (∫ t in T..X, cost Q t) +
          (∫ t in X..Y, cost (fun t ↦ -Q t) t) +
          4 * (3043 / 60000 * (Real.sqrt X * |P X|))) ≤
      k186AbelResidual x := by
  intro X Y W P Q cost
  have hT₁ := (by norm_num only : (1 : ℝ) ≤ 10 ^ 6).trans hT
  have hXY : X ≤ Y := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num only))
  have hQ : ContinuousOn Q (Set.Ioi 0) := middle_principal_moment_cont _ _ _ _
  have hQT : ContinuousOn Q (Set.Icc 1 T) := hQ.mono fun _ ht ↦ zero_lt_one.trans_le ht.1
  have hf : IntervalIntegrable (fun t ↦ Real.sqrt t * |Q t|) MeasureTheory.volume 1 T :=
    (Real.continuous_sqrt.continuousOn.mul hQT.abs).intervalIntegrable_of_Icc hT₁
  have hA :=
    anchored_integral_le (Q := Q) (C := 1) hT₁ hf
      (fun t ht ↦ by simpa only [anchoredError, one_mul] using anchored_log_error_le_sqrt hRH ht.1)
  have hB := anchored_integral_signed hRH hQ hT hTX
  have hC := anchored_integral_signed hRH hQ.neg (hT.trans hTX) hXY
  change _ ≤ ∫ t in X..Y, anchoredError t * -Q t at hC
  simp only [mul_neg, intervalIntegral.integral_neg, Pi.neg_apply] at hC
  have hP :=
    mul_le_mul_of_nonneg_right (anchored_log_error_le_large_sharp hRH (hT.trans hTX))
      (abs_nonneg (P X))
  change |anchoredError X| * |P X| ≤ _ at hP
  rw [← abs_mul, mul_comm (anchoredError X), mul_assoc] at hP
  have hF :=
    intervalIntegral.integral_add_adjacent_intervals (anchored_mul_integrable hQ le_rfl hT₁)
      (anchored_mul_integrable hQ hT₁ hTX)
  have hG :=
    intervalIntegral.integral_add_adjacent_intervals
      (anchored_mul_integrable hQ le_rfl (hT₁.trans hTX))
      (anchored_mul_integrable hQ (hT₁.trans hTX) hXY)
  change
    _ ≤
      4 * (∫ t in (1 : ℝ)..X, anchoredError t * Q t) - (∫ t in (1 : ℝ)..Y, anchoredError t * Q t) -
        4 * (P X * anchoredError X)
  rw [← hG, ← hF]
  dsimp only [cost]
  linarith only [(abs_le.mp hA).1, hB, hC, (abs_le.mp hP).2]

/-- A finite split at the point corresponding to profile coordinate 35
reduces the Abel residual to three weighted absolute integrals and one value. -/
theorem k186_abel_residual_of_integrals (hRH : RiemannHypothesis) {x : ℝ} (hx : 60 ≤ x)
    (h :
      let X := Real.exp x
      let Y := Real.exp (x + 5)
      let T := Real.exp (x - 30)
      let W :=
        middlePrincipalWeight HighGaussianKernel.k186.realProfile
          (Real.exp (-(11 / 4 : ℝ) * (x + 5))) (x + 5) (9 / 4)
      let P := fun t ↦ t * deriv W t
      let f := fun t ↦ Real.sqrt t * |deriv P t|
      (∫ t in (1 : ℝ)..T, f t) ≤ 2300 ∧
        (∫ t in T..X, f t) ≤ 59000 ∧ (∫ t in X..Y, f t) ≤ 67000 ∧ Real.sqrt X * |P X| ≤ 5) :
    -19798 ≤ k186AbelResidual x := by
  let T := Real.exp (x - 30)
  have hT : (10 : ℝ) ^ 6 ≤ T := by
    have he :=
      pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2)
        ((by norm_num only : (2 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 30
    have heq : Real.exp 30 = Real.exp 1 ^ 30 := by
      rw [← Real.exp_natCast_mul]
      norm_num only
    have h₁ : (10 : ℝ) ^ 6 ≤ Real.exp 30 := by
      rw [heq]
      exact (by norm_num only : (10 : ℝ) ^ 6 ≤ 2 ^ 30).trans he
    exact h₁.trans (Real.exp_le_exp.mpr (by linarith only [hx]))
  have hTX : T ≤ Real.exp x := Real.exp_le_exp.mpr (sub_le_self _ (by norm_num only))
  have hb := k186_abel_residual_split_le hRH hT hTX h
  linarith only [hb]

/-- In profile coordinates the signed square-root weighted derivative,
including the Jacobian, is independent of the moving logarithmic cutoff. -/
private theorem abel_weight_log_signed (z v : ℝ) :
    let B := HighGaussianKernel.k186.realProfile
    let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
    let D := Polynomial.C (9 / 4 : ℝ) * Q - Q.derivative
    let W := middlePrincipalWeight B (Real.exp (-(11 / 4 : ℝ) * z)) z (9 / 4)
    let P := fun t ↦ t * deriv W t
    let t := Real.exp (z - v)
    Real.sqrt t * deriv P t * t = Real.exp (-(11 / 4 : ℝ) * v) * D.eval v := by
  intro B Q D W P t
  have ht : 0 < t := Real.exp_pos _
  have hd := (middle_principal_moment_deriv B (Real.exp (-(11 / 4 : ℝ) * z)) z (9 / 4) ht).deriv
  change
    deriv P t =
      Real.exp (-(11 / 4 : ℝ) * z) * (t ^ ((9 / 4 : ℝ) - 1) * D.eval (z - Real.log t)) at hd
  rw [hd, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht]
  have hl : Real.log t = z - v := Real.log_exp _
  rw [hl, sub_sub_cancel]
  change _ * _ * Real.exp (z - v) = _
  calc
    _ =
        (Real.exp ((z - v) * (1 / 2 : ℝ)) * Real.exp (-(11 / 4 : ℝ) * z) *
            Real.exp ((z - v) * ((9 / 4 : ℝ) - 1)) *
            Real.exp (z - v)) *
          D.eval v :=
      by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/-- In profile coordinates the absolute square-root weighted derivative,
including the Jacobian, is independent of the moving logarithmic cutoff. -/
theorem k186_abel_weight_log (z v : ℝ) :
    let B := HighGaussianKernel.k186.realProfile
    let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
    let D := Polynomial.C (9 / 4 : ℝ) * Q - Q.derivative
    let W := middlePrincipalWeight B (Real.exp (-(11 / 4 : ℝ) * z)) z (9 / 4)
    let P := fun t ↦ t * deriv W t
    let t := Real.exp (z - v)
    Real.sqrt t * |deriv P t| * t = Real.exp (-(11 / 4 : ℝ) * v) * |D.eval v| := by
  simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _)] using
    congrArg abs (abel_weight_log_signed z v)

/-- Reversed logarithmic coordinates incorporate the positive Jacobian
into the transformed integrand. -/
private theorem abel_integral_subst (g : ℝ → ℝ) (z a b : ℝ) :
    (∫ t in Real.exp (z - b)..Real.exp (z - a), g t) =
      ∫ v in a..b, g (Real.exp (z - v)) * Real.exp (z - v) := by
  have hd (v : ℝ) : HasDerivAt (fun u ↦ Real.exp (z - u)) (-Real.exp (z - v)) v := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
      ((hasDerivAt_const v z).sub (hasDerivAt_id v)).exp
  have h :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g) (a := a) (b := b)
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn (fun v _ ↦ hd v)
      (fun v _ ↦ neg_nonpos.mpr (Real.exp_nonneg _))
  change
    (∫ v in a..b, g (Real.exp (z - v)) * -Real.exp (z - v)) =
      ∫ t in Real.exp (z - a)..Real.exp (z - b), g t at h
  calc
    _ = -(∫ t in Real.exp (z - a)..Real.exp (z - b), g t) := by rw [intervalIntegral.integral_symm]
    _ = _ := by
      rw [← h]; simp only [mul_neg, intervalIntegral.integral_neg, neg_neg]

/-- Integrating the weighted Abel derivative in the reversed log coordinate
reduces the verification to a fixed polynomial and exponential. -/
theorem k186_abel_integral_log (z a b : ℝ) :
    let B := HighGaussianKernel.k186.realProfile
    let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
    let D := Polynomial.C (9 / 4 : ℝ) * Q - Q.derivative
    let W := middlePrincipalWeight B (Real.exp (-(11 / 4 : ℝ) * z)) z (9 / 4)
    let P := fun t ↦ t * deriv W t
    (∫ t in Real.exp (z - b)..Real.exp (z - a), Real.sqrt t * |deriv P t|) =
      ∫ v in a..b, Real.exp (-(11 / 4 : ℝ) * v) * |D.eval v| := by
  intro B Q D W P
  rw [abel_integral_subst]
  exact intervalIntegral.integral_congr fun v _ ↦ k186_abel_weight_log z v

/-- The signed Abel derivative has the same profile polynomial without
absolute values, so its integral can be evaluated by an antiderivative. -/
theorem k186_abel_signed_integral_log (z a b : ℝ) :
    let W :=
      middlePrincipalWeight HighGaussianKernel.k186.realProfile (Real.exp (-(11 / 4 : ℝ) * z)) z
        (9 / 4)
    let P := fun t ↦ t * deriv W t
    (∫ t in Real.exp (z - b)..Real.exp (z - a), Real.sqrt t * deriv P t) =
      ∫ v in a..b, Real.exp (-(11 / 4 : ℝ) * v) * k186AbelPoly.eval v := by
  intro W P
  rw [abel_integral_subst]
  exact intervalIntegral.integral_congr fun v _ ↦ abel_weight_log_signed z v

/-- The negative of this finite exponential moment sum is a primitive
of the signed Abel profile. -/
noncomputable def k186AbelSignedEndpoint (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k186AbelPoly.natDegree + 1),
    k186AbelPoly.coeff j * (Real.exp (-(11 / 4 : ℝ) * v) * Analysis.logPowerTailPoly (11 / 4) j v)

/-- Rational evaluation of the rate-`11/4` monomial tail recurrence. -/
private def abelTailRat : ℕ → ℚ → ℚ
  | 0, _ => 1 / (11 / 4)
  | j + 1, v => v ^ (j + 1) / (11 / 4) + ((j + 1 : ℕ) : ℚ) / (11 / 4) * abelTailRat j v

/-- Casting the rational recurrence gives the real exponential tail polynomial. -/
private theorem abelTailRat_cast (j : ℕ) (v : ℚ) :
    (abelTailRat j v : ℝ) = Analysis.logPowerTailPoly (11 / 4) j (v : ℝ) := by
  induction j with
  | zero =>
    norm_num only [abelTailRat, Analysis.logPowerTailPoly, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat]
  | succ j ih =>
    simp only [abelTailRat, Analysis.logPowerTailPoly, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_mul, ih]

/-- The polynomial factor at a rational profile endpoint, computed from
the checked integer coefficient numerators over a common denominator. -/
private def abelEndpointRat (v : ℚ) : ℚ :=
  (∑ j ∈ Finset.range 84, (k186AbelNum j : ℚ) * abelTailRat j v) / (k186AbelDen : ℚ)

/-- The endpoint function is an exponential times a rational polynomial
value, so a rational certificate only needs the latter and a bound for the exponential. -/
private theorem abel_endpoint_rat_eq (v : ℚ) :
    k186AbelSignedEndpoint (v : ℝ) =
      Real.exp (-(11 / 4 : ℝ) * (v : ℝ)) * (abelEndpointRat v : ℝ) := by
  have hd : k186AbelPoly.natDegree ≤ 83 := by
    rw [← k186_abel_poly_map]
    exact Polynomial.natDegree_map_le.trans k186_abel_rat_degree
  unfold k186AbelSignedEndpoint
  calc
    _ =
        ∑ j ∈ Finset.range 84,
          k186AbelPoly.coeff j *
            (Real.exp (-(11 / 4 : ℝ) * (v : ℝ)) * Analysis.logPowerTailPoly (11 / 4) j (v : ℝ)) :=
      by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
      intro j _ hj
      have hj' := Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hj'), zero_mul]
    _ = _ := by
      simp only [abelEndpointRat, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
        abelTailRat_cast, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← k186_abel_poly_map, Polynomial.coeff_map, Rat.coe_castHom, k186_abel_rat_coeff]
      simp only [Rat.cast_div, Rat.cast_intCast]
      ring

/-- The derivative of the negative endpoint function equals the signed
profile integrand, by summing the monomial primitive formulas. -/
private theorem abel_signed_endpoint_deriv (v : ℝ) :
    HasDerivAt (fun t ↦ -k186AbelSignedEndpoint t)
      (Real.exp (-(11 / 4 : ℝ) * v) * k186AbelPoly.eval v) v := by
  have hr : (11 / 4 : ℝ) ≠ 0 := by norm_num only
  have h :=
    HasDerivAt.fun_sum (u := Finset.range (k186AbelPoly.natDegree + 1))
      (fun j _ ↦
        (Analysis.exponential_moment_primitive_deriv hr j v).const_mul (k186AbelPoly.coeff j))
  convert h using 1
  · ext t
    simp only [k186AbelSignedEndpoint, neg_mul, mul_neg, Finset.sum_neg_distrib]
  · rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The exponential factor at coordinate five has reciprocal below
`940000`, using a quadratic lower bound for the quarter-step factor. -/
private theorem abel_exp_five_le : Real.exp (55 / 4 : ℝ) ≤ 940000 := by
  have h₁ : Real.exp 1 ≤ (271829 / 100000 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num only)
  have h₁₄ := pow_le_pow_left₀ (Real.exp_nonneg 1) h₁ 14
  rw [← Real.exp_natCast_mul] at h₁₄
  norm_num only [Nat.cast_ofNat, mul_one] at h₁₄
  have hq := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 4) 3
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hq
  have hq' : (41 / 32 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith only [hq]
  have hm := mul_le_mul_of_nonneg_left hq' (Real.exp_nonneg (55 / 4))
  rw [← Real.exp_add, show (55 / 4 : ℝ) + 1 / 4 = 14 by norm_num only] at hm
  linarith only [hm, h₁₄]

/-- A nonpositive rational endpoint factor at the split gives a
positive signed correction. The two fixed factors are checked exactly. -/
private theorem k186_abel_correction_pos (b : ℚ) (hb : abelEndpointRat b ≤ 0) :
    (9 / 1000 : ℝ) ≤
      4 * k186AbelSignedEndpoint 5 - 3 * k186AbelSignedEndpoint (b : ℝ) -
        k186AbelSignedEndpoint 0 := by
  have h₀q : abelEndpointRat 0 ≤ 251 / 1000 := by decide +kernel
  have h₅q : 61100 ≤ abelEndpointRat 5 := by decide +kernel
  have h₀ : k186AbelSignedEndpoint 0 ≤ 251 / 1000 := by
    rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num only, abel_endpoint_rat_eq]
    simpa only [Rat.cast_zero, mul_zero, Real.exp_zero, one_mul, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr h₀q
  have h₅ : (13 / 200 : ℝ) ≤ k186AbelSignedEndpoint 5 := by
    have hq : (61100 : ℝ) ≤ (abelEndpointRat 5 : ℝ) := by exact_mod_cast h₅q
    rw [show (5 : ℝ) = ((5 : ℚ) : ℝ) by norm_num only, abel_endpoint_rat_eq]
    norm_num only [Rat.cast_ofNat]
    rw [Real.exp_neg, ← div_eq_inv_mul]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_left abel_exp_five_le (by norm_num only : (0 : ℝ) ≤ 13 / 200)
    linarith only [h, hq]
  have hb' : k186AbelSignedEndpoint (b : ℝ) ≤ 0 := by
    rw [abel_endpoint_rat_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by exact_mod_cast hb)
  linarith only [h₀, h₅, hb']

/-- The signed Abel integral in physical coordinates is an exact difference
of profile endpoint values, with no sign partition of the polynomial. -/
theorem k186_abel_signed_endpoints (z a b : ℝ) :
    let W :=
      middlePrincipalWeight HighGaussianKernel.k186.realProfile (Real.exp (-(11 / 4 : ℝ) * z)) z
        (9 / 4)
    let P := fun t ↦ t * deriv W t
    (∫ t in Real.exp (z - b)..Real.exp (z - a), Real.sqrt t * deriv P t) =
      k186AbelSignedEndpoint a - k186AbelSignedEndpoint b := by
  intro W P
  rw [k186_abel_signed_integral_log]
  have hc : Continuous (fun v : ℝ ↦ Real.exp (-(11 / 4 : ℝ) * v) * k186AbelPoly.eval v) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul k186AbelPoly.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ abel_signed_endpoint_deriv t)
      (hc.intervalIntegrable a b)]
  ring

/-- The profile integrals and three signed endpoint values bound the
split Abel residual. The signed correction combines both sides of the
main cutoff before evaluating the profile. -/
theorem k186_abel_signed_profile (hRH : RiemannHypothesis) {x b : ℝ} (hb : 5 ≤ b)
    (hT : 10 ^ 6 ≤ Real.exp (x + 5 - b)) :
    let X := Real.exp x
    let W :=
      middlePrincipalWeight HighGaussianKernel.k186.realProfile (Real.exp (-(11 / 4 : ℝ) * (x + 5)))
        (x + 5) (9 / 4)
    let P := fun t ↦ t * deriv W t
    let S := k186AbelSignedEndpoint;
    -(3 * (∫ v in b..x + 5, k186AbelWeight v) +
            6043 / 120000 *
              (3 * (∫ v in (5 : ℝ)..b, k186AbelWeight v) + (∫ v in (0 : ℝ)..5, k186AbelWeight v)) +
            4 * (3043 / 60000 * (Real.sqrt X * |P X|))) +
        43 / 120000 * (4 * S 5 - 3 * S b - S 0) ≤
      k186AbelResidual x := by
  intro X W P S
  let z := x + 5
  let T := Real.exp (z - b)
  let Y := Real.exp z
  let Q := deriv P
  have hTX : T ≤ X :=
    Real.exp_le_exp.mpr
      (by
        dsimp only [z]; linarith only [hb])
  have hXY : X ≤ Y :=
    Real.exp_le_exp.mpr
      (by
        dsimp only [z]; linarith only)
  have hq : ContinuousOn Q (Set.Ioi 0) := middle_principal_moment_cont _ _ _ _
  have hn (a d : ℝ) (ha : 0 < a) (had : a ≤ d) : ContinuousOn Q (Set.uIcc a d) := by
    rw [Set.uIcc_of_le had]
    exact hq.mono fun _ ht ↦ ha.trans_le ht.1
  have h := k186_abel_signed_split hRH hT hTX
  dsimp only at h
  have h₁ := abel_signed_cost_eq (hn T X (Real.exp_pos _) hTX)
  have h₂ := abel_signed_cost_eq (hn X Y (Real.exp_pos _) hXY).neg
  simp only [Pi.neg_apply, abs_neg, mul_neg, intervalIntegral.integral_neg] at h₂
  have ha₀ := k186_abel_integral_log z b z
  have ha₁ := k186_abel_integral_log z 5 b
  have ha₂ := k186_abel_integral_log z 0 5
  have hs₁ := k186_abel_signed_endpoints z 5 b
  have hs₂ := k186_abel_signed_endpoints z 0 5
  simp only [z, add_sub_cancel_right, sub_zero, sub_self, Real.exp_zero] at ha₀ ha₁ ha₂ hs₁ hs₂
  dsimp only [k186AbelWeight, k186AbelPoly, S]
  linarith only [h, h₁, h₂, ha₀, ha₁, ha₂, hs₁, hs₂]

/-- The K186 profile endpoint is at most `117/800`. Use the signed
first Abel polynomial at five before applying the exponential cap. -/
theorem k186_abel_profile_endpoint_sharp :
    let B := HighGaussianKernel.k186.realProfile
    let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
    Real.exp (-(55 / 4 : ℝ)) * |Q.eval 5| ≤ 117 / 800 := by
  intro B Q
  have hQ' : Q.eval 5 ∈ Set.Icc (-117000 : ℝ) 0 := by
    simpa only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using
      k186_abel_first_at_five
  have hQ : |Q.eval 5| ≤ 117000 := abs_le.mpr ⟨hQ'.1, hQ'.2.trans (by norm_num only)⟩
  have hE : Real.exp (-(55 / 4 : ℝ)) ≤ 1 / 800000 := by
    rw [show -(55 / 4 : ℝ) = -55 / 4 by ring]
    exact k186_exp_neg_pole_le
  exact (mul_le_mul hE hQ (abs_nonneg _) (by norm_num only)).trans (by norm_num only)

/-- The bound `117/800` also holds in physical coordinates for every logarithmic
anchor `x`. The exponential factors cancel, leaving the profile at five. -/
theorem k186_abel_endpoint_abs_sharp (x : ℝ) :
    let W :=
      middlePrincipalWeight HighGaussianKernel.k186.realProfile (Real.exp (-(11 / 4 : ℝ) * (x + 5)))
        (x + 5) (9 / 4)
    Real.sqrt (Real.exp x) * |Real.exp x * deriv W (Real.exp x)| ≤ 117 / 800 := by
  let B := HighGaussianKernel.k186.realProfile
  have hp := k186_abel_profile_endpoint_sharp
  dsimp only at hp
  have he :=
    middle_principal_t_mul_deriv HighGaussianKernel.k186.realProfile
      (Real.exp (-(11 / 4 : ℝ) * (x + 5))) (x + 5) (9 / 4) (Real.exp_pos x)
  dsimp only
  rw [he, Real.sqrt_eq_rpow]
  simp only [middlePrincipalWeight, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp,
    show x + 5 - x = 5 by ring, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  let A := |(Polynomial.C (9 / 4 : ℝ) * B - B.derivative).eval 5|
  convert hp using 1
  calc
    _ =
        (Real.exp (x * (1 / 2 : ℝ)) * Real.exp (-(11 / 4 : ℝ) * (x + 5)) *
            Real.exp (x * (9 / 4 : ℝ))) *
          A :=
      by
      dsimp only [A, B]
      ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/-- The profile endpoint is at most five, by the sharper `25/32` bound. -/
theorem k186_abel_profile_endpoint :
    let B := HighGaussianKernel.k186.realProfile
    let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
    Real.exp (-(55 / 4 : ℝ)) * |Q.eval 5| ≤ 5 := by
  exact k186_abel_profile_endpoint_sharp.trans (by norm_num only)

/-- The physical Abel endpoint is at most five for each `x`, by the
sharper bound in the same coordinates. -/
theorem k186_abel_endpoint_abs_le (x : ℝ) :
    let W :=
      middlePrincipalWeight HighGaussianKernel.k186.realProfile (Real.exp (-(11 / 4 : ℝ) * (x + 5)))
        (x + 5) (9 / 4)
    Real.sqrt (Real.exp x) * |Real.exp x * deriv W (Real.exp x)| ≤ 5 := by
  exact (k186_abel_endpoint_abs_sharp x).trans (by norm_num only)

/-- An exponential-polynomial square is integrable at positive Laplace rate. -/
private theorem abel_square_integrable (P : Polynomial ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ P.eval t ^ 2 * Real.exp (-5 * t)) (Set.Ioi 0) := by
  simp only [← Polynomial.eval_pow]
  simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  apply MeasureTheory.integrable_finsetSum
  intro k _
  have h : (-1 : ℝ) < k := neg_one_lt_zero.trans_le (Nat.cast_nonneg k)
  have hi :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) h zero_lt_one
      (show (0 : ℝ) < 5 by norm_num only)
  simp only [Real.rpow_natCast, Real.rpow_one] at hi
  exact hi.const_mul _

/-- Young's inequality on a finite interval retains its local square moment.
Keeping the integral endpoints allows adjacent intervals to share one budget. -/
private theorem abel_abs_le_interval_moment (P : Polynomial ℝ) {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 < r) :
    (∫ v in a..b, Real.exp (-(11 / 4 : ℝ) * v) * |P.eval v|) ≤
      (r / 2) * (∫ v in a..b, Real.exp (-(1 / 2 : ℝ) * v)) +
        (1 / (2 * r)) * (∫ v in a..b, P.eval v ^ 2 * Real.exp (-5 * v)) := by
  let F := fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v)
  let G := fun v : ℝ ↦ P.eval v ^ 2 * Real.exp (-5 * v)
  have hF : Continuous F := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hG : Continuous G :=
    (P.continuous.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hleft : Continuous (fun v : ℝ ↦ Real.exp (-(11 / 4 : ℝ) * v) * |P.eval v|) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul P.continuous.abs
  have hp (v : ℝ) :
    Real.exp (-(11 / 4 : ℝ) * v) * |P.eval v| ≤ (r / 2) * F v + (1 / (2 * r)) * G v := by
    have h₁ : Real.exp (-(1 / 4 : ℝ) * v) ^ 2 = F v := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have h₂ : Real.exp (-(5 / 2 : ℝ) * v) ^ 2 * |P.eval v| ^ 2 = G v := by
      rw [sq_abs, pow_two (Real.exp _), ← Real.exp_add, mul_comm]
      congr 2
      ring
    have h₃ :
      Real.exp (-(1 / 4 : ℝ) * v) * Real.exp (-(5 / 2 : ℝ) * v) = Real.exp (-(11 / 4 : ℝ) * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hs :=
      sq_nonneg (r * Real.exp (-(1 / 4 : ℝ) * v) - Real.exp (-(5 / 2 : ℝ) * v) * |P.eval v|)
    calc
      _ ≤ (r ^ 2 * F v + G v) / (2 * r) := by
        apply (le_div_iff₀ (show 0 < 2 * r by positivity)).mpr
        rw [← h₁, ← h₂, ← h₃]
        nlinarith only [hs]
      _ = _ := by field_simp [hr.ne']
  have hI :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab (hleft.intervalIntegrable a b)
      (((hF.const_mul _).add (hG.const_mul _)).intervalIntegrable a b) (fun v _ ↦ hp v)
  change _ ≤ (∫ v in a..b, (r / 2) * F v + (1 / (2 * r)) * G v) at hI
  rw [intervalIntegral.integral_add ((hF.const_mul _).intervalIntegrable a b)
      ((hG.const_mul _).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  exact hI

/-- Young's inequality bounds a finite weighted absolute integral using
one full squared Laplace moment and the elementary exponential tail. -/
theorem abel_abs_le_square_moment (P : Polynomial ℝ) {a b r M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : 0 < r) (hm : (∫ v in Set.Ioi (0 : ℝ), P.eval v ^ 2 * Real.exp (-5 * v)) ≤ M) :
    (∫ v in a..b, Real.exp (-(11 / 4 : ℝ) * v) * |P.eval v|) ≤
      r * Real.exp (-(1 / 2 : ℝ) * a) + M / (2 * r) := by
  let F := fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v)
  let G := fun v : ℝ ↦ P.eval v ^ 2 * Real.exp (-5 * v)
  have hI := abel_abs_le_interval_moment P hab hr
  have hf : (∫ v in a..b, F v) ≤ 2 * F a := by
    rw [intervalIntegral.integral_of_le hab]
    have hfi := integrableOn_exp_mul_Ioi (show (-(1 / 2) : ℝ) < 0 by norm_num only) a
    refine
      (MeasureTheory.setIntegral_mono_set hfi
            (Filter.Eventually.of_forall fun v ↦ Real.exp_nonneg (-(1 / 2 : ℝ) * v))
            (Filter.Eventually.of_forall fun v (hv : v ∈ Set.Ioc a b) ↦ hv.1)).trans_eq
        ?_
    dsimp only [F]
    rw [integral_exp_mul_Ioi (by norm_num only : (-(1 / 2) : ℝ) < 0)]
    ring
  have hg : (∫ v in a..b, G v) ≤ M := by
    rw [intervalIntegral.integral_of_le hab]
    exact
      (MeasureTheory.setIntegral_mono_set (abel_square_integrable P)
            (Filter.Eventually.of_forall fun v ↦
              mul_nonneg (sq_nonneg (P.eval v)) (Real.exp_nonneg _))
            (Filter.Eventually.of_forall fun v (hv : v ∈ Set.Ioc a b) ↦ ha.trans_lt hv.1)).trans
        hm
  exact
    hI.trans
      (by
        have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ r / 2 by positivity)
        have hg' := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1 / (2 * r) by positivity)
        rw [show (r / 2) * (2 * F a) = r * F a by ring] at hf'
        exact (add_le_add hf' hg').trans_eq (by rw [one_div_mul_eq_div]))

/-- The split estimate in profile coordinates retains the endpoint cap
`117/800` when the split in the original coordinates is at least one million. -/
private theorem k186_abel_split_profile_sharp (hRH : RiemannHypothesis) {x b A C₁ C₂ K : ℝ}
    (hK : 0 ≤ K) (herror : ∀ t, 10 ^ 6 ≤ t → |anchoredError t| ≤ K * Real.sqrt t) (hb : 5 ≤ b)
    (hT : 10 ^ 6 ≤ Real.exp (x + 5 - b)) (ha : (∫ v in b..x + 5, k186AbelWeight v) ≤ A)
    (h₁ : (∫ v in (5 : ℝ)..b, k186AbelWeight v) ≤ C₁)
    (h₂ : (∫ v in (0 : ℝ)..5, k186AbelWeight v) ≤ C₂) :
    -(3 * A + K * (3 * C₁ + C₂ + 117 / 200)) ≤ k186AbelResidual x := by
  have hTX := Real.exp_le_exp.mpr (show x + 5 - b ≤ x by linarith only [hb])
  rw [show (117 / 200 : ℝ) = 4 * (117 / 800) by norm_num only]
  apply k186_abel_split_of_error hRH hT hTX hK herror (E := 117 / 800)
  have e₀ := k186_abel_integral_log (x + 5) b (x + 5)
  have e₁ := k186_abel_integral_log (x + 5) 5 b
  have e₂ := k186_abel_integral_log (x + 5) 0 5
  simp only [sub_self, Real.exp_zero] at e₀
  simp only [add_sub_cancel_right] at e₁
  simp only [sub_zero, add_sub_cancel_right] at e₂
  exact ⟨e₀.trans_le ha, e₁.trans_le h₁, e₂.trans_le h₂, k186_abel_endpoint_abs_sharp x⟩

/-- The split residual estimate can be evaluated directly in profile
coordinates. The split is valid as soon as its original coordinate is at least one million. -/
theorem k186_abel_split_profile (hRH : RiemannHypothesis) {x b A C₁ C₂ : ℝ} (hb : 5 ≤ b)
    (hT : 10 ^ 6 ≤ Real.exp (x + 5 - b)) (ha : (∫ v in b..x + 5, k186AbelWeight v) ≤ A)
    (h₁ : (∫ v in (5 : ℝ)..b, k186AbelWeight v) ≤ C₁)
    (h₂ : (∫ v in (0 : ℝ)..5, k186AbelWeight v) ≤ C₂) :
    -(3 * A + 51 / 1000 * (3 * C₁ + C₂ + 20)) ≤ k186AbelResidual x := by
  have h :=
    k186_abel_split_profile_sharp hRH (by norm_num only : (0 : ℝ) ≤ 51 / 1000)
      (fun _ ht ↦ anchored_log_error_le_large hRH ht) hb hT ha h₁ h₂
  linarith only [h]

/-- The half-rate exponential integral keeps both endpoint terms. -/
private theorem abel_half_exp_integral (a b : ℝ) :
    (∫ v in a..b, Real.exp (-(1 / 2 : ℝ) * v)) =
      2 * (Real.exp (-(1 / 2 : ℝ) * a) - Real.exp (-(1 / 2 : ℝ) * b)) := by
  have h :=
    intervalIntegral.mul_integral_comp_mul_left (a := a) (b := b) (f := Real.exp) (-(1 / 2 : ℝ))
  rw [integral_exp] at h
  linarith only [h]

/-- Seven terms of the exponential series give the split-coordinate cap. -/
private theorem abel_exp_neg_five_half_le : Real.exp (-(5 / 2 : ℝ)) ≤ 1 / 12 := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 5 / 2) 7
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
    Nat.factorial_zero, Nat.cast_mul, Nat.cast_ofNat] at hs
  rw [Real.exp_neg]
  have h : (12 : ℝ) ≤ Real.exp (5 / 2) := by linarith only [hs]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num only : (0 : ℝ) < 12) h

/-- For a split at five, the upper interval has weight three and the lower
interval has weight one. Young's inequality sums their square integrals
before charging the full Laplace moment. -/
theorem k186_abel_weighted_moment_le {b M : ℝ} (hb : 5 ≤ b) (hm : k186AbelSquare ≤ M) :
    3 * (∫ v in (5 : ℝ)..b, k186AbelWeight v) + (∫ v in (0 : ℝ)..5, k186AbelWeight v) ≤
      5 / 12 + 2 * M := by
  let G := fun v : ℝ ↦ k186AbelPoly.eval v ^ 2 * Real.exp (-5 * v)
  have hG : Continuous G :=
    (k186AbelPoly.continuous.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hg : (∫ v in (0 : ℝ)..5, G v) + (∫ v in (5 : ℝ)..b, G v) ≤ M := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable 0 5)
        (hG.intervalIntegrable 5 b),
      intervalIntegral.integral_of_le ((by norm_num only : (0 : ℝ) ≤ 5).trans hb)]
    exact
      (MeasureTheory.setIntegral_mono_set (abel_square_integrable k186AbelPoly)
            (Filter.Eventually.of_forall fun v ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            (Filter.Eventually.of_forall fun _ (hv : _ ∈ Set.Ioc (0 : ℝ) b) ↦ hv.1)).trans
        hm
  have h₁ := abel_abs_le_interval_moment k186AbelPoly hb (by norm_num only : (0 : ℝ) < 3 / 4)
  have h₂ :=
    abel_abs_le_interval_moment k186AbelPoly (by norm_num only : (0 : ℝ) ≤ 5)
      (by norm_num only : (0 : ℝ) < 1 / 4)
  change _ ≤ _ + _ * (∫ v in (5 : ℝ)..b, G v) at h₁
  change _ ≤ _ + _ * (∫ v in (0 : ℝ)..5, G v) at h₂
  rw [abel_half_exp_integral] at h₁ h₂
  simp only [mul_zero, Real.exp_zero] at h₂
  have he : Real.exp (-(1 / 2 : ℝ) * 5) ≤ 1 / 12 :=
    (show -(1 / 2 : ℝ) * 5 = -(5 / 2) by ring).symm ▸ abel_exp_neg_five_half_le
  simp only [k186AbelWeight]
  linarith only [h₁, h₂, hg, he, Real.exp_nonneg (-(1 / 2 : ℝ) * b)]

/-- The fixed physical split at `exp 14` lies in the range
of the sharper one-sided error bounds. -/
private theorem abel_split_exp_fourteen : (10 : ℝ) ^ 6 ≤ Real.exp 14 := by
  rw [show Real.exp 14 = Real.exp 1 ^ 14 by
      rw [← Real.exp_natCast_mul]; norm_num only]
  exact
    (by norm_num only : (10 : ℝ) ^ 6 ≤ (27 / 10) ^ 14).trans
      (pow_le_pow_left₀ (by norm_num only)
        ((by norm_num only : (27 / 10 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 14)

/-- Under RH, for a logarithmic cutoff at least thirty, the K186 Abel loss
is bounded by an affine function of any certified rate-five square moment cap.
The two adjacent profile intervals share that moment before the split terms are added. -/
theorem k186_abel_residual_moment_sharp (hRH : RiemannHypothesis) {x M : ℝ} (hx : 30 ≤ x)
    (hm : k186AbelSquare ≤ M) : -(1990843 / 36000000 + 3943 / 30000 * M) ≤ k186AbelResidual x := by
  let b := x + 5 - 14
  have hb : 21 ≤ b := by
    dsimp only [b]; linarith only [hx]
  have h5 : (5 : ℝ) ≤ b := (by norm_num only : (5 : ℝ) ≤ 21).trans hb
  have hT : (10 : ℝ) ^ 6 ≤ Real.exp (x + 5 - b) := by
    rw [show x + 5 - b = 14 by
        dsimp only [b]; ring]
    exact abel_split_exp_fourteen
  have he : Real.exp (-(1 / 2 : ℝ) * b) ≤ 3 / 100000 := by
    have h :=
      (middle_tail_exp_le 840 (by decide +kernel)).trans
        (Rat.cast_le.mpr (by decide +kernel : 1 / middleTailExpDen 840 ≤ 3 / 100000))
    norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] at h
    exact (Real.exp_le_exp.mpr (show -(1 / 2 : ℝ) * b ≤ -(21 / 2) by linarith only [hb])).trans h
  have ha : (∫ v in b..x + 5, k186AbelWeight v) ≤ 3 / 2000 + M / 100 := by
    have h :=
      abel_abs_le_square_moment k186AbelPoly (by linarith only [hb])
        (sub_le_self (x + 5) (by norm_num only : (0 : ℝ) ≤ 14)) (by norm_num only : (0 : ℝ) < 50) hm
    change (∫ v in b..x + 5, k186AbelWeight v) ≤ _ at h
    linarith only [h, he]
  have hc := k186_abel_weighted_moment_le h5 hm
  have h :=
    k186_abel_split_profile_sharp hRH (by norm_num only : (0 : ℝ) ≤ 3043 / 60000)
      (fun _ ht ↦ anchored_log_error_le_large_sharp hRH ht) h5 hT ha le_rfl le_rfl
  linarith only [h, hc]

/-- The original affine Abel loss bound follows from the stronger
moment estimate, since the square moment and its cap are nonnegative. -/
theorem k186_abel_residual_of_moment (hRH : RiemannHypothesis) {x M : ℝ} (hx : 30 ≤ x)
    (hm : k186AbelSquare ≤ M) : -(1481 / 8000 + 33 / 250 * M) ≤ k186AbelResidual x := by
  have hmoment : 0 ≤ k186AbelSquare :=
    MeasureTheory.integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg (-5 * v))
  have hM := hmoment.trans hm
  have h := k186_abel_residual_moment_sharp hRH hx hm
  linarith only [hM, h]

/-- At every logarithmic cutoff at least thirty, the fixed profile split
at 21 uses the certified square moment and positive signed endpoint
correction to bound the K186 Abel loss by `21/250` under RH. -/
theorem k186_abel_residual_signed_moment (hRH : RiemannHypothesis) {x : ℝ} (hx : 30 ≤ x)
    (hm : k186AbelSquare ≤ 11 / 50) : -(21 / 250 : ℝ) ≤ k186AbelResidual x := by
  have hT : (10 : ℝ) ^ 6 ≤ Real.exp (x + 5 - 21) :=
    abel_split_exp_fourteen.trans (Real.exp_le_exp.mpr (by linarith only [hx]))
  have he : Real.exp (-(1 / 2 : ℝ) * 21) ≤ 3 / 100000 := by
    have h :=
      (middle_tail_exp_le 840 (by decide +kernel)).trans
        (Rat.cast_le.mpr (by decide +kernel : 1 / middleTailExpDen 840 ≤ 3 / 100000))
    norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  have ha :=
    abel_abs_le_square_moment k186AbelPoly (by norm_num only : (0 : ℝ) ≤ 21)
      (show 21 ≤ x + 5 by linarith only [hx]) (by norm_num only : (0 : ℝ) < 50) hm
  have hc := k186_abel_weighted_moment_le (by norm_num only : (5 : ℝ) ≤ 21) hm
  have hs := k186_abel_signed_profile hRH (by norm_num only : (5 : ℝ) ≤ 21) hT
  have hcor := k186_abel_correction_pos 21 (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at hcor
  change (∫ v in (21 : ℝ)..x + 5, k186AbelWeight v) ≤ _ at ha
  linarith only [hs, ha, hc, hcor, he, k186_abel_endpoint_abs_sharp x]

/-- The certified rate-five square moment yields the improved rational
Abel loss cap `17 / 200` for each logarithmic cutoff at least thirty. -/
theorem k186_abel_residual_certified (hRH : RiemannHypothesis) {x : ℝ} (hx : 30 ≤ x)
    (hm : k186AbelSquare ≤ 11 / 50) : -(17 / 200 : ℝ) ≤ k186AbelResidual x := by
  exact
    (by norm_num only : -(17 / 200 : ℝ) ≤ -(21 / 250)).trans
      (k186_abel_residual_signed_moment hRH hx hm)

/-- The certified square moment cap gives a uniform Abel loss of `11/50`
for every logarithmic cutoff at least thirty. -/
theorem k186_abel_residual_sharp (hRH : RiemannHypothesis) {x : ℝ} (hx : 30 ≤ x)
    (hm : k186AbelSquare ≤ 11 / 50) : -(11 / 50 : ℝ) ≤ k186AbelResidual x := by
  exact
    (by norm_num only : -(11 / 50 : ℝ) ≤ -(17 / 200)).trans (k186_abel_residual_certified hRH hx hm)

/-- A rate-five square moment at most seven suffices for the original
uniform Abel loss of `6/5` at logarithmic cutoffs at least thirty. -/
theorem k186_abel_residual_of_coarse_square (hRH : RiemannHypothesis) {x : ℝ} (hx : 30 ≤ x)
    (hm : k186AbelSquare ≤ 7) : -(6 / 5 : ℝ) ≤ k186AbelResidual x := by
  have h := k186_abel_residual_of_moment hRH hx hm
  linarith only [h]

/-- The original Abel loss cap still follows from the certified moment
bound of `11/50`. -/
theorem k186_abel_residual_of_square (hRH : RiemannHypothesis) {x : ℝ} (hx : 30 ≤ x)
    (hm : k186AbelSquare ≤ 11 / 50) : -(6 / 5 : ℝ) ≤ k186AbelResidual x := by
  exact (by norm_num only : -(6 / 5 : ℝ) ≤ -(11 / 50)).trans (k186_abel_residual_sharp hRH hx hm)

/-- Three fixed profile-coordinate caps and the signed correction give
a sharper bound for the far Abel residual. -/
private theorem k186_abel_signed_of_caps (hRH : RiemannHypothesis) {x : ℝ} (hx : 60 ≤ x)
    (h :
      let B := HighGaussianKernel.k186.realProfile
      let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
      let D := Polynomial.C (9 / 4 : ℝ) * Q - Q.derivative
      let f := fun v ↦ Real.exp (-(11 / 4 : ℝ) * v) * |D.eval v|
      (∫ v in (35 : ℝ)..65, f v) ≤ 2299 ∧
        (∫ v in (5 : ℝ)..35, f v) ≤ 59000 ∧ (∫ v in (0 : ℝ)..5, f v) ≤ 67000) :
    -19200 ≤ k186AbelResidual x := by
  obtain ⟨hhead, h₁, h₂⟩ := h
  have hz : 65 ≤ x + 5 := by linarith only [hx]
  let B := HighGaussianKernel.k186.realProfile
  let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
  let D := Polynomial.C (9 / 4 : ℝ) * Q - Q.derivative
  let f := fun v : ℝ ↦ Real.exp (-(11 / 4 : ℝ) * v) * |D.eval v|
  have hcont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul D.continuous.abs
  have htail : (∫ v in (65 : ℝ)..x + 5, f v) ≤ 1 := k186_abel_tail_le_one hz
  have h₀ : (∫ v in (35 : ℝ)..x + 5, f v) ≤ 2300 := by
    rw [←
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 35 65)
        (hcont.intervalIntegrable 65 (x + 5))]
    change (∫ v in (35 : ℝ)..65, f v) ≤ 2299 at hhead
    linarith only [hhead, htail]
  have he :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2)
      ((by norm_num only : (2 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 30
  rw [← Real.exp_natCast_mul] at he
  norm_num only [Nat.cast_ofNat, mul_one] at he
  have hT : (10 : ℝ) ^ 6 ≤ Real.exp (x + 5 - 35) :=
    ((by norm_num only : (10 : ℝ) ^ 6 ≤ 1073741824).trans he).trans
      (Real.exp_le_exp.mpr (by linarith only [hx]))
  have hs := k186_abel_signed_profile hRH (by norm_num only : (5 : ℝ) ≤ 35) hT
  dsimp only [k186AbelWeight, k186AbelPoly] at hs
  have hcor := k186_abel_correction_pos 35 (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at hcor
  linarith only [hs, h₀, h₁, h₂, k186_abel_endpoint_abs_le x, hcor]

/-- Three fixed profile-coordinate caps give the original far Abel bound. -/
theorem k186_abel_residual_of_profile (hRH : RiemannHypothesis) {x : ℝ} (hx : 60 ≤ x)
    (h :
      let B := HighGaussianKernel.k186.realProfile
      let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
      let D := Polynomial.C (9 / 4 : ℝ) * Q - Q.derivative
      let f := fun v ↦ Real.exp (-(11 / 4 : ℝ) * v) * |D.eval v|
      (∫ v in (35 : ℝ)..65, f v) ≤ 2299 ∧
        (∫ v in (5 : ℝ)..35, f v) ≤ 59000 ∧ (∫ v in (0 : ℝ)..5, f v) ≤ 67000) :
    -19798 ≤ k186AbelResidual x :=
  (by norm_num only : (-19798 : ℝ) ≤ -19200).trans (k186_abel_signed_of_caps hRH hx h)

/-- The checked signed profile improves the unconditional-in-moments K186
Abel loss on the far ray, under RH. -/
theorem k186_abel_residual_signed_far (hRH : RiemannHypothesis) {x : ℝ} (hx : 60 ≤ x) :
    -19200 ≤ k186AbelResidual x :=
  k186_abel_signed_of_caps hRH hx k186_abel_finite_caps

/-- The checked finite integrals give the required Abel residual on the
entire far ray. -/
theorem k186_abel_residual_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 60 ≤ x) :
    -19798 ≤ k186AbelResidual x := by
  exact (by norm_num only : (-19798 : ℝ) ≤ -19200).trans (k186_abel_residual_signed_far hRH hx)

/-- In the K186 far range, the only remaining numerical hypotheses are
the caps on the main and variation charges of the compensation. -/
theorem uniform_k186_far_caps_raw {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 30000000000000 ≤ Real.log n)
    (hI : Real.exp (5 / 2) * highCompensationMain .k186 ≤ 13765063832627 / 500000000000000000)
    (hV : highCompensationVariation .k186 ≤ 1 / 4) :
    HasRejectingPrime n ((gaussianK186FarScale * Real.log n) ^ 2) := by
  apply uniform_k186_far_abel_raw hn ho hu hGRH hL hI hV
  apply k186_abel_residual_le hGRH.riemann
  have hz := k186_gamma_far_domain hL
  linarith only [hz]

/-- The raw far witness also lies within the Gaussian cutoff. -/
theorem uniform_k186_far_of_comp_caps {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 30000000000000 ≤ Real.log n)
    (hI : Real.exp (5 / 2) * highCompensationMain .k186 ≤ 13765063832627 / 500000000000000000)
    (hV : highCompensationVariation .k186 ≤ 1 / 4) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  exact
    (uniform_k186_far_caps_raw hn ho hu hGRH hL hI hV).mono
      (gaussian_k186_far_cutoff (by linarith only [hL]))

/-- The far proof can consume integer caps on the two compensation charges.
Their common scale is the scale of the existing compensation ticks. -/
theorem uniform_k186_far_of_comp_ticks {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 30000000000000 ≤ Real.log n)
    (hI : (highCompensationChargeTicks .k186).1 ≤ 225981049151000)
    (hV : (highCompensationChargeTicks .k186).2 ≤ 25000000000000000000) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  have hI' := (Int.cast_le (R := ℝ)).mpr hI
  have hV' := (Int.cast_le (R := ℝ)).mpr hV
  simp only [Int.cast_ofNat] at hI' hV'
  refine
    uniform_k186_far_of_comp_caps hn ho hu hGRH hL
      (k186_scaled_comp_of_cap
        ((high_comp_main_le_ticks .k186).trans (div_le_div_of_nonneg_right hI' (by norm_num only))))
      ?_
  exact
    (high_compensation_variation_sum_le .k186).trans
      ((div_le_div_of_nonneg_right hV' (by norm_num only : (0 : ℝ) ≤ 10 ^ 20)).trans_eq
        (by norm_num only))

end PseudoPrime.PrimeTestBounds.MillerRabin
