/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleComparison
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhase

/-! # Phase savings for triangular averages -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The selected critical-line ordinates, each counted once with its
conjugate, contribute this amount to the absolute reciprocal majorant. -/
@[expose]
noncomputable def triangleMass {n : ℕ} (g : Fin n → ℝ) (a : ℝ) : ℝ :=
  ∑ i, 2 * Analysis.triangleModulus (a * g i) / g i

/-- The finite phase input consists of distinct positive critical-line
zeros, a reciprocal lower bound, a height budget and a uniform signed
phase estimate. No assertion of simplicity or completeness is required. -/
@[expose]
def TrianglePhaseData {n : ℕ} (g : Fin n → ℝ) : Prop :=
  StrictMono g ∧
    (∀ i, 0 < g i) ∧
    (∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) ∧
    3.13 ≤ (∑ i, 2 / g i) ∧
    (∑ i, 2 * g i) ≤ 186000 ∧ ∀ z : ℝ, 13 ≤ z → z ≤ 761 → |zeroHeadPhase g z| ≤ 1.001

/-- Apply the quadratic lower bound to each member of the selected
set before summing. The loss is proportional to the sum of heights. -/
theorem triangle_mass_lower {n : ℕ} {g : Fin n → ℝ} (hg : TrianglePhaseData g) (a : ℝ) :
    3.13 - a ^ 2 / 36 * 186000 ≤ triangleMass g a := by
  obtain ⟨_, hp, _, hr, hh, _⟩ := hg
  apply
    (sub_le_sub hr
        (mul_le_mul_of_nonneg_left hh (div_nonneg (sq_nonneg a) (by norm_num only)))).trans
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [div_sub' (hp i).ne']
  apply div_le_div_of_nonneg_right _ (hp i).le
  linarith only [Analysis.triangleModulus_lower (a * g i)]

/-- Above 20 the width is at most 0.0005. A tangent at ten gives a
linear lower bound for the exponential that works on the full half-line. -/
private theorem scale_from_twenty {L t : ℝ} (hl : 20 ≤ L) (hu : t + 2 ≤ L) :
    triangleScale L t ≤ 0.0005 := by
  have he :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 10
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at he
  have hb :=
    mul_le_mul he (Real.add_one_le_exp (L / 2 - 10)) (by linarith only [hl]) (Real.exp_pos _).le
  rw [← Real.exp_add, add_sub_cancel] at hb
  unfold triangleScale
  apply (div_le_iff₀ (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _))).mpr
  linarith only [hb, hl, hu,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.exp_pos (L / 2)).le]

/-- The signed selected phase in a forward or backward average, before
normalization. The signed displacement b may be positive or negative. -/
@[expose]
noncomputable def trianglePhaseAverage {n : ℕ} (g : Fin n → ℝ) (L b : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, 2 * (1 - v) * zeroHeadPhase g (L + b * v)

/-- The phase bound on [13,761] applies throughout both triangular
averages, because the displaced logarithm stays in that range. -/
theorem triangle_phase_average_le {n : ℕ} {g : Fin n → ℝ} (hg : TrianglePhaseData g) {L b : ℝ}
    (hl : 13.815 ≤ L) (hu : L ≤ 760) (hb : |b| ≤ 0.0066) :
    |trianglePhaseAverage g L b| ≤ 1.001 := by
  have hw (v : ℝ) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    ‖2 * (1 - v) * zeroHeadPhase g (L + b * v)‖ ≤ 2 * (1 - v) * 1.001 := by
    have hs := mul_le_mul hb hv.2 (le_of_lt hv.1) (by norm_num only)
    rw [← abs_of_nonneg hv.1.le] at hs
    have hd : |b * v| ≤ 0.0066 := by
      rw [abs_mul]; linarith only [hs]
    have he :=
      hg.2.2.2.2.2 (L + b * v) (by linarith only [hl, (abs_le.mp hd).1])
        (by linarith only [hu, (abs_le.mp hd).2])
    have hp := mul_nonneg two_pos.le (sub_nonneg.mpr hv.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left he hp
  have hc : Continuous (fun v : ℝ ↦ 2 * (1 - v) * 1.001) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).mul continuous_const
  have hi : (∫ v in (0 : ℝ)..1, 2 * (1 - v) * 1.001) = 1.001 := by
    have hd (v : ℝ) : HasDerivAt (fun u ↦ (2 * u - u ^ 2) * 1.001) (2 * (1 - v) * 1.001) v := by
      convert (((hasDerivAt_id' v).const_mul 2).sub (hasDerivAt_pow 2 v)).mul_const 1.001 using 1
      norm_num only [Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v) (hc.intervalIntegrable _ _)]
    norm_num only
  rw [trianglePhaseAverage, ← Real.norm_eq_abs]
  apply le_trans _ hi.le
  exact
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hw)
      (hc.intervalIntegrable _ _)

/-- The absolute mass minus the signed triangular phase yields 1.90
below 20 and 2.12 through 760 for either sign of the displacement. -/
theorem triangle_phase_credit {n : ℕ} {g : Fin n → ℝ} (hg : TrianglePhaseData g) {L t b : ℝ}
    (hl : 13.815 ≤ L) (hu : L ≤ 760) (ht : t + 2 ≤ L) (hb : |b| = triangleScale L t)
    (ha : triangleScale L t ≤ 0.0066) :
    triangleCredit L ≤ triangleMass g (triangleScale L t) - |trianglePhaseAverage g L b| := by
  have hs := triangle_phase_average_le hg hl hu (hb.trans_le ha)
  have hm := triangle_mass_lower hg (triangleScale L t)
  have hp := (abs_nonneg b).trans_eq hb
  unfold triangleCredit
  rw [ite_eq_left hu]
  split_ifs with h
  · linarith only [hs, hm, pow_le_pow_left₀ hp ha 2]
  · have hx := scale_from_twenty (le_of_not_gt h) ht
    linarith only [hs, hm, pow_le_pow_left₀ hp hx 2]

/-- The normalized explicit-formula budget with the selected pairs
retained in the signed phase. The displacement b equals either ±a. -/
@[expose]
noncomputable def triangleWindowCost {n : ℕ} (g : Fin n → ℝ) (L t b : ℝ) : ℝ :=
  let a := triangleScale L t
  t / (2 * Real.pi) * Real.exp (2 * a / 3) +
    Real.exp (a / 6) *
      ((∑' ρ, triangleZeroWeight a ρ) - triangleMass g a + |trianglePhaseAverage g L b|) +
    2 / Real.exp (L / 2)

/-- The empty selection uses the absolute series alone, with no phase
requirement at high logarithmic heights. -/
theorem triangle_cost_empty (g : Fin 0 → ℝ) (L t b : ℝ) :
    let a := triangleScale L t
    triangleWindowCost g L t b =
      t / (2 * Real.pi) * Real.exp (2 * a / 3) + Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
        2 / Real.exp (L / 2) := by
  simp only [triangleWindowCost, triangleMass, trianglePhaseAverage, zeroHeadPhase,
    Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re, mul_zero, sub_zero,
    intervalIntegral.integral_zero, abs_zero, add_zero]

/-- Through height 760 the phase saving persists after multiplication
by exp(a/6), since this factor is at least one. -/
theorem triangle_cost_le {n : ℕ} {g : Fin n → ℝ} (hg : TrianglePhaseData g) {L t b : ℝ}
    (hl : 13.815 ≤ L) (hu : L ≤ 760) (ht : t + 2 ≤ L) (hb : |b| = triangleScale L t)
    (ha : triangleScale L t ≤ 0.0066) :
    let a := triangleScale L t
    triangleWindowCost g L t b ≤
      t / (2 * Real.pi) * Real.exp (2 * a / 3) + Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
          2 / Real.exp (L / 2) -
        triangleCredit L := by
  have hc := triangle_phase_credit hg hl hu ht hb ha
  have he :=
    Real.one_le_exp (div_nonneg ((abs_nonneg b).trans_eq hb) (by norm_num only : (0 : ℝ) ≤ 6))
  have hp : 0 ≤ triangleCredit L := by
    unfold triangleCredit
    split_ifs <;> norm_num only
  have h := mul_le_mul he hc hp (Real.exp_pos _).le
  dsimp only [triangleWindowCost]
  linarith only [h]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
