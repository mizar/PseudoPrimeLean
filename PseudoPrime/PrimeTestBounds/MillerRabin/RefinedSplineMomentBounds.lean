/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineBaseMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineBaseMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import PseudoPrime.Analysis.BernsteinCompensation
import PseudoPrime.Analysis.BernsteinMoments
import PseudoPrime.Analysis.ExponentialFixedPointBounds

/-! # Rational bounds for the four refined spline moments -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Odd Taylor truncations minorize a decaying exponential for nonnegative
arguments, since the next derivative has even order. -/
private theorem odd_taylor_le_exp_decay {s t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 2), ((-s) ^ j / (j.factorial : ℝ)) * t ^ j) ≤
      Real.exp (-s * t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [mul_zero, Real.exp_zero, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, zero_add, le_refl]
  let f := fun x : ℝ ↦ Real.exp (-s * x)
  have hf : ContDiff ℝ ⊤ f := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hne : (0 : ℝ) ≠ t := ht.ne
  obtain ⟨x, _, hx⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2 * m + 1) hne (hf.of_le le_top).contDiffOn
  have hr :
    0 ≤
      iteratedDeriv (2 * m + 1 + 1) f x * (t - 0) ^ (2 * m + 1 + 1) /
        (((2 * m + 1 + 1 : ℕ).factorial : ℝ)) := by
    rw [show iteratedDeriv (2 * m + 1 + 1) f = _ from iteratedDeriv_exp_const_mul _ _, sub_zero,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
    exact
      div_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le)
          (pow_nonneg ht.le _))
        (Nat.cast_nonneg _)
  have hb := sub_nonneg.mp (hr.trans_eq hx.symm)
  rw [taylor_within_apply] at hb
  refine (Finset.sum_congr rfl (fun j _ ↦ ?_)).le.trans hb
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) (hf.of_le le_top).contDiffAt
      (Set.left_mem_uIcc)]
  rw [show iteratedDeriv j f = _ from iteratedDeriv_exp_const_mul _ _]
  simp only [sub_zero, smul_eq_mul, mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv]
  ring

/-- The exponential moment of Bernstein basis index `i` in a unit cell. -/
noncomputable def refinedWeightedMoment (i : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.exp (-(1 / 20480 : ℝ) * t) * ((Nat.choose 3 i : ℝ) * t ^ i * (1 - t) ^ (3 - i))

/-- The rational sum obtained by integrating the first `n` exponential
Taylor terms against Bernstein basis index `i` of degree three. -/
def refinedMomentTrunc (i n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n,
    ((-1 / 20480 : ℚ) ^ j / (j.factorial : ℚ)) *
      ((Nat.choose 3 i : ℚ) / ((3 + j).choose (i + j) : ℚ) / ((3 + j : ℕ) + 1))

/-- The moment tuple used by the coarse cell evaluation has exactly the
four basis moments to which the Taylor comparison applies. -/
theorem refined_base_moments_eq :
    refinedBaseMoments =
      (refinedWeightedMoment 0, refinedWeightedMoment 1, refinedWeightedMoment 2,
        refinedWeightedMoment 3) := by
  simp only [refinedBaseMoments, refinedWeightedMoment]
  norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, pow_zero, pow_one, mul_one, one_mul,
    neg_div, neg_mul]
  simp only [show ∀ t : ℝ, 1 / 20480 * t = t / 20480 from fun t ↦ by ring]

/-- Exact integration of a finite Taylor polynomial against a cubic
Bernstein basis term gives the rational certificate. -/
private theorem refined_integral_moment_trunc {i : ℕ} (hi : i ≤ 3) (n : ℕ) :
    (∫ t in (0 : ℝ)..1,
        (∑ j ∈ Finset.range n, ((-1 / 20480 : ℝ) ^ j / (j.factorial : ℝ)) * t ^ j) *
          ((Nat.choose 3 i : ℝ) * t ^ i * (1 - t) ^ (3 - i))) =
      (refinedMomentTrunc i n : ℝ) := by
  simp only [Finset.sum_mul, refinedMomentTrunc, Rat.cast_sum, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one, Rat.cast_add]
  have hf (j : ℕ) :
    Continuous
      (fun t : ℝ ↦
        ((-1 / 20480 : ℝ) ^ j / (j.factorial : ℝ)) *
          (t ^ j * ((Nat.choose 3 i : ℝ) * (t ^ i * (1 - t) ^ (3 - i))))) := by
    fun_prop
  simp only [show ∀ a b c : ℝ, a * b * c = a * (b * c) from mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hf j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  exact
    congrArg (((-1 / 20480 : ℝ) ^ j / (j.factorial : ℝ)) * ·)
      (by simpa only [mul_assoc] using PseudoPrime.Analysis.bernstein_basis_moment 3 i j hi)

/-- The odd and even truncations used in Appendix A enclose each of the
four true exponential moments. These are the degree 21 and 20 sums. -/
theorem refined_weighted_moment_bounds {i : ℕ} (hi : i ≤ 3) (m : ℕ) :
    (refinedMomentTrunc i (2 * m + 2) : ℝ) ≤ refinedWeightedMoment i ∧
      refinedWeightedMoment i ≤ (refinedMomentTrunc i (2 * m + 1) : ℝ) := by
  let P (t : ℝ) := (Nat.choose 3 i : ℝ) * t ^ i * (1 - t) ^ (3 - i)
  let T (n : ℕ) (t : ℝ) := ∑ j ∈ Finset.range n, ((-1 / 20480 : ℝ) ^ j / (j.factorial : ℝ)) * t ^ j
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ P t :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _))
      (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have hT (n : ℕ) : Continuous (fun t ↦ T n t * P t) := by
    dsimp only [T, P]; fun_prop
  have hF : Continuous (fun t ↦ Real.exp (-(1 / 20480 : ℝ) * t) * P t) := by
    dsimp only [P]
    fun_prop
  constructor
  · rw [← refined_integral_moment_trunc hi (2 * m + 2), refinedWeightedMoment]
    exact
      intervalIntegral.integral_mono_on zero_le_one ((hT (2 * m + 2)).intervalIntegrable 0 1)
        (hF.intervalIntegrable 0 1)
        (fun t ht ↦
          mul_le_mul_of_nonneg_right
            (by simpa only [neg_div] using odd_taylor_le_exp_decay (s := 1 / 20480) ht.1 m)
            (hp t ht))
  · rw [← refined_integral_moment_trunc hi (2 * m + 1), refinedWeightedMoment]
    exact
      intervalIntegral.integral_mono_on zero_le_one (hF.intervalIntegrable 0 1)
        ((hT (2 * m + 1)).intervalIntegrable 0 1)
        (fun t ht ↦
          mul_le_mul_of_nonneg_right
            (by
              simpa only [neg_div] using
                PseudoPrime.Analysis.exp_decay_le_even_taylor (s := 1 / 20480) (by norm_num only)
                  ht.1 m)
            (hp t ht))

/-- The lower endpoint is selected according to the sign of the control.
Negative controls use the upper moment bound. -/
def refinedMomentProductLower (a : ℚ) (i : ℕ) : ℚ :=
  a * (if 0 ≤ a then refinedMomentTrunc i 22 else refinedMomentTrunc i 21)

/-- The signed rational product is a lower bound on the actual weighted
contribution of the Bernstein control. -/
theorem refined_moment_product_lower (a : ℚ) {i : ℕ} (hi : i ≤ 3) :
    (refinedMomentProductLower a i : ℝ) ≤ (a : ℝ) * refinedWeightedMoment i := by
  obtain ⟨hl, hu⟩ := refined_weighted_moment_bounds hi 10
  unfold refinedMomentProductLower
  rw [Rat.cast_mul]
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha]
    exact mul_le_mul_of_nonneg_left hl ((Rat.cast_nonneg (K := ℝ)).mpr ha)
  · rw [ite_eq_right ha]
    exact mul_le_mul_of_nonpos_left hu ((Rat.cast_nonpos (K := ℝ)).mpr (le_of_not_ge ha))

/-- Left endpoint weights form a geometric sequence. This factors the
single common weight from the signed sum over the entire grid. -/
theorem refined_conv_knot_exp (j : ℕ) :
    Real.exp (-refinedConvKnot j / 2) = Real.exp (13 / 4) * Real.exp (-(1 / 20480 : ℝ)) ^ j := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add, refinedConvKnot]
  congr 1
  ring

/-- The rational lower score before multiplying by the left endpoint
weight and applying the grid and height scales. -/
def refinedBaseMomentScore (clip : Bool) (j : ℕ) : ℚ :=
  let (a, b, c, d) := refinedSplineControls j
  let C (x : ℚ) := if clip then min x (-x / 3) else x
  refinedMomentProductLower (C a) 0 + refinedMomentProductLower (C b) 1 +
    refinedMomentProductLower (C c) 2 +
    refinedMomentProductLower (C d) 3

/-- Replacing the four moments by sign-aware rational endpoints gives a
lower bound for each cell integral. -/
theorem refined_base_moment_score_le (clip : Bool) (j : ℕ) :
    Real.exp (-refinedConvKnot j / 2) * (refinedBaseMomentScore clip j : ℝ) /
        (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      refinedBaseCell clip j := by
  have he := refined_base_cell_eval clip j
  rw [refined_base_moments_eq] at he
  unfold refinedBaseMomentScore
  rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
  rw [hc] at he
  dsimp only at he ⊢
  rw [he]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let C (x : ℚ) := if clip then min x (-x / 3) else x
  have hC (x : ℤ) : ((C x : ℚ) : ℝ) = (if clip then splineLowerControl (x : ℝ) else (x : ℝ)) := by
    cases clip <;>
      simp only [C, Bool.false_eq_true, ite_false, ite_true, Rat.cast_min, Rat.cast_intCast,
        Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, splineLowerControl]
  have hb (x : ℤ) {i : ℕ} (hi : i ≤ 3) := refined_moment_product_lower (C x) hi
  simp only [Rat.cast_add]
  have h₀ := hb a (by decide : 0 ≤ 3)
  have h₁ := hb b (by decide : 1 ≤ 3)
  have h₂ := hb c (by decide : 2 ≤ 3)
  have h₃ := hb d (by decide : 3 ≤ 3)
  rw [hC] at h₀ h₁ h₂ h₃
  exact add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃

/-- If both endpoints of the exponential weight are certified, the sign
of the rational moment score selects the endpoint for the cell lower bound. -/
theorem refined_base_cell_rational_le (clip : Bool) (j : ℕ) {lo hi : ℚ}
    (hl : (lo : ℝ) ≤ Real.exp (-refinedConvKnot j / 2))
    (hu : Real.exp (-refinedConvKnot j / 2) ≤ (hi : ℝ)) :
    (((if 0 ≤ refinedBaseMomentScore clip j then lo else hi) * refinedBaseMomentScore clip j : ℚ) :
          ℝ) /
        (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      refinedBaseCell clip j := by
  refine le_trans ?_ (refined_base_moment_score_le clip j)
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  rw [Rat.cast_mul]
  by_cases h : 0 ≤ refinedBaseMomentScore clip j
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hl ((Rat.cast_nonneg (K := ℝ)).mpr h)
  · rw [ite_eq_right h]
    exact mul_le_mul_of_nonpos_right hu ((Rat.cast_nonpos (K := ℝ)).mpr (le_of_not_ge h))

/-- Sum the signed cell scores with outward rational weight bounds. Only
cells before zero use clipped controls. -/
def refinedBaseRationalSum (lo hi : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range 578560,
    let s := refinedBaseMomentScore (decide (j < 66560)) j
    (if 0 ≤ s then lo j else hi j) * s

/-- A certificate for the geometric weights turns the rational cell sum
into a lower bound on the actual untranslated mass. -/
theorem refined_base_rational_sum_le (lo hi : ℕ → ℚ)
    (hl : ∀ j < 578560, (lo j : ℝ) ≤ Real.exp (-refinedConvKnot j / 2))
    (hu : ∀ j < 578560, Real.exp (-refinedConvKnot j / 2) ≤ (hi j : ℝ)) :
    (refinedBaseRationalSum lo hi : ℝ) / (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 := by
  apply le_trans _ refined_base_mass_lower
  unfold refinedBaseRationalSum
  rw [Rat.cast_sum, Finset.sum_div, show 578560 = 66560 + 512000 by rfl, Finset.sum_range_add]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hb : j < 578560 := hj'.trans (by decide)
    simpa only [decide_eq_true hj'] using
      refined_base_cell_rational_le (decide (j < 66560)) j (hl j hb) (hu j hb)
  · apply Finset.sum_le_sum
    intro j hj
    have hb : 66560 + j < 578560 := Nat.add_lt_add_left (Finset.mem_range.mp hj) _
    have he : ¬66560 + j < 66560 := not_lt_of_ge (Nat.le_add_right _ _)
    simpa only [decide_eq_false he] using
      refined_base_cell_rational_le (decide (66560 + j < 66560)) (66560 + j) (hl _ hb) (hu _ hb)

/-- The left endpoint weight lower bound uses a positive Taylor truncation
at the first knot and an odd truncation for the geometric ratio. -/
def refinedBaseWeightLower (j : ℕ) : ℚ :=
  splineExpTaylor (13 / 4) 41 * splineExpTaylor (-1 / 20480) 22 ^ j

/-- The left endpoint weight upper bound uses the geometric tail estimate
at the first knot and an even truncation for the geometric ratio. -/
def refinedBaseWeightUpper (j : ℕ) : ℚ :=
  (splineExpTaylor (13 / 4) 41 + (13 / 4) ^ 41 / (41 : ℕ).factorial * 2) *
    splineExpTaylor (-1 / 20480) 21 ^ j

/-- The two rational geometric weights enclose every exact endpoint
weight, including the endpoints of the last positive-side cells. -/
theorem refined_base_weight_bounds (j : ℕ) :
    (refinedBaseWeightLower j : ℝ) ≤ Real.exp (-refinedConvKnot j / 2) ∧
      Real.exp (-refinedConvKnot j / 2) ≤ (refinedBaseWeightUpper j : ℝ) := by
  have h₀ : (splineExpTaylor (13 / 4) 41 : ℝ) ≤ Real.exp (13 / 4 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spline_exp_taylor_le (v := 13 / 4) (by norm_num only) 41
  have h₁ :
    Real.exp (13 / 4 : ℝ) ≤
      ((splineExpTaylor (13 / 4) 41 + (13 / 4) ^ 41 / (41 : ℕ).factorial * 2 : ℚ) : ℝ) := by
    simpa only [splineExpTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul] using
      PseudoPrime.Analysis.exp_le_taylor_add_two_next (x := 13 / 4) (n := 41) (by norm_num only)
        (by norm_num only)
  have hr₀ : (splineExpTaylor (-1 / 20480) 22 : ℝ) ≤ Real.exp (-(1 / 20480 : ℝ)) := by
    simpa only [splineExpTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one, one_pow, mul_one, neg_div, Nat.reduceMul,
      Nat.reduceAdd] using odd_taylor_le_exp_decay (s := 1 / 20480) (t := 1) zero_le_one 10
  have hr₁ : Real.exp (-(1 / 20480 : ℝ)) ≤ (splineExpTaylor (-1 / 20480) 21 : ℝ) := by
    simpa only [splineExpTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one, one_pow, mul_one, neg_div, Nat.reduceMul,
      Nat.reduceAdd] using
      PseudoPrime.Analysis.exp_decay_le_even_taylor (s := 1 / 20480) (t := 1) (by norm_num only)
        zero_le_one 10
  have hrpos : (0 : ℝ) ≤ (splineExpTaylor (-1 / 20480) 22 : ℝ) :=
    (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel)
  rw [refined_conv_knot_exp]
  simp only [refinedBaseWeightLower, refinedBaseWeightUpper, Rat.cast_mul, Rat.cast_pow]
  exact
    ⟨mul_le_mul h₀ (pow_le_pow_left₀ hrpos hr₀ _) (pow_nonneg hrpos _) (Real.exp_pos _).le,
      mul_le_mul h₁ (pow_le_pow_left₀ (Real.exp_pos _).le hr₁ _) (pow_nonneg (Real.exp_pos _).le _)
        ((Real.exp_pos _).le.trans h₁)⟩

/-- The entire coarse mass has a closed rational lower certificate, with
the size of its numerical sum left to the computational check. -/
theorem refined_base_certified_sum_le :
    (refinedBaseRationalSum refinedBaseWeightLower refinedBaseWeightUpper : ℝ) /
        (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 :=
  refined_base_rational_sum_le _ _ (fun j _ ↦ (refined_base_weight_bounds j).1)
    (fun j _ ↦ (refined_base_weight_bounds j).2)

end PseudoPrime.PrimeTestBounds.MillerRabin
