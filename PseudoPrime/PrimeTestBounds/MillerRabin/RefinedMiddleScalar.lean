/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalarShape
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalarShape
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar comparison at the refined global Miller–Rabin coefficient -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private noncomputable def midExp24 (x : ℝ) : ℝ :=
  Finset.sum (Finset.range 24) (fun m ↦ x ^ m / (Nat.factorial m : ℝ))

private noncomputable def midExpError (x : ℝ) : ℝ :=
  |x| ^ 24 * ((25 : ℝ) / ((Nat.factorial 24 : ℝ) * 24))

private theorem mid_exp_upper {x u : ℝ} (hx : |x| ≤ 1) (h : midExp24 x + midExpError x ≤ u) :
    Real.exp x ≤ u := by
  have h0 := (abs_le.mp (Real.exp_bound (n := 24) hx (by decide))).2
  change Real.exp x - midExp24 x ≤ midExpError x at h0
  linarith only [h0, h]

private theorem mid_exp_lower {x l : ℝ} (hx : |x| ≤ 1) (h : l ≤ midExp24 x - midExpError x) :
    l ≤ Real.exp x := by
  have h0 := (abs_le.mp (Real.exp_bound (n := 24) hx (by decide))).1
  change -midExpError x ≤ Real.exp x - midExp24 x at h0
  linarith only [h0, h]

private theorem mid_log_left : (4.04502125 : ℝ) ≤ Real.log 57.1124 := by
  apply (Real.le_log_iff_exp_le (by norm_num only)).mpr
  let x : ℝ := 4.04502125 / 8
  have hx : 0 ≤ x := by norm_num only [x]
  have h :=
    mid_exp_upper (x := x) (u := 1.658025864233909353)
      (by
        rw [abs_of_nonneg hx]; norm_num only [x])
      (by
        rw [midExpError, abs_of_nonneg hx]
        norm_num only [x, midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  calc
    _ = Real.exp ((8 : ℕ) * x) := congrArg Real.exp (by norm_num only [x])
    _ = Real.exp x ^ 8 := Real.exp_natCast_mul 8 x
    _ ≤ (1.658025864233909353 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h 8
    _ ≤ _ := by norm_num only

private theorem mid_log_right_lo : (4.04502300 : ℝ) ≤ Real.log 57.1125 := by
  apply (Real.le_log_iff_exp_le (by norm_num only)).mpr
  let x : ℝ := 4.04502300 / 8
  have hx : 0 ≤ x := by norm_num only [x]
  have h :=
    mid_exp_upper (x := x) (u := 1.658026226927106824)
      (by
        rw [abs_of_nonneg hx]; norm_num only [x])
      (by
        rw [midExpError, abs_of_nonneg hx]
        norm_num only [x, midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  calc
    _ = Real.exp ((8 : ℕ) * x) := congrArg Real.exp (by norm_num only [x])
    _ = Real.exp x ^ 8 := Real.exp_natCast_mul 8 x
    _ ≤ (1.658026226927106824 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h 8
    _ ≤ _ := by norm_num only

private theorem mid_log_right_hi : Real.log 57.1125 ≤ (4.04502301 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num only)).mpr
  let x : ℝ := 4.04502301 / 8
  have hx : 0 ≤ x := by norm_num only [x]
  have h :=
    mid_exp_lower (x := x) (l := 1.658026228999639608)
      (by
        rw [abs_of_nonneg hx]; norm_num only [x])
      (by
        rw [midExpError, abs_of_nonneg hx]
        norm_num only [x, midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  calc
    _ ≤ (1.658026228999639608 : ℝ) ^ 8 := by norm_num only
    _ ≤ Real.exp x ^ 8 := pow_le_pow_left₀ (by norm_num only) h 8
    _ = Real.exp ((8 : ℕ) * x) := (Real.exp_natCast_mul 8 x).symm
    _ = _ := congrArg Real.exp (by norm_num only [x])

private theorem mid_exp_left_hi : Real.exp (-(57.1124 : ℝ) / 2) ≤ 0.0000000000003964605 := by
  let x : ℝ := -57.1124 / 64
  have hx : x ≤ 0 := by norm_num only [x]
  have h :=
    mid_exp_upper (x := x) (u := 0.409679042098750258)
      (by
        rw [abs_of_nonpos hx]; norm_num only [x])
      (by
        rw [midExpError, abs_of_nonpos hx]
        norm_num only [x, midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  calc
    _ = Real.exp ((32 : ℕ) * x) := congrArg Real.exp (by norm_num only [x])
    _ = Real.exp x ^ 32 := Real.exp_natCast_mul 32 x
    _ ≤ (0.409679042098750258 : ℝ) ^ 32 := pow_le_pow_left₀ (Real.exp_pos _).le h 32
    _ ≤ _ := by norm_num only

private theorem mid_a_lower : (0.05455035674474712633 : ℝ) ≤ refinedMidScalarA := by
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [Real.pi_lt_d20]

private theorem mid_a_upper : refinedMidScalarA ≤ (0.05455035674474712634 : ℝ) := by
  apply (div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [Real.pi_gt_d20]

private noncomputable def midK (s ell : ℝ) : ℝ :=
  2 * s - ell - 1 - s * (s - ell) / 2

private theorem mid_slope_eq (s : ℝ) :
    refinedMidTailSlope s =
      76.71 - 156 * Real.exp (-s / 2) + refinedMidScalarA * midK s (Real.log s) := by
  unfold refinedMidTailSlope refinedMidTailFactor midK
  ring

private theorem mid_slope_left_pos : 0 < refinedMidTailSlope 57.1124 := by
  rw [mid_slope_eq]
  have hk : midK 57.1124 4.04502125 ≤ midK 57.1124 (Real.log 57.1124) := by
    unfold midK
    linarith only [mid_log_left]
  have hA : 0 ≤ refinedMidScalarA :=
    (by norm_num only : (0 : ℝ) ≤ 0.05455035674474712633).trans mid_a_lower
  have hp :=
    (mul_le_mul_of_nonpos_right mid_a_upper
          (by norm_num only [midK] : midK 57.1124 4.04502125 ≤ 0)).trans
      (mul_le_mul_of_nonneg_left hk hA)
  unfold midK at hp ⊢
  nlinarith only [hp, mid_exp_left_hi]

private theorem mid_slope_right_neg : refinedMidTailSlope 57.1125 < 0 := by
  rw [mid_slope_eq]
  have hk : midK 57.1125 (Real.log 57.1125) ≤ midK 57.1125 4.04502301 := by
    unfold midK
    linarith only [mid_log_right_hi]
  have hA : 0 ≤ refinedMidScalarA :=
    (by norm_num only : (0 : ℝ) ≤ 0.05455035674474712633).trans mid_a_lower
  have hp :=
    (mul_le_mul_of_nonneg_left hk hA).trans
      (mul_le_mul_of_nonpos_right mid_a_lower
        (by norm_num only [midK] : midK 57.1125 4.04502301 ≤ 0))
  unfold midK at hp ⊢
  nlinarith only [hp, (Real.exp_pos (-(57.1125 : ℝ) / 2)).le]

private theorem mid_quadratic_mono {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) :
    s * (s - Real.log s) ≤ u * (u - Real.log u) := by
  have hu := hs.trans_le hsu
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hs)
  rw [Real.log_div hu.ne' hs.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hs.le
  rw [mul_sub s, mul_sub s, mul_div_left_comm, div_self hs.ne', mul_one] at hmul
  have hfac : 0 ≤ u + s - Real.log u - 1 := by linarith only [Real.log_le_sub_one_of_pos hu, hs]
  have hprod := mul_nonneg (sub_nonneg.mpr hsu) hfac
  nlinarith only [hmul, hprod]

private theorem mid_peak_band {s : ℝ} (hs : s ∈ Set.Icc (57.1124 : ℝ) 57.1125) :
    refinedMidTailValue s < 0.000000000004722681 := by
  have hs0 : 0 < s := (by norm_num only : (0 : ℝ) < 57.1124).trans_le hs.1
  have hE :=
    (Real.exp_le_exp.mpr (by linarith only [hs.1] : -s / 2 ≤ -(57.1124 : ℝ) / 2)).trans
      mid_exp_left_hi
  have hslog : (57.1125 : ℝ) * (57.1125 - Real.log 57.1125) ≤ 57.1125 * (57.1125 - 4.04502300) := by
    linarith only [mid_log_right_lo]
  have hA : 0 ≤ refinedMidScalarA :=
    (by norm_num only : (0 : ℝ) ≤ 0.05455035674474712633).trans mid_a_lower
  have hprod :=
    (mul_le_mul_of_nonneg_left ((mid_quadratic_mono hs0 hs.2).trans hslog) hA).trans
      (mul_le_mul_of_nonneg_right mid_a_upper (by norm_num only))
  have hB : refinedMidTailFactor s ≤ 11.9121094 := by
    unfold refinedMidTailFactor
    linarith only [hE, hprod]
  calc
    _ ≤ Real.exp (-s / 2) * 11.9121094 := mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
    _ ≤ 0.0000000000003964605 * 11.9121094 := mul_le_mul_of_nonneg_right hE (by norm_num only)
    _ < _ := by norm_num only

/-- On `S ≥ 50`, the damped upper factor is below `4.722681 × 10⁻¹²`.
The rational band `[57.1124, 57.1125]` brackets the change in sign of its derivative. -/
theorem refined_mid_tail_scalar_lt {s : ℝ} (hs : 50 ≤ s) :
    refinedMidTailValue s < 0.000000000004722681 :=
  refined_mid_tail_lt_of_peak_band (by norm_num only) (by norm_num only) hs mid_slope_left_pos.le
    mid_slope_right_neg.le (fun _ hx ↦ mid_peak_band hx)

/-- The certified slope at `57.1125` gives the decreasing side of the
tail comparison used to transfer an entrance comparison to a half-line. -/
theorem refined_mid_tail_after_peak : AntitoneOn refinedMidTailValue (Set.Ici 57.1125) :=
  refined_mid_tail_anti (by norm_num only) mid_slope_right_neg.le

private theorem mid_log_after_peak {s : ℝ} (hs : 57.1125 ≤ s) : 4.03 ≤ Real.log s := by
  have he : Real.exp (0.03 : ℝ) ≤ 100 / 97 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only) (by norm_num only)).trans
      (by norm_num only)
  apply (Real.le_log_iff_exp_le (by linarith only [hs])).mpr
  calc
    _ = Real.exp 1 ^ 4 * Real.exp (0.03 : ℝ) := by
      rw [show (4.03 : ℝ) = 4 * 1 + 0.03 by norm_num only, Real.exp_add]
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
    _ ≤ (2.72 : ℝ) ^ 4 * (100 / 97) :=
      mul_le_mul
        (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num only)) 4) he
        (Real.exp_nonneg _) (pow_nonneg (by norm_num only) _)
    _ ≤ 57.1125 := by norm_num only
    _ ≤ _ := hs

/-- On the decreasing side, an upper enclosure `t` for an entrance cutoff
`s` bounds the undamped error by a rational expression in `t`. -/
theorem refined_mid_tail_factor_le {s t : ℝ} (hs : 57.1125 ≤ s) (ht : s ≤ t) :
    refinedMidTailFactor s ≤ -153.42 + 0.000000001 + 0.05455035675 * (t * (t - 4.03)) := by
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have hq : s * (s - Real.log s) ≤ t * (t - 4.03) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (mid_log_after_peak hs) s) hs₀).trans
      (mul_le_mul ht (sub_le_sub_right ht _) (by linarith only [hs]) (hs₀.trans ht))
  have hA : 0 ≤ refinedMidScalarA :=
    (by norm_num only : (0 : ℝ) ≤ 0.05455035674474712633).trans mid_a_lower
  have hE :=
    (Real.exp_le_exp.mpr (by linarith only [hs] : -s / 2 ≤ -(57.1124 : ℝ) / 2)).trans
      mid_exp_left_hi
  unfold refinedMidTailFactor
  have hA' : refinedMidScalarA ≤ 0.05455035675 := mid_a_upper.trans (by norm_num only)
  have hProd :=
    (mul_le_mul_of_nonneg_left hq hA).trans
      (mul_le_mul_of_nonneg_right hA' (mul_nonneg (hs₀.trans ht) (by linarith only [hs, ht])))
  linarith only [hE, hProd]

private theorem mid_exp_small {s : ℝ} (hs : 23 ≤ s) : Real.exp (-s / 2) ≤ 1 / 2048 := by
  have hpow : (2048 : ℝ) ≤ Real.exp 11 := by
    calc
      _ = (2 : ℝ) ^ 11 := by norm_num only
      _ ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_two.le 11
      _ = Real.exp ((11 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 11 1).symm
      _ = _ := congrArg Real.exp (by norm_num only)
  calc
    _ ≤ Real.exp (-11) := Real.exp_le_exp.mpr (by linarith only [hs])
    _ = 1 / Real.exp 11 := by rw [Real.exp_neg, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num only) hpow

private theorem mid_log_three {s : ℝ} (hs : 23 ≤ s) : 3 ≤ Real.log s := by
  apply (Real.le_log_iff_exp_le (by linarith only [hs])).mpr
  calc
    _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := congrArg Real.exp (by norm_num only)
    _ = Real.exp 1 ^ 3 := Real.exp_natCast_mul 3 1
    _ ≤ (2.8 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num only)) 3
    _ ≤ 23 := by norm_num only
    _ ≤ _ := hs

private theorem mid_sqrt_bound : (0.519 : ℝ) ≤ Real.sqrt 0.2699 := by
  apply (Real.le_sqrt (by norm_num only) (by norm_num only)).mpr
  norm_num only

private theorem mid_a_pos : 0 ≤ refinedMidScalarA :=
  (by norm_num only : (0 : ℝ) ≤ 0.05455035674474712633).trans mid_a_lower

private theorem mid_quadratic_upper {s : ℝ} (hs : 23 ≤ s) :
    refinedMidScalarA * (s * (s - Real.log s)) ≤ 0.055 * (s * (s - 3)) := by
  have hs0 : 0 ≤ s := (by norm_num only : (0 : ℝ) ≤ 23).trans hs
  have hsq := mul_le_mul_of_nonneg_left (sub_le_sub_left (mid_log_three hs) s) hs0
  exact
    (mul_le_mul_of_nonneg_left hsq mid_a_pos).trans
      (mul_le_mul_of_nonneg_right (mid_a_upper.trans (by norm_num only))
        (mul_nonneg hs0 (by linarith only [hs])))

/-- The piecewise factor on the right of the middle-interval scalar comparison.
The branch at `28.25` accounts for the change in the signed prime-sum bound. -/
noncomputable def refinedMidFactor (s : ℝ) : ℝ :=
  if s < 28.25 then
    -153.32 + 120 / (3 * Real.sqrt 0.2699) + 8.96 * (28.252 - s) + 156 * Real.exp (-s / 2) +
      refinedMidScalarA * (s * (s - Real.log s))
  else refinedMidTailFactor s + (5.12 / (3 * Real.sqrt 0.2699)) * max (50 - s) 0

private theorem mid_low_factor_lt {s : ℝ} (hs : 23 ≤ s) (ht : s < 28.25) :
    refinedMidFactor s < -3.7 := by
  rw [refinedMidFactor, ite_eq_left ht]
  have hterm : (120 : ℝ) / (3 * Real.sqrt 0.2699) ≤ 77.1 := by
    apply
      (div_le_iff₀
          (mul_pos (by norm_num only)
            ((by norm_num only : (0 : ℝ) < 0.519).trans_le mid_sqrt_bound))).mpr
    linarith only [mid_sqrt_bound]
  have hchord := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) (sub_nonpos.mpr ht.le)
  nlinarith only [hterm, hchord, hs, mid_exp_small hs, mid_quadratic_upper hs]

private theorem mid_conductor_rate_le : (5.12 : ℝ) / (3 * Real.sqrt 0.2699) ≤ 3.3 := by
  apply
    (div_le_iff₀
        (mul_pos (by norm_num only)
          ((by norm_num only : (0 : ℝ) < 0.519).trans_le mid_sqrt_bound))).mpr
  linarith only [mid_sqrt_bound]

private theorem mid_between_factor_lt {s : ℝ} (hs : 28.25 ≤ s) (ht : s ≤ 50) :
    refinedMidFactor s < -20 := by
  rw [refinedMidFactor, ite_eq_right (not_lt.mpr hs), max_eq_left (sub_nonneg.mpr ht)]
  unfold refinedMidTailFactor
  have hp := mul_le_mul_of_nonneg_right mid_conductor_rate_le (sub_nonneg.mpr ht)
  have hchord := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) (sub_nonpos.mpr ht)
  have h23 := (by norm_num only : (23 : ℝ) ≤ 28.25).trans hs
  nlinarith only [hp, hchord, ht, mid_exp_small h23, mid_quadratic_upper h23]

private theorem mid_factor_eq_tail {s : ℝ} (hs : 50 ≤ s) :
    refinedMidFactor s = refinedMidTailFactor s := by
  rw [refinedMidFactor, ite_eq_right (by linarith only [hs]), max_eq_right (sub_nonpos.mpr hs),
    mul_zero, add_zero]

/-- Between the low cutoff and 50, the undamped factor is below minus 20
and its derivative is greater than minus four. The damped factor increases. -/
private theorem mid_damped_mono_to_fifty :
    MonotoneOn (fun s : ℝ ↦ Real.exp (-s / 2) * refinedMidFactor s) (Set.Icc 28.25 50) := by
  let k : ℝ := 5.12 / (3 * Real.sqrt 0.2699)
  let g (s : ℝ) := refinedMidTailValue s + Real.exp (-s / 2) * (k * (50 - s))
  have heq (s : ℝ) (hs : s ∈ Set.Icc (28.25 : ℝ) 50) :
    g s = Real.exp (-s / 2) * refinedMidFactor s := by
    rw [refinedMidFactor, ite_eq_right (not_lt.mpr hs.1), max_eq_left (sub_nonneg.mpr hs.2)]
    exact (mul_add _ _ _).symm
  have hDer (s : ℝ) (hs : 0 < s) :
    HasDerivAt g (Real.exp (-s / 2) * (refinedMidTailSlope s - k - k * (50 - s) / 2)) s := by
    have hExp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2)) (-(1 / 2) * Real.exp (-s / 2)) s := by
      convert ((hasDerivAt_id s).neg.div_const 2).exp using 1
      · funext x
        simp only [Pi.neg_apply, id_eq]
      · simp only [Pi.neg_apply, id_eq]
        ring
    have hLin : HasDerivAt (fun x : ℝ ↦ k * (50 - x)) (-k) s := by
      simpa only [zero_sub, mul_neg, mul_one, Pi.sub_apply, id_eq] using
        ((hasDerivAt_const s (50 : ℝ)).sub (hasDerivAt_id s)).const_mul k
    convert (refined_mid_tail_hasDerivAt hs).add (hExp.mul hLin) using 1
    ring
  have hg : MonotoneOn g (Set.Icc 28.25 50) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro s hs
      exact (hDer s (by linarith only [hs.1])).continuousAt.continuousWithinAt
    · intro s hs
      have h : s ∈ Set.Icc (28.25 : ℝ) 50 := interior_subset hs
      exact (hDer s (by linarith only [h.1])).differentiableAt.differentiableWithinAt
    · intro s hs
      have h : s ∈ Set.Icc (28.25 : ℝ) 50 := interior_subset hs
      have hs₀ : 0 < s := by linarith only [h.1]
      have h23 : 23 ≤ s := by linarith only [h.1]
      rw [(hDer s hs₀).deriv]
      apply mul_nonneg (Real.exp_nonneg _)
      have hb := mid_between_factor_lt h.1 h.2
      rw [refinedMidFactor, ite_eq_right (not_lt.mpr h.1), max_eq_left (sub_nonneg.mpr h.2)] at hb
      have hp := Real.log_le_sub_one_of_pos hs₀
      have hA := mul_nonneg mid_a_pos (by linarith only [hp, hs₀] : 0 ≤ 2 * s - Real.log s - 1)
      unfold refinedMidTailSlope
      change refinedMidTailFactor s + k * (50 - s) < -20 at hb
      linarith only [hb, hA, mid_exp_small h23, show k ≤ 3.3 from mid_conductor_rate_le]
  intro s hs t ht hst
  change Real.exp (-s / 2) * refinedMidFactor s ≤ Real.exp (-t / 2) * refinedMidFactor t
  rw [← heq s hs, ← heq t ht]
  exact hg hs ht hst

/-- The damped scalar factor is nondecreasing from the common low cutoff
through the lower end of the peak band. The two expressions agree at 50. -/
theorem refined_mid_before_peak :
    MonotoneOn (fun s : ℝ ↦ Real.exp (-s / 2) * refinedMidFactor s) (Set.Icc 28.251 57.1124) := by
  have hTail := refined_mid_tail_mono (by norm_num only : (50 : ℝ) ≤ 57.1124) mid_slope_left_pos.le
  intro s hs t ht hst
  have hs' : 28.25 ≤ s := (by norm_num only : (28.25 : ℝ) ≤ 28.251).trans hs.1
  rcases le_or_gt t 50 with ht50 | ht50
  · exact mid_damped_mono_to_fifty ⟨hs', hst.trans ht50⟩ ⟨hs'.trans hst, ht50⟩ hst
  rcases le_or_gt s 50 with hs50 | hs50
  · refine (mid_damped_mono_to_fifty ⟨hs', hs50⟩ ⟨by norm_num only, le_rfl⟩ hs50).trans ?_
    change Real.exp (-(50 : ℝ) / 2) * refinedMidFactor 50 ≤ Real.exp (-t / 2) * refinedMidFactor t
    rw [mid_factor_eq_tail le_rfl, mid_factor_eq_tail ht50.le]
    exact hTail ⟨le_rfl, by norm_num only⟩ ⟨ht50.le, ht.2⟩ ht50.le
  change Real.exp (-s / 2) * refinedMidFactor s ≤ Real.exp (-t / 2) * refinedMidFactor t
  rw [mid_factor_eq_tail hs50.le, mid_factor_eq_tail ht50.le]
  exact hTail ⟨hs50.le, hs.2⟩ ⟨ht50.le, ht.2⟩ hst

/-- Lower and upper enclosures for the cutoff, and a lower bound for its
logarithm, bound the signed scalar factor before the peak. -/
theorem refined_mid_factor_le_of_bounds {s lo hi ell : ℝ} (hs : 28.25 ≤ s) (hlo : lo ≤ s)
    (hhi : s ≤ hi) (hEll : ell ≤ Real.log s) :
    refinedMidFactor s ≤
      -153.42 + 0.001 + 0.05455035675 * (hi * (hi - ell)) + 3.286 * max (50 - lo) 0 := by
  have hs₀ : 0 < s := by linarith only [hs]
  have hq : s * (s - Real.log s) ≤ hi * (hi - ell) := by
    have hEll' := hEll.trans (Real.log_le_sub_one_of_pos hs₀)
    exact
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hEll s) hs₀.le).trans
        (mul_le_mul hhi (sub_le_sub_right hhi _) (by linarith only [hEll']) (hs₀.le.trans hhi))
  have hA : refinedMidScalarA ≤ 0.05455035675 := mid_a_upper.trans (by norm_num only)
  have hA' :=
    (mul_le_mul_of_nonneg_left hq mid_a_pos).trans
      (mul_le_mul_of_nonneg_right hA
        (mul_nonneg (hs₀.le.trans hhi)
          (by linarith only [hhi, hEll.trans (Real.log_le_sub_one_of_pos hs₀)])))
  have hR : (0.5195 : ℝ) ≤ Real.sqrt 0.2699 :=
    (Real.le_sqrt (by norm_num only) (by norm_num only)).mpr (by norm_num only)
  have hRate : (5.12 : ℝ) / (3 * Real.sqrt 0.2699) ≤ 3.286 := by
    apply (div_le_iff₀ (mul_pos (by norm_num only) (Real.sqrt_pos.mpr (by norm_num only)))).mpr
    linarith only [hR]
  have hK :=
    mul_le_mul hRate (max_le_max (sub_le_sub_left hlo (50 : ℝ)) le_rfl) (le_max_right _ _)
      (by norm_num only : (0 : ℝ) ≤ 3.286)
  have he : Real.exp (-s / 2) ≤ (1 : ℝ) / 200000 := by
    have hp : (200000 : ℝ) ≤ Real.exp 14 := by
      calc
        _ ≤ (2.7 : ℝ) ^ 14 := by norm_num only
        _ ≤ Real.exp 1 ^ 14 :=
          pow_le_pow_left₀ (by norm_num only)
            ((by norm_num only : (2.7 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 14
        _ = _ := by rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one]
    rw [neg_div, Real.exp_neg, ← one_div]
    exact
      one_div_le_one_div_of_le (by norm_num only)
        (hp.trans (Real.exp_le_exp.mpr (by linarith only [hs])))
  rw [refinedMidFactor, ite_eq_right (not_lt.mpr hs), refinedMidTailFactor]
  linarith only [hA', hK, he]

/-- At a positive quadratic cutoff, an undamped comparison using a lower
bound for the square root proves the normalized comparison. -/
theorem refined_scaled_gap_of_root_lower {c L N r E : ℝ} (hc : 0 < c) (hL : 0 < L) (hN : 0 ≤ N)
    (hr : 0 ≤ r) (hrc : r ^ 2 ≤ c) (hGap : E < N * (1.28285503593182889755 * r - 2 / 3) * L) :
    Real.exp (-Real.log (c * L ^ 2) / 2) * E <
      N * (1.28285503593182889755 - 2 / (3 * Real.sqrt c)) := by
  let C : ℝ := 1.28285503593182889755
  let u := Real.sqrt c
  have hu := Real.sqrt_pos.mpr hc
  have hsqrt : r ≤ u := (Real.le_sqrt hr hc.le).mpr hrc
  have hScale :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num only [C] : 0 ≤ C)) (2 / 3))
        hN)
      hL.le
  have he : Real.exp (Real.log (c * L ^ 2) / 2) = u * L := by
    have heq : c * L ^ 2 = (u * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
    rw [heq, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num only : (2 : ℝ) ≠ 0),
      Real.exp_log (mul_pos hu hL)]
  change Real.exp (-Real.log (c * L ^ 2) / 2) * E < N * (C - 2 / (3 * u))
  rw [neg_div, Real.exp_neg, he, mul_comm, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (mul_pos hu hL)).mpr
  have hDiv : 2 / (3 * u) * u = (2 / 3 : ℝ) := by rw [← div_div, div_mul_cancel₀ _ hu.ne']
  calc
    _ < N * (C * r - 2 / 3) * L := hGap
    _ ≤ N * (C * u - 2 / 3) * L := hScale
    _ = _ := by
      rw [← hDiv]; ring

/-- For every `S ≥ 23`, the damped piecewise factor is below `4.722681 × 10⁻¹²`.
It is negative below `50`; above `50` the certified peak band gives the bound. -/
theorem refined_mid_scalar_lt {s : ℝ} (hs : 23 ≤ s) :
    Real.exp (-s / 2) * refinedMidFactor s < 0.000000000004722681 := by
  rcases lt_or_ge s 28.25 with h28 | h28
  · exact
      (mul_neg_of_pos_of_neg (Real.exp_pos _)
            ((mid_low_factor_lt hs h28).trans (by norm_num only : (-3.7 : ℝ) < 0))).trans
        (by norm_num only)
  rcases le_or_gt s 50 with h50 | h50
  · exact
      (mul_neg_of_pos_of_neg (Real.exp_pos _)
            ((mid_between_factor_lt h28 h50).trans (by norm_num only : (-20 : ℝ) < 0))).trans
        (by norm_num only)
  rw [refinedMidFactor, ite_eq_right (not_lt.mpr h28), max_eq_right (sub_nonpos.mpr h50.le),
    mul_zero, add_zero]
  exact refined_mid_tail_scalar_lt h50.le

/-- For `S ≥ 23` and the exact squared norm of the refined spline, the scalar comparison
is strict at coefficient `0.270061275890754`. The left side uses the uniform peak bound;
a rational lower bound for the square root suffices on the right. -/
theorem refined_mid_global_gap {s N : ℝ} (hs : 23 ≤ s)
    (hN : N = 10937248049524429650639079311813681 / 5120000000000000000000000000000000) :
    Real.exp (-s / 2) * refinedMidFactor s <
      N * (1.28285503593182889755 - 2 / (3 * Real.sqrt 0.270061275890754)) := by
  apply (refined_mid_scalar_lt hs).trans
  have hsqrt : (0.51967420167904621509092024155 : ℝ) ≤ Real.sqrt 0.270061275890754 := by
    apply (Real.le_sqrt (by norm_num only) (by norm_num only)).mpr
    norm_num only
  have hcut :
    (2 : ℝ) / (3 * Real.sqrt 0.270061275890754) ≤ 2 / (3 * 0.51967420167904621509092024155) :=
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
      (mul_le_mul_of_nonneg_left hsqrt (by norm_num only))
  rw [hN]
  linarith only [hcut]

/-- The logarithmic prime cutoff is at least `23` for coefficients at least `0.270061`
and log-inputs at least `245354`. An upper bound for `exp 23` proves this at the left endpoints. -/
theorem refined_mid_log_ge {c L : ℝ} (hc : 0.270061 ≤ c) (hL : 245354 ≤ L) :
    23 ≤ Real.log (c * L ^ 2) := by
  have hc0 : 0 < c := (by norm_num only : (0 : ℝ) < 0.270061).trans_le hc
  have hL0 : 0 < L := (by norm_num only : (0 : ℝ) < 245354).trans_le hL
  apply (Real.le_log_iff_exp_le (mul_pos hc0 (pow_pos hL0 2))).mpr
  calc
    _ = Real.exp ((23 : ℕ) * (1 : ℝ)) := congrArg Real.exp (by norm_num only)
    _ = Real.exp 1 ^ 23 := Real.exp_natCast_mul 23 1
    _ ≤ (2.7182818286 : ℝ) ^ 23 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 23
    _ ≤ (0.270061 : ℝ) * (245354 : ℝ) ^ 2 := by norm_num only
    _ ≤ _ := mul_le_mul hc (pow_le_pow_left₀ (by norm_num only) hL 2) (sq_nonneg _) hc0.le

/-- The strict comparison at the refined global coefficient holds at the logarithmic prime
cutoff whenever `L ≥ 245354` and `N` is the certified squared norm. -/
theorem refined_mid_global_log_gap {L N : ℝ} (hL : 245354 ≤ L)
    (hN : N = 10937248049524429650639079311813681 / 5120000000000000000000000000000000) :
    let s := Real.log ((0.270061275890754 : ℝ) * L ^ 2)
    Real.exp (-s / 2) * refinedMidFactor s <
      N * (1.28285503593182889755 - 2 / (3 * Real.sqrt 0.270061275890754)) :=
  refined_mid_global_gap (refined_mid_log_ge (by norm_num only) hL) hN

private theorem mid_exp_at_left_bound : Real.exp (28.25 / 2 : ℝ) ≤ 1370000 := by
  let x : ℝ := 28.25 / 32
  have hx : 0 ≤ x := by norm_num only [x]
  have h :=
    mid_exp_upper (x := x) (u := 2.418)
      (by
        rw [abs_of_nonneg hx]; norm_num only [x])
      (by
        rw [midExpError, abs_of_nonneg hx]
        norm_num only [x, midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  calc
    _ = Real.exp ((16 : ℕ) * x) := congrArg Real.exp (by norm_num only [x])
    _ = Real.exp x ^ 16 := Real.exp_natCast_mul 16 x
    _ ≤ (2.418 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le h 16
    _ ≤ _ := by norm_num only

private theorem mid_left_factor_lt {s : ℝ} (hs : 23 ≤ s) (ht : s ≤ 28.25) :
    refinedMidFactor s < -3.7 := by
  rcases lt_or_ge s 28.25 with h | h
  · exact mid_low_factor_lt hs h
  exact
    (mid_between_factor_lt h (ht.trans (by norm_num only))).trans
      (by norm_num only : (-20 : ℝ) < -3.7)

private theorem mid_left_margin_ge {c N : ℝ} (hc : 0.270061 ≤ c) (hN0 : 0 ≤ N) (hNhi : N ≤ 2.2) :
    (-0.000001452 : ℝ) ≤ N * (1.28285503593182889755 - 2 / (3 * Real.sqrt c)) := by
  have hroot : (0.51967393623 : ℝ) ≤ Real.sqrt c := by
    apply (Real.le_sqrt (by norm_num only) ((by norm_num only : (0 : ℝ) ≤ 0.270061).trans hc)).mpr
    exact (by norm_num only : (0.51967393623 : ℝ) ^ 2 ≤ 0.270061).trans hc
  have he : (2 : ℝ) / (3 * Real.sqrt c) ≤ 2 / (3 * 0.51967393623) :=
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
      (mul_le_mul_of_nonneg_left hroot (by norm_num only))
  have hm : (-0.00000066 : ℝ) ≤ 1.28285503593182889755 - 2 / (3 * Real.sqrt c) := by
    linarith only [he]
  have hp := mul_le_mul_of_nonpos_left hNhi (by norm_num only : (-0.00000066 : ℝ) ≤ 0)
  have hmul := mul_le_mul_of_nonneg_left hm hN0
  linarith only [hp, hmul]

/-- For `23 ≤ S ≤ 28.25`, the scalar comparison holds for every coefficient at least
`0.270061` and each norm in `[0, 2.2]`. A uniform negative bound for the damped
factor suffices even when the normalized mass margin is negative. -/
theorem refined_mid_left_gap {s c N : ℝ} (hs : 23 ≤ s) (ht : s ≤ 28.25) (hc : 0.270061 ≤ c)
    (hN0 : 0 ≤ N) (hNhi : N ≤ 2.2) :
    Real.exp (-s / 2) * refinedMidFactor s <
      N * (1.28285503593182889755 - 2 / (3 * Real.sqrt c)) := by
  have he : 1 / (1370000 : ℝ) ≤ Real.exp (-s / 2) := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact
      one_div_le_one_div_of_le (Real.exp_pos _)
        ((Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht (by norm_num only))).trans
          mid_exp_at_left_bound)
  calc
    _ < Real.exp (-s / 2) * (-3.7) :=
      mul_lt_mul_of_pos_left (mid_left_factor_lt hs ht) (Real.exp_pos _)
    _ ≤ 1 / (1370000 : ℝ) * (-3.7) := mul_le_mul_of_nonpos_right he (by norm_num only)
    _ < -0.000001452 := by norm_num only
    _ ≤ _ := mid_left_margin_ge hc hN0 hNhi

private theorem mid_low_credit_le {s B E : ℝ} (hB : Real.exp (s / 2) ≤ B)
    (hE : -0.999 - 3 * (s - 23) ≤ E) (hE₀ : E ≤ 0) :
    (-0.999 - 3 * (s - 23)) * Real.exp (-s / 2) ≤ E / B := by
  have hInv : 1 / B ≤ Real.exp (-s / 2) := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hB
  calc
    _ ≤ E * Real.exp (-s / 2) := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)
    _ ≤ E * (1 / B) := mul_le_mul_of_nonpos_left hInv hE₀
    _ = _ := (div_eq_mul_one_div E B).symm

/-- In the low band, the affine saving left after allowing the lower
error of one thousandth beats the normalized margin even for a
coefficient as small as `0.270061`. -/
theorem refined_mid_low_tight_gap {s c N : ℝ} (hs : 23 ≤ s) (ht : s ≤ 28.251) (hc : 0.270061 ≤ c)
    (hN₀ : 0 ≤ N) (hNhi : N ≤ 2.2) :
    (-0.999 - 3 * (s - 23)) * Real.exp (-s / 2) <
      N * (1.28285503593182889755 - 2 / (3 * Real.sqrt c)) := by
  refine lt_of_lt_of_le ?_ (mid_left_margin_ge hc hN₀ hNhi)
  rcases le_or_gt s 24 with h24 | h24
  · have hExp : Real.exp (s / 2) ≤ 200000 := by
      calc
        _ ≤ Real.exp ((12 : ℕ) * (1 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [h24])
        _ = Real.exp 1 ^ 12 := Real.exp_natCast_mul 12 1
        _ ≤ (2.72 : ℝ) ^ 12 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num only)) 12
        _ ≤ _ := by norm_num only
    exact
      (mid_low_credit_le (E := -0.999) hExp (by linarith only [hs]) (by norm_num only)).trans_lt
        (by norm_num only)
  have hExp : Real.exp (s / 2) ≤ 1500000 := by
    have he : Real.exp (0.0005 : ℝ) ≤ 1.001 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num only) (by norm_num only)).trans
        (by norm_num only)
    calc
      _ ≤ Real.exp (28.25 / 2 + 0.0005) := Real.exp_le_exp.mpr (by linarith only [ht])
      _ = Real.exp (28.25 / 2) * Real.exp 0.0005 := Real.exp_add _ _
      _ ≤ 1370000 * 1.001 :=
        mul_le_mul mid_exp_at_left_bound he (Real.exp_nonneg _) (by norm_num only)
      _ ≤ _ := by norm_num only
  exact
    (mid_low_credit_le (E := -3.999) hExp (by linarith only [h24]) (by norm_num only)).trans_lt
      (by norm_num only)

/-- The additive term in the upper bound for the signed prime sum at logarithmic cutoff `s`.
The first branch accounts for terms above the prime cutoff that occur in the correlation sum. -/
noncomputable def refinedMidSignedError (s : ℝ) : ℝ :=
  if s < 28.25 then -153.7 + 120 / (3 * Real.sqrt 0.2699) + 8.96 * (28.25 - s + 0.002)
  else -153.8 + (5.12 / (3 * Real.sqrt 0.2699)) * max (50 - s) 0

/-- The error subtracted from the main mass term in the lower bound for the signed prime sum
at logarithmic cutoff `s`. The last term accounts for the jump correction. -/
noncomputable def refinedMidEnvelopeError (s : ℝ) : ℝ :=
  0.38 + 156 * Real.exp (-s / 2) + refinedMidScalarA * (s * (s - Real.log s))

/-- The two signed prime-sum errors combine to the factor in the scalar comparison. -/
theorem refined_mid_errors_add (s : ℝ) :
    refinedMidSignedError s + refinedMidEnvelopeError s = refinedMidFactor s := by
  by_cases hs : s < 28.25
  · rw [refinedMidSignedError, refinedMidFactor, ite_eq_left hs, ite_eq_left hs]
    unfold refinedMidEnvelopeError
    ring
  · rw [refinedMidSignedError, refinedMidFactor, ite_eq_right hs, ite_eq_right hs]
    unfold refinedMidEnvelopeError refinedMidTailFactor
    ring

end PseudoPrime.PrimeTestBounds.MillerRabin
