/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterTriangleAbel

/-! # Euler weights on the prime window at logarithmic cutoff 576 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On the section 86 interval the explicit psi error of the wide triangle
is below one sixteenth of the radius, by the upper logarithm at 300. -/
theorem triangle_psi_error_300 {r : ℝ} (hl : 287 ≤ r) (hu : r ≤ 300) :
    41 / 120 * (Real.log r) ^ 2 + 739 / 720 * Real.log r + 10631 / 11520 < r / 16 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound (N := 300) (j := 8) (n := 24) (lo := 5) (hi :=
        571 / 100) (by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hv := (Real.log_le_log (show 0 < r by linarith only [hl]) hu).trans h
  have hs := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ r by linarith only [hl])) hv 2
  linarith only [hl, hv, hs]

/-- On the section 86 interval the explicit psi error of the wide triangle
is below one sixteenth of the radius, by the upper logarithm at 300. -/
theorem triangle_psi_error_313 {r : ℝ} (hl : 300 ≤ r) (hu : r ≤ 313) :
    41 / 120 * (Real.log r) ^ 2 + 739 / 720 * Real.log r + 10631 / 11520 < r / 16 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound (N := 313) (j := 8) (n := 24) (lo := 5) (hi := 23 / 4)
        (by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hv := (Real.log_le_log (show 0 < r by linarith only [hl]) hu).trans h
  have hs := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ r by linarith only [hl])) hv 2
  linarith only [hl, hv, hs]

/-- Integrating a squared logarithmic coordinate against an affine density gives
the endpoint difference used on each of the three triangle segments. -/
private theorem affine_triangle_integral (t a b l u : ℝ) :
    ∫ x in l..u, (t + x) ^ 2 * (a + b * x) =
      ((a - b * t) / 3 * (t + u) ^ 3 + b / 4 * (t + u) ^ 4) -
        ((a - b * t) / 3 * (t + l) ^ 3 + b / 4 * (t + l) ^ 4) := by
  apply
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x =>
      (a - b * t) / 3 * (t + x) ^ 3 + b / 4 * (t + x) ^ 4)
  · intro x _
    have h := (hasDerivAt_id x).const_add t
    convert ((h.pow 3).const_mul ((a - b * t) / 3)).add ((h.pow 4).const_mul (b / 4)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat]
      ring
  · exact (by fun_prop : Continuous (fun x : ℝ => (t + x) ^ 2 * (a + b * x))).intervalIntegrable _ _

/-- The three signed polynomial pieces of the triangle variation give exactly
the section 76 psi error polynomial after division by 24. -/
theorem triangle_variation_integral_576 (v : ℝ) :
    ((∫ x in (0 : ℝ)..2, (2 * v + x) ^ 2 * (2 / 5 + -(1 / 5) * x)) +
          (∫ x in (2 : ℝ)..(5 / 2), (2 * v + x) ^ 2 * (-(2 / 5) + 1 / 5 * x)) +
          (∫ x in (5 / 2 : ℝ)..5, (2 * v + x) ^ 2 * (7 / 5 + -(1 / 5) * x))) /
        24 =
      41 / 120 * v ^ 2 + 739 / 720 * v + 10631 / 11520 := by
  rw [affine_triangle_integral, affine_triangle_integral, affine_triangle_integral]
  ring

/-- The explicit variation polynomial bounds the error over the translated triangle window. -/
theorem triangle_abs_variation_of_bound {r : ℝ}
    (hbound : 41 / 120 * (Real.log r) ^ 2 + 739 / 720 * Real.log r + 10631 / 11520 < r / 16) :
    ((∫ x in (0 : ℝ)..(5 / 2), (2 * Real.log r + x) ^ 2 * |2 / 5 - x / 5|) +
          (∫ x in (5 / 2 : ℝ)..5, (2 * Real.log r + x) ^ 2 * |x / 5 - 7 / 5|)) /
        24 <
      r / 16 := by
  let f (x : ℝ) := (2 * Real.log r + x) ^ 2 * |2 / 5 - x / 5|
  have hc : Continuous f := by
    unfold f; fun_prop
  change ((∫ x in (0 : ℝ)..(5 / 2), f x) + _) / 24 < _
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (b := (2 : ℝ)) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  apply lt_of_eq_of_lt _ hbound
  rw [← triangle_variation_integral_576]
  congr 2
  · congr 1
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num only)] at hx
      unfold f
      rw [abs_of_nonneg (by linarith only [hx.2])]
      ring
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num only)] at hx
      unfold f
      rw [abs_of_nonpos (by linarith only [hx.1])]
      ring
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num only)] at hx
    dsimp only
    rw [abs_of_nonpos (show x / 5 - 7 / 5 ≤ 0 by linarith only [hx.2])]
    ring

/-- On a logarithmic subinterval above 101, monotone substitution turns the
centered Abel error into an integral bounded by the affine variation density. -/
theorem triangle_branch_integral_error (hRH : RiemannHypothesis) (a b v l u : ℝ) (hlu : l ≤ u)
    (hl : 101 ≤ Real.exp (v + l)) :
    |∫ t in Real.exp (v + l)..Real.exp (v + u),
          deriv (triangleLogBranch a b) t * (Chebyshev.psi t - t)| ≤
      (∫ x in l..u, (v + x) ^ 2 * |b - (a + b * (v + x)) / 2|) / 24 := by
  let g (t : ℝ) := deriv (triangleLogBranch a b) t * (Chebyshev.psi t - t)
  let f (x : ℝ) := Real.exp (v + x)
  have hd (x : ℝ) : HasDerivAt f (f x) x := by
    simpa only [f, id_eq, mul_one] using ((hasDerivAt_id x).const_add v).exp
  have hs :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := l) (b := u) (g := g) (f := f)
      (f' := f)
      (by
        unfold f; fun_prop)
      (fun x _ => hd x) (fun x _ => (Real.exp_pos _).le)
  change |∫ t in f l..f u, g t| ≤ _
  rw [← hs, ← intervalIntegral.integral_div]
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le hlu
  · apply Filter.Eventually.of_forall
    intro x hx
    change |g (f x) * f x| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact
      triangle_branch_psi_error hRH a b (v + x)
        (hl.trans (Real.exp_le_exp.mpr (add_le_add le_rfl hx.1.le)))
  · exact
      (by fun_prop :
            Continuous
              (fun x : ℝ => (v + x) ^ 2 * |b - (a + b * (v + x)) / 2| / 24)).intervalIntegrable
        _ _

/-- The explicit variation polynomial bounds the error over the translated triangle window. -/
theorem triangle_joined_error_of_bound (hRH : RiemannHypothesis) {r : ℝ} (hl : 287 ≤ r)
    (hbound : 41 / 120 * (Real.log r) ^ 2 + 739 / 720 * Real.log r + 10631 / 11520 < r / 16) :
    let v := 2 * Real.log r
    let E := fun a b l u : ℝ =>
      ∫ t in Real.exp (v + l)..Real.exp (v + u),
        deriv (triangleLogBranch a b) t * (Chebyshev.psi t - t)
    |E (-(2 * v / 5)) (2 / 5) 0 (5 / 2)| + |E (2 + 2 * v / 5) (-(2 / 5)) (5 / 2) 5| < r / 16 := by
  intro v E
  have hr : 0 < r := by linarith only [hl]
  have he : Real.exp v = r ^ 2 := by
    dsimp only [v]
    rw [two_mul, Real.exp_add, Real.exp_log hr, sq]
  have h0 : 101 ≤ Real.exp (v + 0) := by
    rw [add_zero, he]
    nlinarith only [hl, sq_nonneg (r - 287)]
  have hm := h0.trans (Real.exp_le_exp.mpr (show v + 0 ≤ v + 5 / 2 by linarith only))
  have ha :=
    triangle_branch_integral_error hRH (-(2 * v / 5)) (2 / 5) v 0 (5 / 2) (by norm_num only) h0
  have hb :=
    triangle_branch_integral_error hRH (2 + 2 * v / 5) (-(2 / 5)) v (5 / 2) 5 (by norm_num only) hm
  simp_rw [show ∀ x : ℝ, 2 / 5 - (-(2 * v / 5) + 2 / 5 * (v + x)) / 2 = 2 / 5 - x / 5 from fun x =>
      by ring] at ha
  simp_rw [show ∀ x : ℝ, -(2 / 5) - (2 + 2 * v / 5 + -(2 / 5) * (v + x)) / 2 = x / 5 - 7 / 5 from
      fun x => by ring] at hb
  exact
    (add_le_add ha hb).trans_lt
      (by
        rw [← add_div]
        exact triangle_abs_variation_of_bound hbound)

/-- On a positive interval the centered psi integral is the difference of
the full Abel integral and its main term. Monotonicity makes psi integrable. -/
private theorem triangle_centered_eq (a b : ℝ) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u) :
    (∫ t in l..u, deriv (triangleLogBranch a b) t * (Chebyshev.psi t - t)) =
      (∫ t in l..u, deriv (triangleLogBranch a b) t * Chebyshev.psi t) -
        ∫ t in l..u, deriv (triangleLogBranch a b) t * t := by
  have hp (x : ℝ) (hx : x ∈ Set.uIcc l u) : 0 < x :=
    hl.trans_le ((Set.uIcc_of_le hu ▸ hx : x ∈ Set.Icc l u).1)
  have hc : ContinuousOn (deriv (triangleLogBranch a b)) (Set.uIcc l u) := by
    apply ContinuousOn.congr _ (fun x hx => triangle_branch_deriv a b (hp x hx))
    apply ContinuousOn.div
    · have hlog := Real.continuousOn_log.mono (fun x hx => (hp x hx).ne')
      exact
        continuousOn_const.sub ((continuousOn_const.add (continuousOn_const.mul hlog)).div_const 2)
    · exact continuousOn_id.mul Real.continuous_sqrt.continuousOn
    · exact fun x hx => (mul_pos (hp x hx) (Real.sqrt_pos.mpr (hp x hx))).ne'
  simp_rw [mul_sub]
  exact
    intervalIntegral.integral_sub (Chebyshev.psi_mono.intervalIntegrable.continuousOn_mul hc)
      ((continuous_id.intervalIntegrable l u).continuousOn_mul hc)

/-- The explicit variation polynomial bounds the error over the translated triangle window. -/
theorem triangle_mangoldt_lower_of_bound (hRH : RiemannHypothesis) {r : ℝ} (hl : 287 ≤ r)
    (hbound : 41 / 120 * (Real.log r) ^ 2 + 739 / 720 * Real.log r + 10631 / 11520 < r / 16) :
    let v := 2 * Real.log r
    let l := Real.exp v
    let m := Real.exp (v + 5 / 2)
    let u := Real.exp (v + 5)
    let f := triangleLogBranch (-(2 * v / 5)) (2 / 5)
    let g := triangleLogBranch (2 + 2 * v / 5) (-(2 / 5))
    3943 / 400 * r <
      (∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊m⌋₊, f n * ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ Finset.Ioc ⌊m⌋₊ ⌊u⌋₊, g n * ArithmeticFunction.vonMangoldt n) := by
  intro v l m u f g
  have hr : 0 < r := by linarith only [hl]
  have hmain := triangle_joined_main hr
  have herr := triangle_joined_error_of_bound hRH hl hbound
  dsimp only at hmain herr
  rw [add_zero] at hmain herr
  have hab := triangle_joined_abel v
  change _ < _ + _
  rw [hab]
  have hA :=
    triangle_centered_eq (-(2 * v / 5)) (2 / 5) (Real.exp_pos v)
      (Real.exp_le_exp.mpr (show v ≤ v + 5 / 2 by linarith only))
  have hB :=
    triangle_centered_eq (2 + 2 * v / 5) (-(2 / 5)) (Real.exp_pos (v + 5 / 2))
      (Real.exp_le_exp.mpr (show v + 5 / 2 ≤ v + 5 by linarith only))
  have ht := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 5 / 4) 9
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at ht
  have hcoef : 248 / 25 < (8 / 5) * (Real.exp (5 / 4) - 1) ^ 2 := by
    nlinarith only [ht, sq_nonneg (Real.exp (5 / 4) - 349 / 100)]
  have hsum := (add_le_add (le_abs_self _) (le_abs_self _)).trans_lt herr
  dsimp only [v] at hA hB ⊢
  linarith only [hsum, hA, hB, hmain, mul_lt_mul_of_pos_right hcoef hr]

/-- Under RH the two halves of the wide-window Mangoldt sum have total mass
strictly above 3943r/400 for radii from 287 to 313. -/
theorem triangle_mangoldt_lower_313 (hRH : RiemannHypothesis) {r : ℝ} (hl : 287 ≤ r)
    (hu : r ≤ 313) :
    let v := 2 * Real.log r
    let l := Real.exp v
    let m := Real.exp (v + 5 / 2)
    let u := Real.exp (v + 5)
    let f := triangleLogBranch (-(2 * v / 5)) (2 / 5)
    let g := triangleLogBranch (2 + 2 * v / 5) (-(2 / 5))
    3943 / 400 * r <
      (∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊m⌋₊, f n * ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ Finset.Ioc ⌊m⌋₊ ⌊u⌋₊, g n * ArithmeticFunction.vonMangoldt n) := by
  exact
    triangle_mangoldt_lower_of_bound hRH hl
      (if h : r ≤ 300 then triangle_psi_error_300 hl h
      else triangle_psi_error_313 (le_of_not_ge h) hu)

/-- Under RH the two halves of the translated Mangoldt sum have total mass strictly above
3943r/400 for radii from 313 to 316. Use the certified logarithm bound at radius 316. -/
theorem triangle_mangoldt_lower_316 (hRH : RiemannHypothesis) {r : ℝ} (hl : 313 ≤ r)
    (hu : r ≤ 316) :
    let v := 2 * Real.log r
    let l := Real.exp v
    let m := Real.exp (v + 5 / 2)
    let u := Real.exp (v + 5)
    let f := triangleLogBranch (-(2 * v / 5)) (2 / 5)
    let g := triangleLogBranch (2 + 2 * v / 5) (-(2 / 5))
    3943 / 400 * r <
      (∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊m⌋₊, f n * ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ Finset.Ioc ⌊m⌋₊ ⌊u⌋₊, g n * ArithmeticFunction.vonMangoldt n) := by
  apply triangle_mangoldt_lower_of_bound hRH (show 287 ≤ r by linarith only [hl])
  have h :=
    (Analysis.rationalLogIntervalCheck_sound (N := 316) (j := 8) (n := 24) (lo := 5) (hi :=
        144 / 25) (by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hv := (Real.log_le_log (show 0 < r by linarith only [hl]) hu).trans h
  have hs := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ r by linarith only [hl])) hv 2
  linarith only [hl, hv, hs]

end PseudoPrime.PrimeTestBounds.MillerRabin
