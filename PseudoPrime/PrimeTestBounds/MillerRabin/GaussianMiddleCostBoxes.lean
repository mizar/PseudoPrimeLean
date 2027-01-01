/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleCurvatureCheck

/-! # Coarse coefficient intervals for the direct Gaussian residual

Write the translated polynomial at offset `x` as `K * Q(x / 6)`. A single
integer interval of width one per coefficient of `Q` then suffices for
endpoint evaluation and for both derivatives in the curvature estimate.
The rational input polynomials are needed only for the coefficient checks.
-/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The lower ticks for the coefficients of a polynomial in the coordinate
`x / 6`. Each stored tick has upper endpoint one greater. The factor `step`
restores the original units and must be positive in every enclosure proof. -/
public structure CostBox where
  /-- Positive factor relating the local polynomial to the original one. -/
  step : ℤ
  /-- Lower bounds for the local coefficients in increasing degree order. -/
  lower : Array ℤ

/-- Zero-pad a missing lower tick. A short table still has to pass all
coefficient comparisons through degree `N`. -/
@[expose]
public def CostBox.tick (b : CostBox) (i : ℕ) : ℤ :=
  b.lower[i]?.getD 0

/-- Form the first `N + 1` unit intervals for the common Horner and
curvature calculations. Both endpoints come from a single stored tick. -/
@[expose]
public def CostBox.intervals (b : CostBox) (N : ℕ) : Array Analysis.IntegerInterval :=
  Array.ofFn fun i : Fin (N + 1) ↦ ⟨b.tick i.val, b.tick i.val + 1⟩

/-- Check each coefficient after clearing the positive common denominator
and the scale factor. The power of six changes the local coordinate. -/
@[expose]
public def CostBox.check (b : CostBox) (N : ℕ) (r : PolyRow) : Bool :=
  (List.range (N + 1)).all fun i ↦
    let x := r.num i * 6 ^ i
    let d := r.den * b.step
    decide (b.tick i * d ≤ x ∧ x ≤ (b.tick i + 1) * d)

/-- The local polynomial `Q` of degree at most `N` satisfies
`step * Q(t) = P(6t + o)`. Its coefficients are in the stored intervals,
including zero padding past the degree bound. This is all the endpoint
and curvature proofs need from the exact input. -/
public def CostBox.Encloses (b : CostBox) (N : ℕ) (P : Polynomial ℝ) (o : ℝ) : Prop :=
  0 < b.step ∧
    ∃ Q : Polynomial ℝ,
      Q.natDegree < N + 1 ∧
        Polynomial.C (b.step : ℝ) * Q = P.comp (Polynomial.X * Polynomial.C 6 + Polynomial.C o) ∧
        ∀ i : ℕ, ((b.intervals N)[i]?.getD ⟨0, 0⟩).Contains 1 (Q.coeff i)

/-- The exact local polynomial has coefficient `6^i * rᵢ / K`. This
polynomial is used in proofs only, never in the numerical comparisons. -/
private noncomputable def localCostPoly (r : PolyRow) (N : ℕ) (K : ℤ) : Polynomial ℝ :=
  Polynomial.ofFn (N + 1) fun i ↦ (r.num i.val : ℝ) * 6 ^ i.val / ((r.den : ℝ) * K)

/-- Each integer comparison bounds the corresponding real coefficient.
Beyond the degree bound both the coefficient and padded interval are zero. -/
private theorem cost_coeff_contains {b : CostBox} {N : ℕ} {r : PolyRow} (hk : 0 < b.step)
    (hr : 0 < r.den) (h : b.check N r = true) (i : ℕ) :
    ((b.intervals N)[i]?.getD ⟨0, 0⟩).Contains 1 ((localCostPoly r N b.step).coeff i) := by
  by_cases hi : i < N + 1
  · have hd := mul_pos (Int.cast_pos.mpr hr : (0 : ℝ) < r.den) (Int.cast_pos.mpr hk)
    have hi' := of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))
    have hl := (Int.cast_le (R := ℝ)).mpr hi'.1
    have hu := (Int.cast_le (R := ℝ)).mpr hi'.2
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hl hu
    simp only [CostBox.intervals, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some,
      localCostPoly, Polynomial.ofFn_coeff_eq_val_of_lt _ hi, Analysis.IntegerInterval.Contains,
      Int.cast_one, div_one]
    exact ⟨(le_div_iff₀ hd).mpr hl, (div_le_iff₀ hd).mpr hu⟩
  · simp only [CostBox.intervals, Array.getElem?_ofFn, dite_eq_right hi, Option.getD_none,
      localCostPoly, Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi),
      Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div, le_refl, and_self]

/-- Restoring the factor and substituting `6t` gives the exact translated
polynomial by termwise cancellation in the finite evaluation sum. -/
private theorem local_cost_eval (r : PolyRow) (N : ℕ) {K : ℤ} (hk : 0 < K) (t : ℝ) :
    (K : ℝ) * (localCostPoly r N K).eval t = ((r.poly N).map (Rat.castHom ℝ)).eval (t * 6) := by
  have hq : (localCostPoly r N K).natDegree < N + 1 :=
    Polynomial.ofFn_natDegree_lt (Nat.succ_pos N) _
  have hp : ((r.poly N).map (Rat.castHom ℝ)).natDegree < N + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
    exact Polynomial.ofFn_natDegree_lt (Nat.succ_pos N) _
  rw [Polynomial.eval_eq_sum_range' hq, Polynomial.eval_eq_sum_range' hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [localCostPoly, Polynomial.ofFn_coeff_eq_val_of_lt _ hi', Polynomial.coeff_map,
    Rat.coe_castHom, r.poly_coeff (Nat.le_of_lt_succ hi'), Rat.cast_div, Rat.cast_intCast,
    Rat.cast_intCast, ← mul_assoc, div_mul_eq_div_div,
    mul_div_cancel₀ _ (Int.cast_pos.mpr hk : (0 : ℝ) < K).ne']
  ring

/-- The cross products certify a single enclosure for every offset. To
identify the profile, supply its translated evaluation on the exact row. -/
public theorem CostBox.encloses_of_check {b : CostBox} {N : ℕ} {r : PolyRow} {P : Polynomial ℝ}
    {o : ℝ} (hk : 0 < b.step) (hr : 0 < r.den) (h : b.check N r = true)
    (he : ∀ t : ℝ, ((r.poly N).map (Rat.castHom ℝ)).eval t = P.eval (t + o)) :
    b.Encloses N P o := by
  refine
    ⟨hk, localCostPoly r N b.step, Polynomial.ofFn_natDegree_lt (Nat.succ_pos N) _, ?_,
      cost_coeff_contains hk hr h⟩
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul, Polynomial.eval_C, local_cost_eval r N hk, he, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_C]

/-- Evaluate the local intervals at `(u/v)/6`, then restore the original
units. Clamping the upper endpoint gives a nonnegative cost. -/
@[expose]
public def CostBox.upper (b : CostBox) (N : ℕ) (u v : ℤ) : ℚ :=
  ((b.step * max 0 (gaussianRowHorner (N + 1) u (v * 6) (b.intervals N)).upper : ℤ) : ℚ)

/-- Clamping and the positive restoration factor give the sign needed
when dividing the cost by a lower bound on the exponential. -/
public theorem CostBox.upper_nonneg {b : CostBox} {N : ℕ} {P : Polynomial ℝ} {o : ℝ}
    (h : b.Encloses N P o) (u v : ℤ) : 0 ≤ b.upper N u v := by
  exact Int.cast_nonneg_iff.mpr (mul_nonneg h.1.le (le_max_left _ _))

/-- Directed Horner rounding gives an upper bound at any rational offset
with positive denominator. The scale is restored only at the end. -/
public theorem CostBox.upper_le {b : CostBox} {N : ℕ} {P : Polynomial ℝ} {o : ℝ}
    (h : b.Encloses N P o) (u v : ℤ) (hv : 0 < v) :
    P.eval ((u : ℝ) / v + o) ≤ (b.upper N u v : ℝ) := by
  obtain ⟨hk, Q, hQ, he, hc⟩ := h
  have hd := mul_pos hv (by decide : (0 : ℤ) < 6)
  have hh := (gaussian_row_horner_contains (p := u) Int.zero_lt_one hd _ Q hQ hc).2
  have ht := congrArg (Polynomial.eval ((u : ℝ) / ((v * 6 : ℤ) : ℝ))) he
  have hr : (u : ℝ) / ((v * 6 : ℤ) : ℝ) * 6 = (u : ℝ) / v := by
    rw [Int.cast_mul, Int.cast_ofNat, div_mul_eq_div_div, div_mul_cancel₀ _ (by norm_num only)]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, hr] at ht
  rw [Int.cast_one, div_one] at hh
  rw [← ht, upper, Rat.cast_intCast, Int.cast_mul b.step]
  exact
    mul_le_mul_of_nonneg_left (hh.trans (Int.cast_le.mpr (le_max_right _ _)))
      (Int.cast_pos.mpr hk).le

/-- Bound the absolute second decay derivative on the cell up to `u/v`.
The width factors in the derivative ticks undo the change of coordinate. -/
@[expose]
public def CostBox.curvUpper (b : CostBox) (N : ℕ) (rn rd u v : ℤ) : ℚ :=
  let ticks := List.ofFn fun i : Fin (N + 1) ↦ gaussianCurvRowTick rn rd 6 1 (b.intervals N) i.val
  ((b.step * gaussianAbsHorner u (v * 6) ticks : ℤ) : ℚ)

/-- Multiplication by the constant restoration factor commutes with
the local second derivative since both derivative terms are linear. -/
private theorem local_curv_scale (Q : Polynomial ℝ) (K r : ℝ) :
    gaussianLocalCurv (Polynomial.C K * Q) r 6 = Polynomial.C K * gaussianLocalCurv Q r 6 := by
  simp only [gaussianLocalCurv, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add]
  ring

/-- The local tick bound controls the curvature at every point of the
cell after undoing both the horizontal and vertical changes of scale. -/
private theorem box_curv_le {b : CostBox} {N : ℕ} {P : Polynomial ℝ} {o t : ℝ}
    (h : b.Encloses N P o) (rn rd u v : ℤ) (hrd : 0 < rd) (hu : 0 ≤ u) (hv : 0 < v) (ht : 0 ≤ t)
    (htu : t ≤ (u : ℝ) / v) :
    |(gaussianDecayDeriv ((rn : ℝ) / rd) (gaussianDecayDeriv ((rn : ℝ) / rd) P)).eval (t + o)| ≤
      (b.curvUpper N rn rd u v : ℝ) := by
  obtain ⟨hk, Q, hQ, he, hc⟩ := h
  have h6 : (0 : ℝ) < 6 := by norm_num only
  have hd := mul_pos hv (by decide : (0 : ℤ) < 6)
  have ht' : t / 6 ≤ (u : ℝ) / ((v * 6 : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right htu h6.le
  have hh :=
    gaussian_curv_row_eval_le (rn := rn) (N := N + 1) Int.zero_lt_one hrd (by decide : (0 : ℤ) < 6)
      Int.zero_lt_one hu hd (div_nonneg ht h6.le) ht' _ Q
      ((gaussian_local_curv_degree _ _ _).trans_lt hQ) hc
  simp only [Int.cast_one, div_one, Int.cast_ofNat] at hh
  have heq := gaussian_local_curv_eval P ((rn : ℝ) / rd) o 6 (t / 6) h6.ne'
  rw [← he, local_curv_scale, Polynomial.eval_mul, Polynomial.eval_C,
    div_mul_cancel₀ _ h6.ne'] at heq
  have hK := (Int.cast_pos.mpr hk : (0 : ℝ) < b.step)
  rw [← heq, abs_mul, abs_of_pos hK, CostBox.curvUpper, Rat.cast_intCast, Int.cast_mul]
  exact mul_le_mul_of_nonneg_left hh hK.le

/-- At a nonnegative rate, the left endpoint controls the exponential
factor. Pair its denominator with the curvature cap at the right endpoint. -/
public theorem CostBox.decay_curv_le {b : CostBox} {N : ℕ} {P : Polynomial ℝ} {o t l : ℝ}
    (h : b.Encloses N P o) (rn rd u v : ℤ) (j : ℕ) (hrn : 0 ≤ rn) (hrd : 0 < rd) (hu : 0 ≤ u)
    (hv : 0 < v) (ht : 0 ≤ t) (htu : t ≤ (u : ℝ) / v) (hlo : l ≤ t + o)
    (hj : (j : ℝ) / 80 = ((rn : ℝ) / rd) * l) (hden : 0 < middleTailExpDen j) :
    -(Real.exp (-((rn : ℝ) / rd) * (t + o)) *
          (gaussianDecayDeriv ((rn : ℝ) / rd) (gaussianDecayDeriv ((rn : ℝ) / rd) P)).eval
            (t + o)) ≤
      (b.curvUpper N rn rd u v / middleTailExpDen j : ℚ) := by
  have hc := box_curv_le h rn rd u v hrd hu hv ht htu
  have he := middle_tail_exp_le j hden
  rw [hj, ← neg_mul, Rat.cast_div, Rat.cast_one] at he
  have hz :=
    (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hlo
            (neg_nonpos.mpr
              (div_nonneg (Int.cast_nonneg_iff.mpr hrn) (Int.cast_nonneg_iff.mpr hrd.le))))).trans
      he
  rw [← mul_neg, Rat.cast_div]
  refine (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le).trans ?_
  simpa only [one_div, inv_mul_eq_div] using
    mul_le_mul hz hc (abs_nonneg _) ((Real.exp_pos _).le.trans hz)

end PseudoPrime.PrimeTestBounds.MillerRabin
