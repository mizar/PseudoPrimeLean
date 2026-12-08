/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualPolynomial
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualPolynomial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFourierDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fourier transform of a finite stepped exponential weight -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Construct the exponential weight in the rescaled variable `β = πs`
from its jumps `b j` at `j * h`. Each summand contributes to the whole
left half-line below its jump. Endpoint values do not affect the transform. -/
noncomputable def steppedDualWeight (m : ℕ) (b : ℕ → ℝ) (h t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, (b j : ℂ) * (Set.Iic ((j : ℝ) * h)).indicator (fun u ↦ (Real.exp u : ℂ)) t

/-- A finite stepped exponential weight is integrable because each of its
left-half-line summands is integrable. -/
theorem stepped_dual_integrable (m : ℕ) (b : ℕ → ℝ) (h : ℝ) :
    MeasureTheory.Integrable (steppedDualWeight m b h) := by
  unfold steppedDualWeight
  apply MeasureTheory.integrable_finsetSum
  intro j _
  exact
    ((MeasureTheory.integrable_indicator_iff measurableSet_Iic).2
          (Complex.ofRealCLM.integrable_comp (integrableOn_exp_Iic (c := (j : ℝ) * h)))).const_mul
      _

private theorem dual_exp_re (x : ℝ) : 0 < ((1 : ℂ) - (x : ℂ) * Complex.I).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_lt_one]

/-- The rescaled Fourier integral of the stepped weight is its phase
polynomial divided by `1 - ix`. The polynomial coefficients are the
jumps multiplied by the real exponential at each jump location. -/
theorem stepped_dual_transform (m : ℕ) (b : ℕ → ℝ) (h x : ℝ) :
    (∫ t : ℝ, steppedDualWeight m b h t * Complex.exp ((-(x * t) : ℝ) * Complex.I)) =
      dualPhaseSum m (fun j ↦ b j * Real.exp ((j : ℝ) * h)) h x / (1 - (x : ℂ) * Complex.I) := by
  let z : ℂ := 1 - (x : ℂ) * Complex.I
  let f (t : ℝ) := Complex.exp (z * (t : ℂ))
  have hZ : 0 < z.re := dual_exp_re x
  have hExp (t : ℝ) : (Real.exp t : ℂ) * Complex.exp ((-(x * t) : ℝ) * Complex.I) = f t := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [z]
    push_cast
    ring
  have hEq (t : ℝ) :
    steppedDualWeight m b h t * Complex.exp ((-(x * t) : ℝ) * Complex.I) =
      ∑ j ∈ Finset.range m, (b j : ℂ) * (Set.Iic ((j : ℝ) * h)).indicator f t := by
    rw [steppedDualWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    by_cases ht : t ∈ Set.Iic ((j : ℝ) * h)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, mul_assoc, hExp]
    · simp only [Set.indicator_of_notMem ht, mul_zero, zero_mul]
  simp_rw [hEq]
  have hInt (j : ℕ) (_ : j ∈ Finset.range m) :
    MeasureTheory.Integrable (fun t ↦ (b j : ℂ) * (Set.Iic ((j : ℝ) * h)).indicator f t) :=
    ((MeasureTheory.integrable_indicator_iff measurableSet_Iic).2
          (integrableOn_exp_mul_complex_Iic hZ ((j : ℝ) * h))).const_mul
      _
  rw [MeasureTheory.integral_finsetSum _ hInt]
  rw [dualPhaseSum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Iic]
  change (b j : ℂ) * (∫ t in Set.Iic ((j : ℝ) * h), Complex.exp (z * (t : ℂ))) = _
  rw [integral_exp_mul_complex_Iic hZ, ← mul_div_assoc]
  change (b j : ℂ) * f ((j : ℝ) * h) / z = _
  rw [← hExp, Complex.ofReal_mul, mul_assoc]
  rw [mul_comm x (((j : ℝ) * h))]

/-- With the rescaled EP2 phase and its factor two, the half-period
certificate bounds the stepped weight transform by a common cap below `C`. -/
theorem stepped_dual_integral_cap {m : ℕ} {b : ℕ → ℝ} {h C δ : ℝ} (hh : 0 < h) (hC : 0 < C)
    (hδ : 0 < δ)
    (hBand :
      ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / h),
        δ ≤
          C ^ 2 * (1 + y ^ 2) - 4 * dualCosineSquare m (fun j ↦ b j * Real.exp ((j : ℝ) * h)) h y) :
    ∃ B : ℝ,
      0 ≤ B ∧
        B < C ∧
        ∀ x : ℝ,
          2 *
              ‖∫ t : ℝ,
                  steppedDualWeight m b h t * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)‖ ≤
            B := by
  obtain ⟨B, hB, hBC, hBound⟩ := dual_phase_cap_of_band hh hC hδ hBand
  refine ⟨B, hB, hBC, fun x ↦ ?_⟩
  simp_rw [← Complex.ofReal_neg]
  rw [stepped_dual_transform m b h (2 * x)]
  exact hBound (2 * x)

/-- The half-period certificate for the stepped weight gives a pairing
constant strictly below `C` in the rescaled EP2 inequality. -/
theorem stepped_dual_pairing_of_band {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) {m : ℕ}
    {b : ℕ → ℝ} {h C δ : ℝ} (hh : 0 < h) (hC : 0 < C) (hδ : 0 < δ)
    (hBand :
      ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / h),
        δ ≤
          C ^ 2 * (1 + y ^ 2) - 4 * dualCosineSquare m (fun j ↦ b j * Real.exp ((j : ℝ) * h)) h y) :
    ∃ B : ℝ,
      0 ≤ B ∧
        B < C ∧
        2 *
            ‖∫ t : ℝ,
                steppedDualWeight m b h t *
                  ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)‖ ≤
          B * ∫ x : ℝ, ‖F x‖ := by
  obtain ⟨B, hB, hBC, hBound⟩ := stepped_dual_integral_cap hh hC hδ hBand
  refine ⟨B, hB, hBC, ?_⟩
  have h :=
    dual_pairing_norm_le hF (stepped_dual_integrable m b h) (C := B / 2)
      (fun x ↦ by linarith only [hBound x])
  linarith only [h]

/-- For ordered jumps with terminal level zero, the step level at `t`
is the level indexed by the ceiling of `t / h`. The jumps telescope from
that index to the end of the finite sequence. -/
theorem stepped_dual_level_at (m : ℕ) (l : ℕ → ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ)
    (hLast : ∀ k ≥ m, l k = 0) :
    steppedDualWeight m (fun j ↦ l j - l (j + 1)) h t =
      ((l (Nat.ceil (t / h)) * Real.exp t : ℝ) : ℂ) := by
  let k := Nat.ceil (t / h)
  have hI (j : ℕ) : t ∈ Set.Iic ((j : ℝ) * h) ↔ k ≤ j :=
    (div_le_iff₀ hh).symm.trans Nat.ceil_le.symm
  have he (j : ℕ) :
    ((l j - l (j + 1) : ℝ) : ℂ) * (Set.Iic ((j : ℝ) * h)).indicator (fun u ↦ (Real.exp u : ℂ)) t =
      if k ≤ j then ((l j - l (j + 1) : ℝ) : ℂ) * (Real.exp t : ℂ) else 0 := by
    by_cases hj : k ≤ j
    · rw [ite_eq_left hj, Set.indicator_of_mem ((hI j).mpr hj)]
    · rw [ite_eq_right hj, Set.indicator_of_notMem (fun ht ↦ hj ((hI j).mp ht)), mul_zero]
  unfold steppedDualWeight
  simp_rw [he, ← Finset.sum_filter]
  have hRange : (Finset.range m).filter (fun j ↦ k ≤ j) = Finset.Ico k m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [hRange, ← Finset.sum_mul, Complex.ofReal_mul]
  rcases le_or_gt k m with hkm | hmk
  · rw [Finset.sum_Ico_eq_sub _ hkm]
    simp_rw [Complex.ofReal_sub]
    rw [Finset.sum_range_sub', Finset.sum_range_sub', hLast m le_rfl, Complex.ofReal_zero, sub_zero,
      sub_sub_cancel]
  rw [Finset.Ico_eq_empty_of_le hmk.le, Finset.sum_empty, hLast k hmk.le, Complex.ofReal_zero,
    zero_mul]

/-- The rescaled EP1 integrand for `A = 1/3` and a real Fourier
transform `g`. The positive half-line takes the smaller of the two
endpoint linear functions. -/
noncomputable def steppedDualObjective (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp t * (if t ≤ 0 then g t else min (g t) (-(g t) / 3))

private theorem stepped_dual_objective_le_pair {m : ℕ} {l : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hZero : l 0 = 1) (hEnd : ∀ i ≥ m, l i = 0) (hLev : ∀ i, -(1 / 3 : ℝ) ≤ l i ∧ l i ≤ 1)
    (g : ℝ → ℝ) (t : ℝ) :
    steppedDualObjective g t ≤
      (steppedDualWeight m (fun j ↦ l j - l (j + 1)) h t * (g t : ℂ)).re := by
  rw [stepped_dual_level_at m l hh t hEnd]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [steppedDualObjective]
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_left ht, Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg ht hh.le), hZero,
      one_mul]
  rw [ite_eq_right (not_le.mpr ht)]
  have hBg : min (g t) (-(g t) / 3) ≤ l (Nat.ceil (t / h)) * g t := by
    rcases le_total 0 (g t) with hg | hg
    · exact
        (min_le_right _ _).trans
          ((show -(g t) / 3 = (-(1 / 3 : ℝ)) * g t by ring).le.trans
            (mul_le_mul_of_nonneg_right (hLev _).1 hg))
    · exact
        (min_le_left _ _).trans
          ((one_mul (g t)).ge.trans (mul_le_mul_of_nonpos_right (hLev _).2 hg))
  exact (mul_le_mul_of_nonneg_left hBg (Real.exp_nonneg _)).trans_eq (by ring)

/-- The admissible stepped weight bounds the rescaled EP1 objective of
every integrable test function with real Fourier transform. The band
margin supplies one strict constant independent of the test function. -/
theorem stepped_dual_objective_of_band {m : ℕ} {l : ℕ → ℝ} {h C δ : ℝ} (hh : 0 < h) (hC : 0 < C)
    (hδ : 0 < δ) (hZero : l 0 = 1) (hEnd : ∀ i ≥ m, l i = 0)
    (hLev : ∀ i, -(1 / 3 : ℝ) ≤ l i ∧ l i ≤ 1)
    (hBand :
      ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / h),
        δ ≤
          C ^ 2 * (1 + y ^ 2) -
            4 * dualCosineSquare m (fun j ↦ (l j - l (j + 1)) * Real.exp ((j : ℝ) * h)) h y) :
    ∃ B : ℝ,
      0 ≤ B ∧
        B < C ∧
        ∀ {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) (g : ℝ → ℝ),
          (∀ t : ℝ, (g t : ℂ) = ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)) →
            MeasureTheory.Integrable (steppedDualObjective g) →
            2 * (∫ t : ℝ, steppedDualObjective g t) ≤ B * ∫ x : ℝ, ‖F x‖ := by
  let W := steppedDualWeight m (fun j ↦ l j - l (j + 1)) h
  have hW : MeasureTheory.Integrable W := stepped_dual_integrable _ _ _
  obtain ⟨B, hB, hBC, hBound⟩ := stepped_dual_integral_cap hh hC hδ hBand
  refine ⟨B, hB, hBC, ?_⟩
  intro F hF g hReal hObj
  have hInt : MeasureTheory.Integrable (fun t : ℝ ↦ W t * (g t : ℂ)) := by
    have h := (dual_phase_integrable hF hW).integral_prod_right
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hReal, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hPair := dual_pairing_norm_le hF hW (C := B / 2) (fun x ↦ by linarith only [hBound x])
  simp_rw [← hReal] at hPair
  have hCmp :=
    MeasureTheory.integral_mono hObj (Complex.reCLM.integrable_comp hInt)
      (stepped_dual_objective_le_pair hh hZero hEnd hLev g)
  change (∫ t : ℝ, steppedDualObjective g t) ≤ ∫ t : ℝ, (W t * (g t : ℂ)).re at hCmp
  have he := Complex.reCLM.integral_comp_comm hInt
  change (∫ t : ℝ, (W t * (g t : ℂ)).re) = (∫ t : ℝ, W t * (g t : ℂ)).re at he
  rw [he] at hCmp
  have hRe := Complex.re_le_norm (∫ t : ℝ, W t * (g t : ℂ))
  linarith only [hCmp, hRe, hPair]

end PseudoPrime.PrimeTestBounds.MillerRabin
