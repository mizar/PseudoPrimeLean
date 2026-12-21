/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEM8
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100CoeffBounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100CoeffBounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters
import PseudoPrime.Analysis.RationalGammaPhaseNodes

/-! # Rational error propagation for cutoff-1024 endpoint sums -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Compute the grouped four-term Euler–Maclaurin correction as a rational complex pair.
The rational input is the ordinate, and all products and inverses are exact. -/
def triangleCoefficient (t : ℚ) : ℚ × ℚ :=
  let s : ℚ × ℚ := (1 / 2, t)
  let p3 :=
    Analysis.rationalComplexMul (Analysis.rationalComplexMul s (1 / 2 + 1, t)) (1 / 2 + 2, t)
  let p5 :=
    Analysis.rationalComplexMul (Analysis.rationalComplexMul p3 (1 / 2 + 3, t)) (1 / 2 + 4, t)
  let p7 :=
    Analysis.rationalComplexMul (Analysis.rationalComplexMul p5 (1 / 2 + 5, t)) (1 / 2 + 6, t)
  Analysis.rationalComplexAdd (Analysis.rationalComplexScale 1024 (endpointComplexInv (-1 / 2, t)))
    (Analysis.rationalComplexAdd (1 / 2, 0)
      (Analysis.rationalComplexAdd (Analysis.rationalComplexScale (1 / (12 * 1024)) s)
        (Analysis.rationalComplexAdd (Analysis.rationalComplexScale (-1 / (720 * 1024 ^ 3)) p3)
          (Analysis.rationalComplexAdd (Analysis.rationalComplexScale (1 / (30240 * 1024 ^ 5)) p5)
            (Analysis.rationalComplexScale (-1 / (1209600 * 1024 ^ 7)) p7)))))

/-- The grouped correction is exact at a rational ordinate. -/
theorem triangle_coefficient_cast (t : ℚ) :
    Analysis.rationalComplexCast (triangleCoefficient t) = finiteEM8CoefficientAt 1024 (t : ℝ) := by
  simp only [triangleCoefficient, Analysis.rationalComplexCast_add,
    Analysis.rationalComplexCast_scale, Analysis.rationalComplexCast_mul, endpoint_inv_cast,
    endpoint_pair_cast]
  simp only [finiteEM8CoefficientAt, Rat.cast_add, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_one, Complex.ofReal_ratCast, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Nat.cast_ofNat]
  ring

/-- The finite expression formed from approximate critical powers
and the exact correction at a rational ordinate. -/
def triangleFinite (t : ℚ) (p : ℕ → ℚ × ℚ) : ℚ × ℚ :=
  Analysis.rationalComplexAdd (∑ k ∈ Finset.Icc (1 : ℕ) 1023, p k)
    (Analysis.rationalComplexMul (triangleCoefficient t) (p 1024))

/-- A precision of eleven decimal places per power suffices when the
coefficient norm is bounded by 100. Only powers up to 1024 occur. -/
def TrianglePowers (t : ℚ) (p : ℕ → ℚ × ℚ) : Prop :=
  ∀ k ∈ Finset.Icc (1 : ℕ) 1024,
    ‖(k : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(t : ℝ) * Complex.I)) - Analysis.rationalComplexCast (p k)‖ ≤
      1 / 10 ^ 11

/-- The coefficient size is checked by the sum of the absolute values
of the two rational coordinates. -/
def TriangleCoeffSmall (t : ℚ) : Prop :=
  |(triangleCoefficient t).1| + |(triangleCoefficient t).2| ≤ 100

/-- The total error consists of 1023 ordinary terms and the last
term amplified by at most 100. -/
theorem triangle_finite_error {t : ℚ} {p : ℕ → ℚ × ℚ} (hp : TrianglePowers t p)
    (hc : TriangleCoeffSmall t) :
    ‖finiteEM8At 1024 t - Analysis.rationalComplexCast (triangleFinite t p)‖ ≤ 2 / 10 ^ 8 := by
  let s := -(↑(1 / 2 : ℝ) + ↑(t : ℝ) * Complex.I : ℂ)
  have hsum :
    ‖∑ k ∈ Finset.Icc (1 : ℕ) 1023, ((k : ℂ) ^ s - Analysis.rationalComplexCast (p k))‖ ≤
      1023 * (1 / 10 ^ 11) := by
    apply (norm_sum_le _ _).trans
    have h :=
      Finset.sum_le_sum (s := Finset.Icc (1 : ℕ) 1023)
        (fun k hk ↦
          hp k
            (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (by decide : 1023 ≤ 1024)⟩))
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h
    exact h
  have hcoeff : ‖finiteEM8CoefficientAt 1024 (t : ℝ)‖ ≤ 100 := by
    rw [← triangle_coefficient_cast]
    apply (Analysis.norm_rationalComplexCast_le _).trans
    unfold TriangleCoeffSmall at hc
    exact_mod_cast hc
  have hlast :=
    mul_le_mul hcoeff (hp 1024 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)) (norm_nonneg _)
      (by norm_num only)
  rw [← norm_mul, mul_sub] at hlast
  rw [finiteEM8At_eq_grouped _ (by decide), triangleFinite, Analysis.rationalComplexCast_add,
    Analysis.rationalComplexCast_sum, Analysis.rationalComplexCast_mul, triangle_coefficient_cast,
    add_sub_add_comm, ← Finset.sum_sub_distrib]
  apply (norm_add_le _ _).trans
  exact (add_le_add hsum hlast).trans (by norm_num only)

/-- Rational power approximations meeting the common precision budget
give coordinate enclosures for the whole finite expression. -/
theorem triangle_em8_of_powers {t : ℚ} {p : ℕ → ℚ × ℚ} (hp : TrianglePowers t p)
    (hc : TriangleCoeffSmall t) : TriangleEM8Approx t (triangleFinite t p) := by
  have he := triangle_finite_error hp hc
  have hr := (Complex.abs_re_le_norm _).trans he
  have hi := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact ⟨hr, hi⟩

/-- The endpoint sign check only uses the rational results of the
two finite sums, once the individual power bounds are known. -/
theorem triangle_test_of_powers {r : ℚ} {p q : ℕ → ℚ × ℚ} (hp : TrianglePowers (r - 1 / 1000000) p)
    (hq : TrianglePowers (r + 1 / 1000000) q) (hl : TriangleCoeffSmall (r - 1 / 1000000))
    (hu : TriangleCoeffSmall (r + 1 / 1000000))
    (hd :
      TriangleDotTest (triangleFinite (r - 1 / 1000000) p) (triangleFinite (r + 1 / 1000000) q)) :
    TriangleEM8Test r := by
  exact ⟨_, _, triangle_em8_of_powers hp hl, triangle_em8_of_powers hq hu, hd⟩

/-- Bound all 600 grouped coefficients by exact rational arithmetic.
This step is independent of the approximations to the complex powers. -/
theorem triangle_coefficients (i : Fin 300) :
    TriangleCoeffSmall (triangleCenter i - 1 / 1000000) ∧
      TriangleCoeffSmall (triangleCenter i + 1 / 1000000) := by
  unfold TriangleCoeffSmall
  revert i
  decide +kernel

/-- The remaining endpoint work is to enclose the 1024 powers on
each side and check a rational dot product at each center. -/
def TrianglePowerTest (r : ℚ) : Prop :=
  ∃ p q : ℕ → ℚ × ℚ,
    TrianglePowers (r - 1 / 1000000) p ∧
      TrianglePowers (r + 1 / 1000000) q ∧
      TriangleDotTest (triangleFinite (r - 1 / 1000000) p) (triangleFinite (r + 1 / 1000000) q)

/-- All coefficient bounds are discharged here. The two independent
finite tests imply the desired half-line estimate under RH. -/
theorem psi_6649_of_powers (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hz : ∀ i, TrianglePowerTest (triangleCenter i)) (hg : TriangleSineGrid) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  apply psi_6649_of_em8 hRH hx _ hg
  intro i
  obtain ⟨p, q, hp, hq, hd⟩ := hz i
  obtain ⟨hl, hu⟩ := triangle_coefficients i
  exact triangle_test_of_powers hp hq hl hu hd

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
