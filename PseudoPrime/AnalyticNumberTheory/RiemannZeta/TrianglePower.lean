/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCoefficient
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaPowerLogApprox
public import PseudoPrime.Analysis.ScaledRationalExp
public import PseudoPrime.Analysis.PreciseLogBounds
import PseudoPrime.Analysis.RoundedLogInterval
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PowerBounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints

/-! # Rational critical powers at the triangular box endpoints -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Rational estimate of exp(-(1/2+it)q) with a shared decimal grid.
The two exponents need different numbers of squarings. -/
def trianglePower (t q : ℚ) : ℚ × ℚ :=
  Analysis.rationalComplexMul (Analysis.rationalScaledRealExp (10 ^ 21) (-(1 / 2 : ℚ) * q) 18 6)
    (Analysis.rationalScaledPhase (10 ^ 21) (-t * q) 20 14)

/-- The reduced phase is at most 0.35 on the full height range.
A Taylor approximation and fourteen rounded squares suffice. -/
private theorem triangle_phase_error (v : ℚ) (hv : |(v : ℝ)| ≤ 4000) :
    ‖Complex.exp (Complex.I * (v : ℂ)) -
          Analysis.rationalComplexCast (Analysis.rationalScaledPhase (10 ^ 21) v 20 14)‖ ≤
      (1 / 1000000000000 : ℝ) := by
  have hred : |((v / (2 : ℚ) ^ 14 : ℚ) : ℝ)| ≤ 7 / 20 := by
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos]
    linarith only [hv]
  have hp := pow_le_pow_left₀ (abs_nonneg ((v / (2 : ℚ) ^ 14 : ℚ) : ℝ)) hred 20
  have hsmall : ∀ j < 14, (Analysis.roundedSquareBudget (10 ^ 21) j : ℝ) ≤ 1 := by
    have hc : ∀ j : Fin 14, Analysis.roundedSquareBudget (10 ^ 21) j ≤ 1 := by decide +kernel
    intro j hj
    exact_mod_cast hc ⟨j, hj⟩
  have h :=
    Analysis.norm_scaled_phase_error (by norm_num only : 0 < 10 ^ 21) v 20 14
      (by
        norm_num only; linarith only [hred])
      (by
        norm_num only [Nat.factorial] at hp ⊢; nlinarith only [hp])
      hsmall
  norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at h
  linarith only [h]

/-- The real factor has exponent between -11 and zero.
Six rounded squares suffice for this smaller interval. -/
private theorem triangle_real_error (v : ℚ) (hv0 : v ≤ 0) (hv : |(v : ℝ)| ≤ 11) :
    ‖Complex.exp (v : ℂ) -
          Analysis.rationalComplexCast (Analysis.rationalScaledRealExp (10 ^ 21) v 18 6)‖ ≤
      (1 / 1000000000000 : ℝ) := by
  have hred : |((v / (2 : ℚ) ^ 6 : ℚ) : ℝ)| ≤ 1 / 5 := by
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos]
    linarith only [hv]
  have hp := pow_le_pow_left₀ (abs_nonneg ((v / (2 : ℚ) ^ 6 : ℚ) : ℝ)) hred 18
  have hsmall : ∀ j < 6, (Analysis.roundedSquareBudget (10 ^ 21) j : ℝ) ≤ 1 := by
    have hc : ∀ j : Fin 6, Analysis.roundedSquareBudget (10 ^ 21) j ≤ 1 := by decide +kernel
    intro j hj
    exact_mod_cast hc ⟨j, hj⟩
  have h :=
    Analysis.norm_scaled_real_exp_error (by norm_num only : 0 < 10 ^ 21) v hv0 18 6
      (by
        norm_num only; linarith only [hred])
      (by
        norm_num only [Nat.factorial] at hp ⊢; nlinarith only [hp])
      hsmall
  norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at h
  linarith only [h]

/-- Combine the two factors for the rational log input q.
The bound covers every endpoint and base in the finite sum. -/
theorem triangle_power_error (t q : ℚ) (ht0 : 0 ≤ t) (ht : t ≤ 551) (hq0 : 0 ≤ q) (hq : q ≤ 7) :
    ‖Complex.exp (-((((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) * (q : ℂ)) -
          Analysis.rationalComplexCast (trianglePower t q)‖ ≤
      (3 / 1000000000000 : ℝ) := by
  let v : ℚ := -(1 / 2 : ℚ) * q
  let w : ℚ := -t * q
  have hv0 : v ≤ 0 := by
    dsimp only [v]; nlinarith only [hq0]
  have hvlo : -(11 : ℚ) ≤ v := by
    dsimp only [v]; nlinarith only [hq]
  have hprod := mul_le_mul ht hq hq0 (by norm_num only : (0 : ℚ) ≤ 551)
  have hw0 : w ≤ 0 := by
    dsimp only [w]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) hq0
  have hwlo : -(4000 : ℚ) ≤ w := by
    dsimp only [w]; nlinarith only [hprod]
  have hvR0 : (v : ℝ) ≤ 0 := by exact_mod_cast hv0
  have hvRlo : -(11 : ℝ) ≤ v := by exact_mod_cast hvlo
  have hwR0 : (w : ℝ) ≤ 0 := by exact_mod_cast hw0
  have hwRlo : -(4000 : ℝ) ≤ w := by exact_mod_cast hwlo
  have hv : |(v : ℝ)| ≤ 11 := abs_le.mpr ⟨hvRlo, by linarith only [hvR0]⟩
  have hw : |(w : ℝ)| ≤ 4000 := abs_le.mpr ⟨hwRlo, by linarith only [hwR0]⟩
  have ha : ‖Complex.exp (v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Complex.ofReal_ratCast, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr hvR0
  have hb : ‖Complex.exp (Complex.I * (w : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_ratCast, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num only [zero_mul, sub_zero, Real.exp_zero, le_refl]
  have he := triangle_real_error v hv0 hv
  have hf := triangle_phase_error w hw
  have hp := norm_endpoint_product _ _ _ _ ha hb he hf
  have heq :
    (-((((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) * (q : ℂ) =
      (v : ℂ) + Complex.I * (w : ℂ) := by
    dsimp only [v, w]
    simp only [Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [Complex.ofReal_ratCast]
    ring
  rw [heq, Complex.exp_add]
  change
    ‖Complex.exp (v : ℂ) * Complex.exp (Complex.I * (w : ℂ)) -
          Analysis.rationalComplexCast
            (Analysis.rationalComplexMul (Analysis.rationalScaledRealExp (10 ^ 21) v 18 6)
              (Analysis.rationalScaledPhase (10 ^ 21) w 20 14))‖ ≤
      _
  rw [Analysis.rationalComplexCast_mul]
  linarith only [hp]

/-- Transfer the rational approximation to the actual power using
an absolute logarithm error of at most 12 times 10⁻¹⁵. -/
theorem triangle_power_log {t q : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 551) (hq0 : 0 ≤ q) (hq : q ≤ 7) {k : ℕ}
    (hk : 1 ≤ k) (hl : |Real.log k - (q : ℝ)| ≤ 12 / 10 ^ 15) :
    ‖(k : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(t : ℝ) * Complex.I)) -
          Analysis.rationalComplexCast (trianglePower t q)‖ ≤
      1 / 10 ^ 11 := by
  let s := (↑(1 / 2 : ℝ) + ↑(t : ℝ) * Complex.I : ℂ)
  have hr : 0 ≤ s.re := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    norm_num only
  have hs : ‖s‖ ≤ 552 := by
    apply (norm_add_le _ _).trans
    have ht' : (t : ℝ) ≤ 551 := by exact_mod_cast ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos one_pos), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast ht0 : (0 : ℝ) ≤ t),
      Complex.norm_I, mul_one]
    linarith only [ht']
  have he :=
    (norm_cpow_log_approx s hr k hk q hq0 hl).trans
      (mul_le_mul_of_nonneg_right hs (by norm_num only))
  exact
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add he (triangle_power_error t q ht0 ht hq0 hq)).trans (by norm_num only))

/-- The same logarithm is used for all ordinates. The downward
rounding of the upper endpoint costs at most one decimal grid step. -/
def triangleLog (n : ℕ) : ℚ :=
  Analysis.rationalGridFloor (10 ^ 15) (Analysis.rationalPreciseLogUpper n (n.log2 + 1) 64)

/-- The logarithm check is uniform over all bases up to 1024.
At most eleven binary shifts are needed. -/
theorem triangle_log_error {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 1024) :
    0 ≤ triangleLog n ∧ triangleLog n ≤ 7 ∧ |Real.log n - (triangleLog n : ℝ)| ≤ 12 / 10 ^ 15 := by
  let j := n.log2 + 1
  let U := Analysis.rationalPreciseLogUpper n j 64
  have hj : j ≤ 11 := (Nat.log2_lt (Nat.ne_of_gt hn)).mpr (hu.trans_lt (by decide))
  have hjQ : (j : ℚ) ≤ 11 := by exact_mod_cast hj
  obtain ⟨h0, h1⟩ := Analysis.binary_log_displacement hn
  have ha : |(1 : ℚ) - n / 2 ^ j| < 1 := by
    rw [abs_of_nonneg h0]
    exact h1.trans_lt (by norm_num only)
  have hw := Analysis.precise_log_width (N := (n : ℚ)) (j := j) 64 h0 h1
  have hd : U - Analysis.rationalPreciseLogLower n j 64 ≤ 12 / 10 ^ 15 := by linarith only [hw, hjQ]
  have hc :=
    Analysis.rounded_log_enclosure (G := 10 ^ 15) (by decide) hd
      (by norm_num only [Nat.cast_pow, Nat.cast_ofNat])
  have he := Analysis.rational_precise_log_bounds (Nat.cast_pos.mpr hn) j 64 ha
  rw [Rat.cast_natCast] at he
  have hp : 0 ≤ U :=
    (Rat.cast_nonneg (K := ℝ)).mp
      ((Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)).trans he.2)
  have hcheck :
    Analysis.rationalPreciseLogCheck n j 64 (triangleLog n - 12 / 10 ^ 15)
        (triangleLog n + 12 / 10 ^ 15) =
      true :=
    decide_eq_true ⟨Nat.cast_pos.mpr hn, ha, hc.1, hc.2⟩
  have ht := Analysis.rational_precise_log_check_sound hcheck
  simp only [Rat.cast_natCast, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat] at ht
  have hl : Real.log n ≤ 10 * Real.log 2 := by
    have h :=
      Real.log_le_log (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
        (show (n : ℝ) ≤ 2 ^ (10 : ℕ) by exact_mod_cast hu)
    rw [Real.log_pow] at h
    norm_num only at h
    exact h
  refine ⟨Analysis.rational_grid_floor_nonneg hp, ?_, abs_le.mpr ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_ofNat]
    linarith only [hl, ht.1, Real.log_two_lt_d9]
  · constructor <;> linarith only [ht.1, ht.2]

/-- The rational function used in the finite sum approximates every
required power uniformly over the box height range. -/
theorem triangle_powers {t : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 551) :
    TrianglePowers t (fun n ↦ trianglePower t (triangleLog n)) := by
  intro k hk
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hl, hu, he⟩ := triangle_log_error ha hb
  exact triangle_power_log ht0 ht hl hu ha he

/-- Evaluate a rational approximation to the grouped EM8 expression
by substituting the certified rational powers. -/
def triangleValue (t : ℚ) : ℚ × ℚ :=
  triangleFinite t (fun n ↦ trianglePower t (triangleLog n))

/-- A single exact rational dot test for the proposed center.
This calculation contains no real functions. -/
def triangleCheck (r : ℚ) : Bool :=
  let p := triangleValue (r - 1 / 1000000)
  let q := triangleValue (r + 1 / 1000000)
  let e : ℚ := 1 / 20000000
  decide (p.1 * q.1 + p.2 * q.2 + e * (|p.1| + |q.1| + |p.2| + |q.2| + 2 * e) < 0)

/-- If the rational sign test succeeds, the two actual sets of
critical powers meet all requirements at this center. -/
theorem triangle_power_test (i : Fin 300) (h : triangleCheck (triangleCenter i) = true) :
    TrianglePowerTest (triangleCenter i) := by
  obtain ⟨hl, hu⟩ := centers_range i
  refine
    ⟨_, _, triangle_powers (by linarith only [hl]) (by linarith only [hu]),
      triangle_powers (by linarith only [hl]) (by linarith only [hu]), ?_⟩
  unfold triangleCheck at h
  dsimp only at h
  have he := of_decide_eq_true h
  exact he

/-- The 300 rational checks remove all zeta-specific numerical
hypotheses. The sine grid is the other independent computation. -/
theorem psi_6649_of_checks (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hz : ∀ i, triangleCheck (triangleCenter i) = true) (hg : TriangleSineGrid) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_powers hRH hx (fun i ↦ triangle_power_test i (hz i)) hg

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
