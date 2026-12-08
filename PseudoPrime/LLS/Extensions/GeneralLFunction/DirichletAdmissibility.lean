/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.ExtensionsDirichletSpecialization
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import PseudoPrime.AnalyticNumberTheory.General.EntireOrder
public import PseudoPrime.AnalyticNumberTheory.General.ZeroMeanSquareConductor
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogarithmicEndpoints

/-!
# Analytic admissibility of degree-one Dirichlet L-function data

Character series and Euler products, entire continuation, gamma normalization, logarithmic
growth and the conjugate functional equation verify all fields of general admissibility.
The final conditional theorem specializes the generalized logarithmic formula to Lemma 2.5.
-/

@[expose] public section

namespace PseudoPrime.LLS.Extensions.GeneralLFunction

/-- The degree-one Euler factor is the character Euler factor, for any index and complex argument.
Evaluate the singleton product and rewrite division as a negative complex power.
This identifies the convergent character Euler product with the general data. -/
theorem ofDirichletCharacter_eulerFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ)
    (s : ℂ) : (ofDirichletCharacter χ).eulerFactor p s = (1 - χ p * (p : ℂ) ^ (-s))⁻¹ := by
  change (∏ _j : Fin 1, (1 - χ p / (p : ℂ) ^ s)⁻¹) = _
  rw [Fin.prod_univ_one, div_eq_mul_inv, ← Complex.cpow_neg]

/-- For Re s > 1, the principal logarithms of the degree-one Euler factors are summable.
Restrict the norm-summable character series to primes. Each prime value has norm less than one,
so its complementary factor lies in the slit plane and logarithmic inversion is valid.
This supplies absolute logarithmic convergence in analytic admissibility. -/
theorem ofDirichletCharacter_logEulerFactor_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ Complex.log ((ofDirichletCharacter χ).eulerFactor p s)) := by
  let f := dirichletSummandHom χ (Complex.ne_zero_of_one_lt_re hs)
  have hnorm : Summable (fun n ↦ ‖f n‖) := summable_dirichletSummand χ hs
  have hsum := (hnorm.of_norm.subtype Nat.Prime).clog_one_sub.neg
  apply hsum.congr
  intro p
  have hp : ‖f (p : ℕ)‖ < 1 := hnorm.of_norm.norm_lt_one (f := f.toMonoidHom) p.property.one_lt
  have hslit : 1 - f (p : ℕ) ∈ Complex.slitPlane := by
    simpa only [sub_eq_add_neg] using
      Complex.mem_slitPlane_of_norm_lt_one ((norm_neg _).trans_lt hp)
  rw [ofDirichletCharacter_eulerFactor]
  change -Complex.log (1 - f (p : ℕ)) = Complex.log (1 - f (p : ℕ))⁻¹
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)]

/-- For Re s > 1, the degree-one series and Euler product converge to the continued L-function,
and the Euler-factor logarithms are summable. Identify the local factors and apply mathlib's
character series and product formulas. No primitivity or RH is required. -/
theorem ofDirichletCharacter_convergence {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable (ofDirichletCharacter χ).coefficient s ∧
      (ofDirichletCharacter χ).L s = LSeries (ofDirichletCharacter χ).coefficient s ∧
      Multipliable (fun p : Nat.Primes ↦ (ofDirichletCharacter χ).eulerFactor p s) ∧
      Summable (fun p : Nat.Primes ↦ Complex.log ((ofDirichletCharacter χ).eulerFactor p s)) ∧
      (ofDirichletCharacter χ).L s =
        ∏' p : Nat.Primes, (ofDirichletCharacter χ).eulerFactor p s := by
  have hfac :
    (fun p : Nat.Primes ↦ (ofDirichletCharacter χ).eulerFactor p s) =
      (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-s))⁻¹) :=
    funext (fun p ↦ ofDirichletCharacter_eulerFactor χ p s)
  have hprod := χ.LSeries_eulerProduct_hasProd hs
  refine
    ⟨χ.LSeriesSummable_of_one_lt_re hs, χ.LFunction_eq_LSeries hs, ?_,
      ofDirichletCharacter_logEulerFactor_summable χ hs, ?_⟩
  · rw [hfac]
    exact hprod.multipliable
  · rw [hfac]
    exact (χ.LFunction_eq_LSeries hs).trans hprod.tprod_eq.symm

/-- For a nontrivial character, the normalized completion is entire.
Its conductor power is entire because the modulus is nonzero; multiply by the parity constant
and the entire character completion. This proves the continuation field of admissibility. -/
theorem ofDirichletCharacter_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) : Differentiable ℂ (ofDirichletCharacter χ).completed := by
  exact
    (((differentiable_id.div_const 2).const_cpow
              (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))).mul_const
          _).mul
      (DirichletCharacter.differentiable_completedLFunction hne)

/-- The positive square root of pi equals its complex power with exponent one half.
Use the real square-root power formula and compatibility of real and complex powers.
This converts the odd-character gamma normalization. -/
private theorem pi_half : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- The general degree-one gamma factor is the character gamma factor times its parity constant.
The singleton product and even normalization are immediate; for odd parity, split the pi power
and identify its half power with sqrt pi. This identifies the prescribed completion. -/
theorem ofDirichletCharacter_gammaFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (ofDirichletCharacter χ).gammaFactor s =
      (if χ (-1) = 1 then 1 else (Real.sqrt Real.pi : ℂ)) * χ.gammaFactor s := by
  change
    (Real.pi : ℂ) ^ (-(((1 : ℕ) : ℂ) * s) / 2) *
        (∏ _j : Fin 1, Complex.Gamma ((s + if χ (-1) = 1 then 0 else 1) / 2)) =
      _
  rw [Fin.prod_univ_one, Nat.cast_one, one_mul]
  by_cases he : χ (-1) = 1
  · rw [ite_eq_left he, add_zero, ite_eq_left he, one_mul]
    exact ((show χ.Even from he).gammaFactor_def s).symm
  · rw [ite_eq_right he, ite_eq_right he]
    have ho : χ.Odd := (χ.even_or_odd).resolve_left he
    rw [ho.gammaFactor_def, Complex.Gammaℝ_def]
    have hx : -s / 2 = -(s + 1) / 2 + 1 / 2 := by ring
    rw [hx, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), pi_half]
    ring

/-- The character gamma factor is nonzero on Re s > 0.
Apply right-half-plane nonvanishing of Gamma-real to either parity, shifting by one if odd.
This permits recovering the completion from the ordinary L-function. -/
private theorem character_gammaFactor_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith only [hs]

/-- On Re s > 0, the normalized completion equals the conductor power times the general gamma
factor and the ordinary L-function. The nonzero character gamma factor permits division
cancellation; the parity normalization identifies both gamma factors.
This proves compatibility of the entire continuation with the prescribed product. -/
theorem dirichlet_completed_gamma_product {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) :
    (ofDirichletCharacter χ).completed s =
      (q : ℂ) ^ (s / 2) * (ofDirichletCharacter χ).gammaFactor s * χ.LFunction s := by
  have hs0 : s ≠ 0 := fun h ↦ (ne_of_gt hs) (congrArg Complex.re h)
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
  have hF := (eq_div_iff (character_gammaFactor_ne_zero χ hs)).mp hL
  rw [ofDirichletCharacter_gammaFactor]
  change (q : ℂ) ^ (s / 2) * _ * χ.completedLFunction s = _
  rw [← hF]
  ring

open PseudoPrime.AnalyticNumberTheory.DirichletLFunction in
/-- Conjugating the normalized completion at 1-conj s gives the inverse-character completion
at 1-s with the same real normalization. Conjugation preserves positive-real complex powers
and the parity constant. This prepares the general conjugate functional equation. -/
private theorem normalized_completion_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (starRingEnd ℂ) ((ofDirichletCharacter χ).completed (1 - (starRingEnd ℂ) s)) =
      (q : ℂ) ^ ((1 - s) / 2) * (if χ (-1) = 1 then 1 else (Real.sqrt Real.pi : ℂ)) *
        χ⁻¹.completedLFunction (1 - s) := by
  change
    (starRingEnd ℂ)
        ((q : ℂ) ^ ((1 - (starRingEnd ℂ) s) / 2) *
          (if χ (-1) = 1 then 1 else (Real.sqrt Real.pi : ℂ)) *
          χ.completedLFunction (1 - (starRingEnd ℂ) s)) =
      _
  have harg : (q : ℂ).arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))))
  have hc := Complex.conj_cpow (q : ℂ) ((1 - s) / 2) harg
  simp only [map_div₀, map_sub, map_one, map_ofNat, Complex.conj_natCast] at hc
  rw [map_mul, map_mul, ← hc, AnalyticNumberTheory.DirichletLFunction.completed_conj]
  simp only [map_sub, map_one, Complex.conj_conj]
  split_ifs
  · rw [map_one]
  · rw [Complex.conj_ofReal]

/-- For a primitive character, the normalized completion satisfies the conjugate functional
equation with the character root number. Combine reflection and conjugation of the original
completion; the conductor powers add to the reflected exponent. No RH is required. -/
theorem ofDirichletCharacter_functionalEquation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (s : ℂ) :
    (ofDirichletCharacter χ).completed s =
      χ.rootNumber *
        (starRingEnd ℂ) ((ofDirichletCharacter χ).completed (1 - (starRingEnd ℂ) s)) := by
  rw [normalized_completion_conj]
  change (q : ℂ) ^ (s / 2) * _ * χ.completedLFunction s = _
  have hFE := hp.completedLFunction_one_sub (1 - s)
  rw [show (1 : ℂ) - (1 - s) = s from by ring] at hFE
  have hpow : (q : ℂ) ^ (s / 2) * (q : ℂ) ^ ((1 - s) - 1 / 2) = (q : ℂ) ^ ((1 - s) / 2) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
    congr 1
    ring
  rw [hFE]
  calc
    _ =
        χ.rootNumber * ((q : ℂ) ^ (s / 2) * (q : ℂ) ^ ((1 - s) - 1 / 2)) *
          (if χ (-1) = 1 then 1 else (Real.sqrt Real.pi : ℂ)) *
          χ⁻¹.completedLFunction (1 - s) :=
      by ring
    _ = _ := by
      rw [hpow]
      ring

open PseudoPrime.AnalyticNumberTheory.DirichletLFunction in
/-- The root number of a primitive nontrivial character has norm one.
Apply the normalized conjugate functional equation twice at zero and cancel its nonzero value.
The resulting squared-norm identity and nonnegativity give unit norm for admissibility. -/
theorem ofDirichletCharacter_rootNumber_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) : ‖χ.rootNumber‖ = 1 := by
  have h0ne : (ofDirichletCharacter χ).completed 0 ≠ 0 := fun h ↦
    completed_zero_ne_zero_of_primitive hp hne
      ((ofDirichletCharacter_completed_eq_zero_iff χ 0).mp h)
  have h0 := ofDirichletCharacter_functionalEquation χ hp 0
  have h1 := ofDirichletCharacter_functionalEquation χ hp 1
  simp only [map_zero, sub_zero] at h0
  simp only [map_one, sub_self] at h1
  rw [h1, map_mul, Complex.conj_conj] at h0
  have hn := congrArg norm h0
  simp only [norm_mul, Complex.norm_conj] at hn
  have he :
    1 * ‖(ofDirichletCharacter χ).completed 0‖ =
      (‖χ.rootNumber‖ * ‖χ.rootNumber‖) * ‖(ofDirichletCharacter χ).completed 0‖ := by
    rw [one_mul, mul_assoc]
    exact hn
  have hs := mul_right_cancel₀ (norm_ne_zero_iff.mpr h0ne) he
  nlinarith only [hs, norm_nonneg χ.rootNumber]

/-- The norm of the conductor power is bounded by exp(q norm s) for nonzero modulus.
Express its norm by a real power, use Re s <= norm s and log q <= q, then compare exponents.
This absorbs conductor normalization into the growth envelope. -/
private theorem conductor_scale_bound {q : ℕ} [NeZero q] (s : ℂ) :
    ‖(q : ℂ) ^ (s / 2)‖ ≤ Real.exp ((q : ℝ) * ‖s‖) := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), Complex.div_ofNat_re,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (Complex.re_le_norm s) (Real.log_natCast_nonneg q)
  have h₂ := mul_le_mul_of_nonneg_right (Real.log_le_self (Nat.cast_nonneg q)) (norm_nonneg s)
  nlinarith only [h₁, h₂, mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s)]

/-- The parity normalization is bounded in norm by exp(1+sqrt pi).
Both possible constants are at most 1+sqrt pi, which is bounded by the exponential.
This absorbs the constant normalization into the growth envelope. -/
private theorem parity_scale_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖(if χ (-1) = 1 then 1 else (Real.sqrt Real.pi : ℂ))‖ ≤ Real.exp (1 + Real.sqrt Real.pi) := by
  have h : ‖(if χ (-1) = 1 then 1 else (Real.sqrt Real.pi : ℂ))‖ ≤ 1 + Real.sqrt Real.pi := by
    split_ifs
    · rw [norm_one]
      linarith only [Real.sqrt_nonneg Real.pi]
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg Real.pi)]
      linarith only
  exact
    h.trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (1 + Real.sqrt Real.pi)))

open PseudoPrime.AnalyticNumberTheory.DirichletLFunction in
/-- For a primitive nontrivial character at modulus at least two and norm s >= 1,
the normalized completion has a positive exponential envelope proportional to
(norm s+3) log(norm s+3). Combine the existing ball bound with conductor and parity bounds.
This supplies the quantitative input to order-at-most-one growth. -/
private theorem normalized_completion_envelope {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (s : ℂ) (hs : 1 ≤ ‖s‖) :
    ‖(ofDirichletCharacter χ).completed s‖ ≤
      Real.exp
        (((q : ℝ) + (1 + Real.sqrt Real.pi) + (4 * (q : ℝ) + 3)) *
          ((‖s‖ + 3) * Real.log (‖s‖ + 3))) := by
  have hF :=
    (norm_completed_le_completedBallBound (Nat.lt_of_succ_le hq) hp hne (inv_ne_one.mpr hne)
          (norm_nonneg s) (le_refl ‖s‖)).trans
      (completedLFunctionBallBound_le_exp hq hs)
  have hL := one_le_log_add_three hs
  have hX : ‖s‖ ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3) := by
    have h := mul_le_mul_of_nonneg_left hL (by linarith only [norm_nonneg s] : 0 ≤ ‖s‖ + 3)
    nlinarith only [h]
  have hX1 : 1 ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3) := hs.trans hX
  change ‖(q : ℂ) ^ (s / 2) * _ * χ.completedLFunction s‖ ≤ _
  rw [norm_mul, norm_mul]
  calc
    _ ≤
        Real.exp ((q : ℝ) * ‖s‖) * Real.exp (1 + Real.sqrt Real.pi) *
          Real.exp ((4 * (q : ℝ) + 3) * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      mul_le_mul
        (mul_le_mul (conductor_scale_bound s) (parity_scale_bound χ) (norm_nonneg _)
          (Real.exp_pos _).le)
        hF (norm_nonneg _) (by positivity)
    _ =
        Real.exp
          ((q : ℝ) * ‖s‖ + (1 + Real.sqrt Real.pi) +
            (4 * (q : ℝ) + 3) * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg q)
      have h₂ :=
        mul_le_mul_of_nonneg_left hX1
          (by linarith only [Real.sqrt_nonneg Real.pi] : 0 ≤ 1 + Real.sqrt Real.pi)
      nlinarith only [h₁, h₂]

/-- Primitive nontrivial character data at modulus at least two have completion
of order at most one.
Apply the positive logarithmic exponential envelope and its real-power comparison.
This proves the growth field in analytic admissibility, without RH. -/
theorem ofDirichletCharacter_hasOrderAtMostOne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) :
    AnalyticNumberTheory.General.HasOrderAtMostOne (ofDirichletCharacter χ).completed := by
  apply
    AnalyticNumberTheory.General.hasOrderAtMostOne_of_exp_norm_mul_log_bound
      (ofDirichletCharacter χ).completed
      (show 0 < (q : ℝ) + (1 + Real.sqrt Real.pi) + (4 * (q : ℝ) + 3) by
        nlinarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q), Real.sqrt_nonneg Real.pi])
  exact normalized_completion_envelope χ hq hp hne

/-- For a primitive nonprincipal Dirichlet character satisfying individual RH,
the normalized completed zero sums obey the width-two Gram prefix bound.
The conductor cap is taken on the line of real part five halves. -/
theorem dirichlet_critical_prefix_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (S : Finset ℂ) (b : ℂ → ℂ) {C : ℝ}
    (hC₀ : 1 ≤ C)
    (hC :
      ∀ ρ ∈ S,
        AnalyticNumberTheory.General.analyticConductor q (ofDirichletCharacter χ).shift
            (((5 / 2 : ℝ) : ℂ) + ρ.im * Complex.I) ≤
          C)
    (t : ℝ) :
    let F := (ofDirichletCharacter χ).completed
    let B :=
      Real.log C + AnalyticNumberTheory.Gamma.digammaLogErrorBound +
        2 * ∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 2 : ℝ)
    PseudoPrime.Analysis.ExponentialMeanSquare.energy
        (PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
            (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * b ρ) t)) ≤
      B * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖b ρ‖ ^ 2 := by
  intro F B
  have hcrit (ρ : ℂ) (hz : F ρ = 0) : ρ.re = 1 / 2 :=
    AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp
      (inv_ne_one.mpr hne) ((ofDirichletCharacter_completed_eq_zero_iff χ ρ).mp hz)
  have hR₀ : 0 ≤ B := by
    exact
      add_nonneg
        (add_nonneg (Real.log_nonneg hC₀)
          (tsum_nonneg fun _ ↦ div_nonneg (by norm_num only) (sq_nonneg _)))
        (mul_nonneg zero_le_two
          (tsum_nonneg fun n ↦
            div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hε := AnalyticNumberTheory.DirichletLFunction.rootNumber_ne_zero_of_primitive hp
  have hright (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := fun hz ↦ by linarith only [hs, hcrit s hz]
  have h0 : F 0 ≠ 0 := fun hz ↦ by
    have h := hcrit 0 hz
    norm_num only [Complex.zero_re] at h
  have hB : 0 ≤ B / 2 := div_nonneg hR₀ zero_le_two
  have hfinal :=
    AnalyticNumberTheory.General.critical_zero_prefix_energy_le hε
      (ofDirichletCharacter_functionalEquation χ hp) hright
      (ofDirichletCharacter_differentiable χ hne) h0
      (ofDirichletCharacter_hasOrderAtMostOne χ hq hp hne) hcrit S b hB
  rw [show B = 2 * (B / 2) by ring]
  refine hfinal (fun ρ hρ ↦ ?_) t
  let s : ℂ := ((5 / 2 : ℝ) : ℂ) + ρ.im * Complex.I
  let κ : Fin 1 → ℂ := fun _ ↦ if χ (-1) = 1 then 0 else 1
  let P := fun z : ℂ ↦
    (q : ℂ) ^ (z / 2) * AnalyticNumberTheory.General.archimedeanGammaFactor κ z * χ.LFunction z
  have hs : s.re = 5 / 2 := by
    norm_num only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
  have hs₁ : 1 < s.re := by linarith only [hs]
  have he : F =ᶠ[nhds s] P := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (zero_lt_one.trans hs₁)] with
      z hz
    have heq := dirichlet_completed_gamma_product χ hz
    change F z = _ at heq
    rw [heq]
    dsimp only [P, gammaFactor, ofDirichletCharacter,
      AnalyticNumberTheory.General.archimedeanGammaFactor,
      AnalyticNumberTheory.General.archimedeanGammaProduct, κ]
    simp only [Nat.cast_one, one_mul]
    rw [show -z / 2 = (-1 / 2 : ℂ) * z by ring]
  change (logDeriv F s).re ≤ B / 2
  rw [(logDeriv_congr_nhds he).eq_of_nhds]
  have hκ (j : Fin 1) : -1 < (κ j).re := by
    change -1 < (if χ (-1) = 1 then (0 : ℂ) else 1).re
    split_ifs <;> norm_num only [Complex.zero_re, Complex.one_re]
  have ha (n : ℕ) :
    ‖AnalyticNumberTheory.DirichletLFunction.twistedMangoldtCoefficient χ n‖ ≤ Real.log n := by
    rw [AnalyticNumberTheory.DirichletLFunction.twistedMangoldtCoefficient, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact
      (mul_le_mul_of_nonneg_right (χ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg).trans
        (by simpa only [one_mul] using (ArithmeticFunction.vonMangoldt_le_log (n := n)))
  have hL : (logDeriv χ.LFunction s).re ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 2 : ℝ) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [AnalyticNumberTheory.DirichletLFunction.L_logDeriv_eq_neg_mangoldtSeries χ hs₁, norm_neg]
    simpa only [hs] using AnalyticNumberTheory.General.norm_series_le_log_coeff ha hs₁
  have h :=
    AnalyticNumberTheory.General.re_logDeriv_le_critical_of_arithmetic
      ((by decide : 1 ≤ 2).trans hq) 0 κ hκ (F := P)
      (fun z _ _ ↦ by simp only [P, zpow_zero, one_mul]) hs
      (χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) hs₁.le)
      (χ.differentiableAt_LFunction s (Or.inr hne)) hL (hC ρ hρ)
  dsimp only [B]
  norm_num only [Int.cast_zero, abs_zero, mul_zero, zero_add, Nat.cast_one, one_mul] at h
  linarith only [h]

/-- For a finite set of ordinates of absolute height at most `H`, the
Dirichlet conductor cap can be taken to be `q * (H + 13/2)`. -/
theorem dirichlet_critical_energy_at_height {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (S : Finset ℂ) (b : ℂ → ℂ) {H : ℝ}
    (hH : 0 ≤ H) (hheight : ∀ ρ ∈ S, |ρ.im| ≤ H) (t : ℝ) :
    let F := (ofDirichletCharacter χ).completed
    let B :=
      Real.log ((q : ℝ) * (H + 13 / 2)) + AnalyticNumberTheory.Gamma.digammaLogErrorBound +
        2 * ∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 2 : ℝ)
    PseudoPrime.Analysis.ExponentialMeanSquare.energy
        (PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
            (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * b ρ) t)) ≤
      B * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖b ρ‖ ^ 2 := by
  have hq₀ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq)
  refine
    dirichlet_critical_prefix_energy χ hq hp hne hRH S b
      (one_le_mul_of_one_le_of_one_le hq₀ (by linarith only [hH])) ?_ t
  intro ρ hρ
  unfold AnalyticNumberTheory.General.analyticConductor
  let κ : Fin 1 → ℂ := fun _ ↦ if χ (-1) = 1 then 0 else 1
  change (q : ℝ) * (∏ j : Fin 1, (‖((5 / 2 : ℝ) : ℂ) + ρ.im * Complex.I + κ j‖ + 3)) ≤ _
  rw [Fin.prod_univ_one]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  have hκ : ‖κ 0‖ ≤ 1 := by
    change ‖if χ (-1) = 1 then (0 : ℂ) else 1‖ ≤ 1
    split_ifs <;> norm_num only [norm_zero, norm_one, zero_le_one, le_refl]
  have hs := norm_add_le (((5 / 2 : ℝ) : ℂ) + ρ.im * Complex.I) (κ 0)
  have ht := norm_add_le (((5 / 2 : ℝ) : ℂ)) ((ρ.im : ℂ) * Complex.I)
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 5 / 2), norm_mul, Complex.norm_I, mul_one] at ht
  linarith only [hs, ht, hκ, hheight ρ hρ]

/-- The normalizing conductor and parity factors do not change the
zero multiplicities of a nonprincipal completed Dirichlet L-function. -/
theorem dirichlet_normalized_order_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (z : ℂ) :
    analyticOrderNatAt (ofDirichletCharacter χ).completed z =
      analyticOrderNatAt χ.completedLFunction z := by
  let e : ℂ := if χ (-1) = 1 then 1 else ↑(Real.sqrt Real.pi)
  have he : e ≠ 0 := by
    dsimp only [e]
    split_ifs
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let f := fun w : ℂ ↦ (q : ℂ) ^ (w / 2) * e
  have hfa : AnalyticAt ℂ f z :=
    (analyticAt_const.cpow (analyticAt_id.div_const (c := (2 : ℂ)))
          (Complex.ofReal_mem_slitPlane.mpr hq)).mul
      analyticAt_const
  have hfn : f z ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))) he
  change (analyticOrderAt (fun w ↦ f w * χ.completedLFunction w) z).toNat = _
  have hχ := (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  rw [analyticOrderAt_fun_mul hfa hχ, analyticOrderAt_eq_zero.mpr (Or.inr hfn), zero_add]
  rfl

/-- Center the frequencies at a chosen ordinate before the Sobolev step.
The point bound spends the bandwidth, while the analytic conductor still uses
the absolute height. Gram energy is unchanged by a common frequency shift. -/
theorem dirichlet_critical_centered_sum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (S : Finset ℂ) (b : ℂ → ℂ) {H : ℝ}
    (hH : 0 ≤ H) (hheight : ∀ ρ ∈ S, |ρ.im| ≤ H) {c W : ℝ} (hW : 0 ≤ W)
    (hband : ∀ ρ ∈ S, |ρ.im - c| ≤ W) :
    let B :=
      Real.log ((q : ℝ) * (H + 13 / 2)) + AnalyticNumberTheory.Gamma.digammaLogErrorBound +
        2 * ∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 2 : ℝ)
    let m := fun ρ ↦ (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
    ‖∑ ρ ∈ S, (m ρ : ℂ) * b ρ‖ ^ 2 ≤ (1 + W) * (B * ∑ ρ ∈ S, m ρ * ‖b ρ‖ ^ 2) := by
  intro B m
  let a := fun ρ ↦ (m ρ : ℂ) * b ρ
  let A := B * ∑ ρ ∈ S, m ρ * ‖b ρ‖ ^ 2
  have henergy (v : ℂ → ℂ) :
    Analysis.ExponentialMeanSquare.energy
        (Analysis.ExponentialMeanSquare.exponentialSum S Complex.im (fun ρ ↦ (m ρ : ℂ) * v ρ)) ≤
      B * ∑ ρ ∈ S, m ρ * ‖v ρ‖ ^ 2 := by
    have h := dirichlet_critical_energy_at_height χ hq hp hne hRH S v hH hheight H
    dsimp only at h
    simp only [dirichlet_normalized_order_eq χ hne] at h
    refine (le_of_eq (congrArg Analysis.ExponentialMeanSquare.energy ?_)).trans h
    funext u
    unfold Analysis.ExponentialMeanSquare.exponentialSum
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Analysis.ExponentialMeanSquare.heightCoefficients,
      ite_eq_left ((le_abs_self _).trans (hheight ρ hρ))]
  let γ := fun ρ : ℂ ↦ ρ.im - c
  have hshift (v : ℂ → ℂ) :
    Analysis.ExponentialMeanSquare.energy (Analysis.ExponentialMeanSquare.exponentialSum S γ v) =
      Analysis.ExponentialMeanSquare.energy
        (Analysis.ExponentialMeanSquare.exponentialSum S Complex.im v) := by
    simp only [Analysis.ExponentialMeanSquare.energy_exponentialSum, γ, sub_sub_sub_cancel_right]
  have hE := (hshift a).le.trans (henergy b)
  have hA : 0 ≤ A := (Analysis.ExponentialMeanSquare.energy_nonneg _).trans hE
  have hD := henergy (fun ρ ↦ Complex.I * ((ρ.im - c : ℝ) : ℂ) * b ρ)
  have hB : 0 ≤ B := by
    apply
      add_nonneg
        (add_nonneg (Real.log_nonneg _)
          (tsum_nonneg fun _ ↦ div_nonneg (by norm_num only) (sq_nonneg _)))
        (mul_nonneg zero_le_two
          (tsum_nonneg fun _ ↦
            div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    exact
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq))
        (by linarith only [hH])
  have hsum :
    (∑ ρ ∈ S, m ρ * ‖Complex.I * ((ρ.im - c : ℝ) : ℂ) * b ρ‖ ^ 2) ≤
      W ^ 2 * ∑ ρ ∈ S, m ρ * ‖b ρ‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ hρ
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow]
    calc
      _ = |ρ.im - c| ^ 2 * (m ρ * ‖b ρ‖ ^ 2) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hband ρ hρ) 2)
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hD' :
    Analysis.ExponentialMeanSquare.energy
        (Analysis.ExponentialMeanSquare.exponentialSum S γ
          (fun ρ ↦ Complex.I * ((ρ.im - c : ℝ) : ℂ) * a ρ)) ≤
      W ^ 2 * A := by
    rw [hshift]
    simp only [a, mul_left_comm (Complex.I * _)]
    exact
      hD.trans
        ((mul_le_mul_of_nonneg_left hsum hB).trans_eq
          (by
            dsimp only [A]; ring))
  have h :=
    Analysis.ExponentialMeanSquare.exponentialSum_point_le_of_energy S γ a (A := A / 4)
      (div_nonneg hA (by norm_num only)) hW (hE.trans_eq (by ring)) (hD'.trans_eq (by ring))
  simpa only [Analysis.ExponentialMeanSquare.exponentialSum, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, a, show 4 * (1 + W) * (A / 4) = (1 + W) * A by ring] using h

/-- For a finite set of primitive Dirichlet zeros under individual RH,
the explicit height budget bounds the squared norm of the sum at any
chosen coefficient phases. A set consisting only of a height block spends
the coefficient mass of that block. -/
theorem dirichlet_critical_zero_sum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ)
    (S : Finset ℂ) (b : ℂ → ℂ) {H : ℝ} (hH : 0 ≤ H) (hheight : ∀ ρ ∈ S, |ρ.im| ≤ H) :
    let B :=
      Real.log ((q : ℝ) * (H + 13 / 2)) + AnalyticNumberTheory.Gamma.digammaLogErrorBound +
        2 * ∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 2 : ℝ)
    let m := fun ρ ↦ (analyticOrderNatAt χ.completedLFunction ρ : ℝ)
    ‖∑ ρ ∈ S, (m ρ : ℂ) * b ρ‖ ^ 2 ≤ (1 + H) * (B * ∑ ρ ∈ S, m ρ * ‖b ρ‖ ^ 2) :=
  dirichlet_critical_centered_sum_le χ hq hp hne hRH S b hH hheight (c := 0) hH
    (fun ρ hρ ↦ by simpa only [sub_zero] using hheight ρ hρ)

/-- Primitive nontrivial characters at modulus at least two give analytically admissible degree-one
L-function data. Character bounds prove the arithmetic fields; convergent series and products,
gamma compatibility, entire continuation, order-one growth and the unit-root functional equation
prove the analytic fields. This removes the admissibility premise when specializing Lemma 2.5. -/
theorem ofDirichletCharacter_isAdmissible {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) : (ofDirichletCharacter χ).IsAdmissible := by
  refine
    ⟨Nat.zero_lt_one, Nat.pos_of_ne_zero (NeZero.ne q), ?_, ?_, ?_, fun s hs ↦
      ofDirichletCharacter_convergence χ hs, fun s hs ↦ dirichlet_completed_gamma_product χ hs,
      ofDirichletCharacter_differentiable χ hne, ofDirichletCharacter_hasOrderAtMostOne χ hq hp hne,
      χ.rootNumber, ofDirichletCharacter_rootNumber_norm χ hp hne,
      ofDirichletCharacter_functionalEquation χ hp⟩
  · change χ ((1 : ℕ) : ZMod q) = 1
    rw [Nat.cast_one, map_one]
  · intro j
    change 0 ≤ (if χ (-1) = 1 then 0 else (1 : ℂ)).re
    split_ifs
    · exact le_refl 0
    · exact zero_le_one
  · intro p _ j
    exact χ.norm_le_one p

end PseudoPrime.LLS.Extensions.GeneralLFunction
