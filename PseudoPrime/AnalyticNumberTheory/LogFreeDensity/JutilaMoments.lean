/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FixedLevelHybrid
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.JutilaDetector
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.GrahamSieveWeights
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.MeasureTheory.Integral.Prod
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.MobiusDetection
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.LargeSieve
import PseudoPrime.AnalyticNumberTheory.DirichletL.Growth
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.VerticalGrowth
import PseudoPrime.AnalyticNumberTheory.Rectangles.NonnegativeStripLimits
public import PseudoPrime.AnalyticNumberTheory.Rectangles.LocalResidueAssembly
import PseudoPrime.Analysis.GammaVerticalNumericalBounds
import PseudoPrime.Analysis.GammaNegativeInversion
import PseudoPrime.Analysis.MidpointQuadrature

/-! # Separated-height moments for the finite Jutila detector -/

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- Weight a coefficient at the real part of a Dirichlet polynomial. The exponential uses the
real logarithm of its positive integer index. -/
@[expose]
public noncomputable def realWeightedCoeff (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  (Real.exp (-σ * Real.log n) : ℂ) * a n

/-- Multiply a coefficient by the logarithmic derivative of its weight in the real direction. -/
@[expose]
public noncomputable def realSlopeCoeff (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  -(Real.log n : ℂ) * a n

/-- Differentiate a single real-direction exponential after embedding it in the complex plane. -/
private theorem hasDerivAt_realWeight (n : ℕ) (σ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Real.exp (-u * Real.log n) : ℂ))
      ((Real.exp (-σ * Real.log n) : ℂ) * -(Real.log n : ℂ)) σ := by
  have h : HasDerivAt (fun u : ℝ ↦ -((u : ℂ) * (Real.log n : ℂ))) (-(Real.log n : ℂ)) σ := by
    change HasDerivAt (-(fun u : ℝ ↦ (u : ℂ) * (Real.log n : ℂ))) _ σ
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (σ : ℂ)).comp_ofReal).mul_const (Real.log n : ℂ)).neg
  simpa only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul] using h.cexp

/-- Differentiation in the real direction replaces the polynomial's coefficients by its slopes. -/
private theorem hasDerivAt_realWeightedPoly (S : Finset ℕ) (a : ℕ → ℂ) (t σ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ hybridDirichletPoly S (realWeightedCoeff a u) t)
      (hybridDirichletPoly S (realWeightedCoeff (realSlopeCoeff a) σ) t) σ := by
  unfold hybridDirichletPoly
  apply HasDerivAt.fun_sum
  intro n _
  have hd :=
    (((hasDerivAt_realWeight n σ).mul_const (a n)).mul_const
      (Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)))
  simpa only [realWeightedCoeff, realSlopeCoeff, mul_assoc] using hd

/-- For positive indices, increasing the real part cannot increase the weighted coefficient norm. -/
private theorem realWeightedCoeff_norm_antitone {a : ℕ → ℂ} {σ τ : ℝ} (hστ : σ ≤ τ) {n : ℕ}
    (hn : 1 ≤ n) : ‖realWeightedCoeff a τ n‖ ≤ ‖realWeightedCoeff a σ n‖ := by
  have hl : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  simp only [realWeightedCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hστ) hl)) (norm_nonneg _)

/-- Bound the squared value inside an interval using its value at the left endpoint and the
integrated squared norm of its derivative. -/
private theorem norm_sq_le_initial_add_energy {f g : ℝ → ℂ} {α β γ : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (hg : Continuous g) (hd : ∀ x ∈ Set.Icc α β, HasDerivAt f (g x) x) :
    ‖f β‖ ^ 2 ≤ 2 * ‖f α‖ ^ 2 + 2 * (γ - α) * (∫ u in α..γ, ‖g u‖ ^ 2) := by
  have h := Analysis.derivative_difference_sq_le_interval_energy hαβ hβγ hg hd
  have henergy : 0 ≤ ∫ u in α..γ, ‖g u‖ ^ 2 :=
    intervalIntegral.integral_nonneg (hαβ.trans hβγ) (fun _ _ ↦ sq_nonneg _)
  have hlen := mul_le_mul_of_nonneg_right (sub_le_sub_right hβγ α) henergy
  have ht := norm_add_le (f α) (f β - f α)
  rw [add_comm, sub_add_cancel] at ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [h, hlen, hsq, sq_nonneg (‖f α‖ - ‖f β - f α‖)]

/-- For natural length and modulus at height at least one, the fixed level
coefficient is nonnegative. Bound its two summands separately for use in box counts. -/
private theorem jutila_level_nonneg (U q : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    0 ≤ 8 * Real.pi * (6 * U + 4 * (2 + (q : ℝ)) * T) := by
  exact
    mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
      (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num only) (add_nonneg zero_le_two (Nat.cast_nonneg _)))
          (zero_le_one.trans hT)))

/-- The fixed-level separated-height sieve extends to real parts varying with each character
and height. Integrate the real-direction derivative energy and bound both coefficient energies
at the left edge of the strip. -/
public theorem fixed_level_variable_re_le {q X : ℕ} [NeZero q] (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 X) {T r α γ : ℝ} (hT : 1 ≤ T) (hr : 0 < r) (hαγ : α ≤ γ)
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + r ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) (β : DirichletCharacter ℂ q → ℝ → ℝ)
    (hβ : ∀ χ, ∀ t ∈ H χ, β χ t ∈ Set.Icc α γ) (a : ℕ → ℂ) :
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let E (v : ℕ → ℂ) :=
      C * (∑ n ∈ S, ‖realWeightedCoeff v α n‖ ^ 2) +
        2 * r ^ 2 * (C * ∑ n ∈ S, ‖-Complex.I * Real.log n * realWeightedCoeff v α n‖ ^ 2)
    r *
        (∑ χ,
          ∑ t ∈ H χ, ‖hybridDirichletPoly S (fun n ↦ realWeightedCoeff a (β χ t) n * χ n) t‖ ^ 2) ≤
      2 * E a + 2 * (γ - α) ^ 2 * E (realSlopeCoeff a) := by
  classical
  intro C E
  let F (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t u : ℝ) :=
    hybridDirichletPoly S (fun n ↦ realWeightedCoeff v u n * χ n) t
  let A (v : ℕ → ℂ) (u : ℝ) := ∑ χ, ∑ t ∈ H χ, ‖F v χ t u‖ ^ 2
  have hd (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t u : ℝ) :
    HasDerivAt (F v χ t) (F (realSlopeCoeff v) χ t u) u := by
    have he (w : ℕ → ℂ) (x : ℝ) :
      F w χ t x = hybridDirichletPoly S (realWeightedCoeff (fun n ↦ w n * χ n) x) t := by
      unfold F hybridDirichletPoly
      apply Finset.sum_congr rfl
      intro n _
      simp only [realWeightedCoeff, mul_assoc]
    have he' : (fun n ↦ realSlopeCoeff v n * χ n) = realSlopeCoeff (fun n ↦ v n * χ n) := by
      funext n
      simp only [realSlopeCoeff, mul_assoc]
    have hfun :
      F v χ t = fun x ↦ hybridDirichletPoly S (realWeightedCoeff (fun n ↦ v n * χ n) x) t :=
      funext (he v)
    rw [hfun, he, he']
    exact hasDerivAt_realWeightedPoly S (fun n ↦ v n * χ n) t u
  have hc (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) : Continuous (F v χ t) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hd v χ t u).continuousAt
  have hAc (v : ℕ → ℂ) : Continuous (A v) :=
    continuous_finsetSum _ fun χ _ ↦ continuous_finsetSum _ fun t _ ↦ (hc v χ t).norm.pow 2
  have hC : 0 ≤ C := by exact jutila_level_nonneg _ _ hT
  have hline (v : ℕ → ℂ) (u : ℝ) (hu : α ≤ u) : r * A v u ≤ E v := by
    have h := fixed_level_separated_le S hS T r hT hr H hH hsep (realWeightedCoeff v u)
    dsimp only at h
    change r * A v u ≤ _ at h
    refine
      h.trans
        (add_le_add (mul_le_mul_of_nonneg_left ?_ hC)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC)
            (mul_nonneg zero_le_two (sq_nonneg _))))
    · exact
        Finset.sum_le_sum fun n hn ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (realWeightedCoeff_norm_antitone hu (Finset.mem_Ioc.mp (hS hn)).1) 2
    · apply Finset.sum_le_sum
      intro n hn
      have hlog : 0 ≤ ‖-Complex.I * (Real.log n : ℂ)‖ := norm_nonneg _
      simpa only [norm_mul] using
        pow_le_pow_left₀ (mul_nonneg hlog (norm_nonneg (realWeightedCoeff v u n)))
          (mul_le_mul_of_nonneg_left
            (realWeightedCoeff_norm_antitone hu (Finset.mem_Ioc.mp (hS hn)).1) hlog)
          2
  let d := realSlopeCoeff a
  have hint : r * (∫ u in α..γ, A d u) ≤ (γ - α) * E d := by
    rw [← intervalIntegral.integral_const_mul]
    have hm :=
      intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hαγ
        ((continuous_const.mul (hAc d)).intervalIntegrable α γ) intervalIntegrable_const
        (fun u hu ↦ hline d u hu.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, Pi.mul_apply] using hm
  have hsum :
    (∑ χ, ∑ t ∈ H χ, ‖F a χ t (β χ t)‖ ^ 2) ≤ 2 * A a α + 2 * (γ - α) * (∫ u in α..γ, A d u) := by
    have hterm (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ H χ) :
      ‖F a χ t (β χ t)‖ ^ 2 ≤ 2 * ‖F a χ t α‖ ^ 2 + 2 * (γ - α) * (∫ u in α..γ, ‖F d χ t u‖ ^ 2) :=
      norm_sq_le_initial_add_energy (hβ χ t ht).1 (hβ χ t ht).2 (hc d χ t) (fun u _ ↦ hd a χ t u)
    have hs :=
      Finset.sum_le_sum (s := Finset.univ) fun χ _ ↦
        (Finset.sum_le_sum (s := H χ) (fun t ht ↦ hterm χ t ht))
    have he : (∫ u in α..γ, A d u) = ∑ χ, ∑ t ∈ H χ, ∫ u in α..γ, ‖F d χ t u‖ ^ 2 := by
      dsimp only [A]
      have hi (χ : DirichletCharacter ℂ q) (t : ℝ) :
        IntervalIntegrable (fun u ↦ ‖F d χ t u‖ ^ 2) MeasureTheory.volume α γ :=
        ((hc d χ t).norm.pow 2).intervalIntegrable α γ
      have hi' (χ : DirichletCharacter ℂ q) :
        IntervalIntegrable (fun u ↦ ∑ t ∈ H χ, ‖F d χ t u‖ ^ 2) MeasureTheory.volume α γ :=
        (continuous_finsetSum (H χ) fun t _ ↦ (hc d χ t).norm.pow 2).intervalIntegrable α γ
      rw [intervalIntegral.integral_finsetSum (fun χ _ ↦ hi' χ)]
      exact Finset.sum_congr rfl fun χ _ ↦ intervalIntegral.integral_finsetSum (fun t _ ↦ hi χ t)
    simpa only [A, he, Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  change r * (∑ χ, ∑ t ∈ H χ, ‖F a χ t (β χ t)‖ ^ 2) ≤ _
  refine (mul_le_mul_of_nonneg_left hsum hr.le).trans ?_
  have ha := mul_le_mul_of_nonneg_left (hline a α le_rfl) (by norm_num only : (0 : ℝ) ≤ 2)
  have hd' :=
    mul_le_mul_of_nonneg_left hint
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hαγ))
  calc
    _ = 2 * (r * A a α) + 2 * (γ - α) * (r * ∫ u in α..γ, A d u) := by ring
    _ ≤ _ :=
      (add_le_add ha hd').trans_eq
        (by
          change _ = 2 * E a + 2 * (γ - α) ^ 2 * E d
          ring)

/-- At a positive index, split the Dirichlet power into its real exponential weight and
its oscillatory height factor. -/
private theorem term_eq_realWeighted {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (s : ℂ)
    {n : ℕ} (hn : 0 < n) :
    LSeries.term (fun n ↦ a n * χ n) s n =
      (realWeightedCoeff a s.re n * χ n) *
        Complex.exp ((-(s.im * Real.log n) : ℝ) * Complex.I) := by
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hn₀, ← Complex.natCast_log]
  have he :
    (Real.log n : ℂ) * -s =
      ((-s.re * Real.log n : ℝ) : ℂ) + ((-(s.im * Real.log n) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, zero_add, add_zero, mul_one] <;>
      ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp]
  unfold realWeightedCoeff
  ring

/-- For separated heights at each character, bound the number of detected zeros by the explicit
fixed-level hybrid coefficient energy and its real-direction derivative energy. -/
private theorem jutila_separated_count_of_mass {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) {A : ℝ} (hA : 0 ≤ A) {α δ T r : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hαγ : α ≤ 1 - δ) (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaBoxCutoffs q R Z A α δ T ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              ∀ (ξ : ℕ → ℚ),
                ξ 1 = 1 →
                  (∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) →
                    (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) ≤ A →
                      let a (n : ℕ) : ℂ :=
                        (jutilaWeightSum S (fun k ↦ (k : ℚ)⁻¹) n : ℂ) *
                          ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
                          (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
                      let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
                      let E (v : ℕ → ℂ) :=
                        C * (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff v α n‖ ^ 2) +
                          2 * r ^ 2 *
                            (C *
                              ∑ n ∈ Finset.Ioc Z U,
                                ‖-Complex.I * Real.log n * realWeightedCoeff v α n‖ ^ 2)
                      ∀ (H : DirichletCharacter ℂ q → Finset ℝ)
                        (β : DirichletCharacter ℂ q → ℝ → ℝ),
                        (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                          (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                          (∀ χ,
                            ∀ t ∈ H χ,
                              χ.IsPrimitive ∧
                                χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                          r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                            2 * E a + 2 * (1 - δ - α) ^ 2 * E (realSlopeCoeff a) := by
  classical
  intro S m
  obtain ⟨Y, U, hcut, hY, hU, hdet⟩ := jutila_box_lower_of_mass hq hR hV hZ hA hα hδ (T := T)
  refine ⟨Y, U, hcut, hY, hU, ?_⟩
  intro ξ hξ hsmall hξA a C E H β hH hsep hz
  have hpos : 0 ≤ m := by
    have hlog : 0 ≤ Real.log ((R + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.le_add_left 1 R))
    dsimp only [m]
    exact
      div_nonneg
        (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (div_nonneg hlog (by norm_num only))))
        (by norm_num only)
  have hβ (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ H χ) : β χ t ∈ Set.Icc α (1 - δ) :=
    (hz χ t ht).2.2.2
  have hs : Finset.Ioc Z U ⊆ Finset.Ioc 0 U := by
    intro n hn
    exact
      Finset.mem_Ioc.mpr
        ⟨(Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2⟩
  refine
    (mul_le_mul_of_nonneg_left ?_ hr.le).trans
      (fixed_level_variable_re_le (X := U) _ hs hT hr hαγ H hH hsep β hβ a)
  apply Finset.sum_le_sum
  intro χ _
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨hp, hne, hzero, hb⟩ := hz χ t ht
  have hh : |t| ≤ T := (le_add_of_nonneg_right hr.le).trans (hH χ t ht)
  have hgap : δ ≤ 1 - β χ t := by linarith only [hb.2]
  have hl := hdet ξ hξ hsmall hξA χ hp hne ⟨β χ t, t⟩ hzero hb.1 hgap hh
  apply pow_le_pow_left₀ hpos
  refine hl.trans_eq (congrArg norm ?_)
  unfold hybridDirichletPoly
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ := (Finset.mem_Ioc.mp (hs hn)).1
  have hcoeff :
    (fun k : ℕ ↦
        χ k * (jutilaWeightSum S (fun j ↦ (j : ℚ)⁻¹) k : ℂ) *
          ((∑ j ∈ k.divisors ∩ Finset.Ioc 0 V, ξ j : ℚ) : ℂ)) =
      fun k ↦
      (jutilaWeightSum S (fun j ↦ (j : ℚ)⁻¹) k : ℂ) *
        ((∑ j ∈ k.divisors ∩ Finset.Ioc 0 V, ξ j : ℚ) : ℂ) *
        χ k := by
    funext k
    ring
  change
    LSeries.term
          (fun k : ℕ ↦
            χ k * (jutilaWeightSum S (fun j ↦ (j : ℚ)⁻¹) k : ℂ) *
              ((∑ j ∈ k.divisors ∩ Finset.Ioc 0 V, ξ j : ℚ) : ℂ))
          (⟨β χ t, t⟩ : ℂ) n *
        _ =
      _
  rw [hcoeff, term_eq_realWeighted _ _ _ hn₀]
  dsimp only [a, realWeightedCoeff]
  ring

/-- Specialize the common cutoffs to a fixed rational cutoff weight. -/
public theorem jutila_box_separated_count {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {α δ T r : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hαγ : α ≤ 1 - δ) (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
            let a (n : ℕ) : ℂ :=
              (jutilaWeightSum S (fun k ↦ (k : ℚ)⁻¹) n : ℂ) *
                ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
                (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
            let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
            let E (v : ℕ → ℂ) :=
              C * (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff v α n‖ ^ 2) +
                2 * r ^ 2 *
                  (C *
                    ∑ n ∈ Finset.Ioc Z U, ‖-Complex.I * Real.log n * realWeightedCoeff v α n‖ ^ 2)
            ∀ (H : DirichletCharacter ℂ q → Finset ℝ) (β : DirichletCharacter ℂ q → ℝ → ℝ),
              (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                (∀ χ,
                  ∀ t ∈ H χ,
                    χ.IsPrimitive ∧
                      χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                  2 * E a + 2 * (1 - δ - α) ^ 2 * E (realSlopeCoeff a) := by
  intro S m
  obtain ⟨Y, U, _, hY, hU, hcount⟩ :=
    jutila_separated_count_of_mass hq hR hV hZ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hα hδ hαγ
      hT hr
  exact ⟨Y, U, hY, hU, hcount ξ hξ hsmall le_rfl⟩

/-- Subtract two prefix correlation estimates to bound the pseudocharacter mean square on an
arbitrary interval. Its diagonal term is proportional to the interval length. -/
public theorem jutila_weight_square_Ioc_le {S : Finset ℕ} (hS : ∀ r ∈ S, Squarefree r) (c : ℕ → ℚ)
    {Z U : ℕ} (hZU : Z ≤ U) :
    ∑ n ∈ Finset.Ioc Z U, (jutilaWeightSum S c n : ℝ) ^ 2 ≤
      ((U : ℝ) - Z) * (∑ r ∈ S, (c r : ℝ) ^ 2 * (r.totient : ℝ)) +
        2 * (∑ r ∈ S, |(c r : ℝ)| * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) ^ 2 := by
  let F (N : ℕ) : ℚ := ∑ n ∈ Finset.Ioc 0 N, (jutilaWeightSum S c n) ^ 2
  let D := ∑ r ∈ S, (c r) ^ 2 * (r.totient : ℚ)
  let P := (∑ r ∈ S, |c r| * ∏ p ∈ r.primeFactors, ((p : ℚ) + 1)) ^ 2
  have hu : F U - (U : ℚ) * D ≤ P := (le_abs_self _).trans (jutila_weight_sum_square hS c U)
  have hz : -(F Z - (Z : ℚ) * D) ≤ P := (neg_le_abs _).trans (jutila_weight_sum_square hS c Z)
  have he : F Z + ∑ n ∈ Finset.Ioc Z U, (jutilaWeightSum S c n) ^ 2 = F U := by
    dsimp only [F]
    exact Finset.sum_Ioc_consecutive (fun n ↦ (jutilaWeightSum S c n) ^ 2) (Nat.zero_le Z) hZU
  have h : (∑ n ∈ Finset.Ioc Z U, (jutilaWeightSum S c n) ^ 2) ≤ ((U : ℚ) - Z) * D + 2 * P := by
    nlinarith only [hu, hz, he]
  have hh :
    ((∑ n ∈ Finset.Ioc Z U, (jutilaWeightSum S c n) ^ 2 : ℚ) : ℝ) ≤
      ((((U : ℚ) - Z) * D + 2 * P : ℚ) : ℝ) :=
    Rat.cast_le.mpr h
  simpa only [D, P, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_add, Rat.cast_abs, Rat.cast_prod, Rat.cast_one, Rat.cast_ofNat] using hh

/-- Bound the smoothed coefficient energy by the interval pseudocharacter mean square.
The exponential and the real-part weight are both largest at the first index. -/
public theorem jutila_weighted_energy_le {S : Finset ℕ} (hS : ∀ r ∈ S, Squarefree r) (c : ℕ → ℚ)
    (V : ℕ) (ξ : ℕ → ℚ) {Z U : ℕ} (hZU : Z ≤ U) {α Y : ℝ} (hα : 0 ≤ α) (hY : 0 < Y) :
    let A := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
    let a (n : ℕ) : ℂ :=
      (jutilaWeightSum S c n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
        (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    let P := (∑ r ∈ S, |(c r : ℝ)| * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) ^ 2
    let D := ∑ r ∈ S, (c r : ℝ) ^ 2 * (r.totient : ℝ)
    (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤
      ((Z + 1 : ℕ) : ℝ) ^ (-2 * α) * Real.exp (-2 * (((Z + 1 : ℕ) : ℝ) / Y)) * A ^ 2 *
        (((U : ℝ) - Z) * D + 2 * P) := by
  intro A a P D
  let z : ℝ := (Z + 1 : ℕ)
  let C := z ^ (-2 * α) * Real.exp (-2 * (z / Y)) * A ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz : 0 < z := Nat.cast_pos.mpr (Nat.succ_pos Z)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.exp_pos _).le) (sq_nonneg _)
  calc
    _ ≤ ∑ n ∈ Finset.Ioc Z U, C * (jutilaWeightSum S c n : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hnz : z ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1
      have hn₀ := hz.trans_le hnz
      have hdec : (n : ℝ) ^ (-α) ≤ z ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hz hnz (neg_nonpos.mpr hα)
      have hexp : Real.exp (-((n : ℝ) / Y)) ≤ Real.exp (-(z / Y)) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hnz hY.le))
      have hsum : ‖((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)‖ ≤ A := by
        rw [Rat.cast_sum]
        refine (norm_sum_le _ _).trans ?_
        simp only [Complex.norm_ratCast]
        exact
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ ↦ abs_nonneg _)
      have hn₁ : 1 ≤ n :=
        Nat.one_le_iff_ne_zero.mpr
          (Nat.ne_of_gt ((Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1))
      have hw :
        ‖realWeightedCoeff a α n‖ ≤
          z ^ (-α) * (|(jutilaWeightSum S c n : ℝ)| * A * Real.exp (-(z / Y))) := by
        simp only [realWeightedCoeff, a, norm_mul, Complex.norm_real, Complex.norm_ratCast,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), max_eq_right hn₁]
        rw [mul_comm (-α), ← Real.rpow_def_of_pos hn₀]
        exact
          mul_le_mul hdec
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (by simpa only [Complex.norm_ratCast] using hsum)
                (abs_nonneg _))
              hexp (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) hA))
            (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le)
            (Real.rpow_nonneg hz.le _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans_eq ?_
      dsimp only [C]
      have hz2 : (z ^ (-α)) ^ (2 : ℕ) = z ^ (-2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le, Nat.cast_ofNat]
        congr 1
        ring
      rw [mul_pow, mul_pow, mul_pow, sq_abs, ← Real.exp_natCast_mul, hz2, Nat.cast_ofNat]
      rw [show 2 * -(z / Y) = -2 * (z / Y) by ring]
      ring
    _ = C * ∑ n ∈ Finset.Ioc Z U, (jutilaWeightSum S c n : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (jutila_weight_square_Ioc_le hS c hZU) hC

/-- Height and real derivatives cost at most the square of the logarithm of the upper cutoff
in the coefficient energy. -/
private theorem jutila_log_energy_le {Z U : ℕ} {α : ℝ} (a : ℕ → ℂ) :
    let S := Finset.Ioc Z U
    let E := ∑ n ∈ S, ‖realWeightedCoeff a α n‖ ^ 2
    (∑ n ∈ S, ‖-Complex.I * Real.log n * realWeightedCoeff a α n‖ ^ 2) ≤ (Real.log U) ^ 2 * E ∧
      (∑ n ∈ S, ‖realWeightedCoeff (realSlopeCoeff a) α n‖ ^ 2) ≤ (Real.log U) ^ 2 * E := by
  intro S E
  have hlog (n : ℕ) (hn : n ∈ S) : (Real.log n) ^ 2 ≤ (Real.log U) ^ 2 := by
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1)
    have hn₁ : 1 ≤ (n : ℝ) :=
      Nat.one_le_cast.mpr ((Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1)
    exact
      pow_le_pow_left₀ (Real.log_nonneg hn₁)
        (Real.log_le_log hn₀ (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2)) 2
  have hbase (n : ℕ) (hn : n ∈ S) :
    |Real.log n| ^ 2 * ‖realWeightedCoeff a α n‖ ^ 2 ≤
      (Real.log U) ^ 2 * ‖realWeightedCoeff a α n‖ ^ 2 := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (hlog n hn) (sq_nonneg _)
  constructor <;> rw [show E = ∑ n ∈ S, ‖realWeightedCoeff a α n‖ ^ 2 from rfl, Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro n hn
    simpa only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
      mul_pow] using hbase n hn
  · apply Finset.sum_le_sum
    intro n hn
    have he :
      realWeightedCoeff (realSlopeCoeff a) α n = -(Real.log n : ℂ) * realWeightedCoeff a α n := by
      unfold realWeightedCoeff realSlopeCoeff
      ring
    rw [he]
    simpa only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow] using hbase n hn

/-- The logarithmic loss in the sieve is at least zero for every radius and log value,
since its correction is a product of squares. -/
private theorem jutila_log_loss_nonneg (r x : ℝ) : 0 ≤ 1 + 2 * r ^ 2 * x ^ 2 := by
  exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))

/-- A nonnegative level coefficient remains nonnegative after both logarithmic losses
in the box estimate. The second loss adds a product of squares to one. -/
private theorem jutila_box_factor_nonneg {C : ℝ} (hC : 0 ≤ C) (r x y : ℝ) :
    0 ≤ 2 * C * (1 + 2 * r ^ 2 * x ^ 2) * (1 + y ^ 2 * x ^ 2) := by
  exact
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) (jutila_log_loss_nonneg _ _))
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Reduce the two derivative energies in the separated-height sieve to a single coefficient
energy. The losses are explicit in the upper cutoff and the width in the real direction. -/
private theorem jutila_sieve_energy_le {Z U : ℕ} {α γ r C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℂ) :
    let S := Finset.Ioc Z U
    let E (v : ℕ → ℂ) :=
      C * (∑ n ∈ S, ‖realWeightedCoeff v α n‖ ^ 2) +
        2 * r ^ 2 * (C * ∑ n ∈ S, ‖-Complex.I * Real.log n * realWeightedCoeff v α n‖ ^ 2)
    2 * E a + 2 * (γ - α) ^ 2 * E (realSlopeCoeff a) ≤
      2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) * (1 + (γ - α) ^ 2 * (Real.log U) ^ 2) *
        (∑ n ∈ S, ‖realWeightedCoeff a α n‖ ^ 2) := by
  intro S E
  let F := C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2)
  let D (v : ℕ → ℂ) := ∑ n ∈ S, ‖realWeightedCoeff v α n‖ ^ 2
  have hF : 0 ≤ F := mul_nonneg hC (jutila_log_loss_nonneg _ _)
  have hE (v : ℕ → ℂ) : E v ≤ F * D v := by
    have hd := (jutila_log_energy_le (Z := Z) (U := U) (α := α) v).1
    refine
      (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC)
              (mul_nonneg zero_le_two (sq_nonneg _)))).trans_eq
        ?_
    dsimp only [F, D]
    ring
  have hD := (jutila_log_energy_le (Z := Z) (U := U) (α := α) a).2
  refine
    (add_le_add (mul_le_mul_of_nonneg_left (hE a) (by norm_num only))
          (mul_le_mul_of_nonneg_left ((hE _).trans (mul_le_mul_of_nonneg_left hD hF))
            (mul_nonneg zero_le_two (sq_nonneg _)))).trans_eq
      ?_
  dsimp only [F, D]
  ring

/-- Bound the separated-zero count using the diagonal and remainder of the interval
pseudocharacter correlation, together with the smoothed coefficient and derivative losses. -/
public theorem jutila_box_count_le_corr {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {α δ T r : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hαγ : α ≤ 1 - δ) (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
            let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
            let A := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
            let D := ∑ k ∈ S, ((k : ℝ)⁻¹) ^ 2 * (k.totient : ℝ)
            let P := (∑ k ∈ S, |(k : ℝ)⁻¹| * ∏ p ∈ k.primeFactors, ((p : ℝ) + 1)) ^ 2
            let W :=
              ((Z + 1 : ℕ) : ℝ) ^ (-2 * α) * Real.exp (-2 * (((Z + 1 : ℕ) : ℝ) / Y)) * A ^ 2 *
                (((U : ℝ) - Z) * D + 2 * P)
            ∀ (H : DirichletCharacter ℂ q → Finset ℝ) (β : DirichletCharacter ℂ q → ℝ → ℝ),
              (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                (∀ χ,
                  ∀ t ∈ H χ,
                    χ.IsPrimitive ∧
                      χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                  2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) *
                    (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
                    W := by
  intro S m
  obtain ⟨Y, U, hY, hU, hcount⟩ :=
    jutila_box_separated_count hq hR hV hZ ξ hξ hsmall hα hδ hαγ hT hr
  refine ⟨Y, U, hY, hU, ?_⟩
  intro C A D P W H β hH hsep hz
  let a (n : ℕ) : ℂ :=
    (jutilaWeightSum S (fun k ↦ (k : ℚ)⁻¹) n : ℂ) *
      ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
      (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
  have hC : 0 ≤ C := by exact jutila_level_nonneg _ _ hT
  have hS (k : ℕ) (hk : k ∈ S) : Squarefree k := (Finset.mem_filter.mp hk).2.2.1
  have hW : (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤ W := by
    simpa only [a, W, A, D, P, Rat.cast_inv, Rat.cast_natCast] using
      jutila_weighted_energy_le hS (fun k ↦ (k : ℚ)⁻¹) V ξ hU hα.le (zero_lt_one.trans_le hY)
  have he := jutila_sieve_energy_le (Z := Z) (U := U) (α := α) (γ := 1 - δ) (r := r) hC a
  dsimp only at hcount he
  refine ((hcount H β hH hsep hz).trans he).trans ?_
  exact mul_le_mul_of_nonneg_left hW (jutila_box_factor_nonneg hC _ _ _)

/-- Square a finite sum of divisor indicators and count multiples of the pairwise least common
multiple. Subtract prefix counts to handle an arbitrary interval of positive integers. -/
private theorem divisor_indexed_square_Ioc {ι : Type*} (I : Finset ι) (d : ι → ℕ) (a : ι → ℚ)
    {Z U : ℕ} (hZU : Z ≤ U) :
    (∑ n ∈ Finset.Ioc Z U, (∑ i ∈ I, if d i ∣ n then a i else 0) ^ 2) =
      ∑ i ∈ I,
        ∑ j ∈ I,
          a i * a j *
            (((U / Nat.lcm (d i) (d j) : ℕ) : ℚ) - ((Z / Nat.lcm (d i) (d j) : ℕ) : ℚ)) := by
  have hp (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (∑ i ∈ I, if d i ∣ n then a i else 0) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, a i * a j * ((N / Nat.lcm (d i) (d j) : ℕ) : ℚ) := by
    rw [show
        (∑ n ∈ Finset.Ioc 0 N, (∑ i ∈ I, if d i ∣ n then a i else 0) ^ 2) =
          ∑ n ∈ Finset.Ioc 0 N, ∑ i ∈ I, ∑ j ∈ I, if Nat.lcm (d i) (d j) ∣ n then a i * a j else 0
        by
        apply Finset.sum_congr rfl
        intro n _
        rw [pow_two, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hi : d i ∣ n <;> by_cases hj : d j ∣ n <;>
          simp only [Nat.lcm_dvd_iff, hi, hj, and_self, false_and, and_false, ite_true, ite_false,
            zero_mul, mul_zero]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
      mul_comm]
  have he :=
    Finset.sum_Ioc_consecutive (fun n ↦ (∑ i ∈ I, if d i ∣ n then a i else 0) ^ 2) (Nat.zero_le Z)
      hZU
  rw [← eq_sub_iff_add_eq'] at he
  rw [he, hp, hp, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_sub]

/-- Expand the pseudocharacter combination and the divisor coefficients as a single sum of
indicators. Each combined indicator is indexed by a least common multiple. -/
private theorem joint_coeff_expand (S D : Finset ℕ) (c ξ : ℕ → ℚ) {n : ℕ} (hn : n ≠ 0) :
    jutilaWeightSum S c n * (∑ d ∈ D.filter (fun d ↦ d ∣ n), ξ d) =
      ∑ i ∈ (S.sigma (fun r ↦ r.primeFactors.powerset)).product D,
        if Nat.lcm (∏ p ∈ i.1.2, p) i.2 ∣ n then c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
        else 0 := by
  have hw (r : ℕ) :
    jutilaWeight r n =
      ∑ W ∈ r.primeFactors.powerset, if (∏ p ∈ W, p) ∣ n then jutilaCorrCoeff r 1 W else 0 := by
    simpa only [jutilaWeight_one, mul_one, Nat.primeFactors_one, Finset.union_empty] using
      jutila_correlation_expand r 1 hn
  rw [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_sigma, jutilaWeightSum_eq_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [hw, Finset.mul_sum (s := r.primeFactors.powerset), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro W _
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hW : (∏ p ∈ W, p) ∣ n <;> by_cases hk : k ∣ n <;>
    simp only [Nat.lcm_dvd_iff, hW, hk, and_self, false_and, and_false, ite_true, ite_false,
      zero_mul, mul_zero]

/-- Compute the joint mean square of the pseudocharacter and divisor coefficients exactly.
Counting multiples in the requested interval retains cancellation in the coefficients. -/
public theorem jutila_joint_square_eq (S : Finset ℕ) (c : ℕ → ℚ) (V : ℕ) (ξ : ℕ → ℚ) {Z U : ℕ}
    (hZU : Z ≤ U) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let d (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
    (∑ n ∈ Finset.Ioc Z U, (jutilaWeightSum S c n * (∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k)) ^ 2) =
      ∑ i ∈ I,
        ∑ j ∈ I,
          b i * b j *
            (((U / Nat.lcm (d i) (d j) : ℕ) : ℚ) - ((Z / Nat.lcm (d i) (d j) : ℕ) : ℚ)) := by
  intro I d b
  rw [← divisor_indexed_square_Ioc I d b hZU]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : n ≠ 0 := ((Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1).ne'
  have he : n.divisors ∩ Finset.Ioc 0 V = (Finset.Ioc 0 V).filter (fun k ↦ k ∣ n) := by
    ext k
    rw [Finset.mem_inter, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, hn₀⟩, h.1⟩⟩
  rw [he, joint_coeff_expand S (Finset.Ioc 0 V) c ξ hn₀]

/-- Replacing the interval count of multiples by length divided by the modulus costs at most one.
The error is the difference of the two normalized remainders. -/
private theorem interval_multiple_error (Z U d : ℕ) (hd : 0 < d) :
    |((U / d : ℕ) : ℚ) - ((Z / d : ℕ) : ℚ) - ((U : ℚ) - Z) / d| ≤ 1 := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hm (N : ℕ) : ((N / d : ℕ) : ℚ) * d + (N % d : ℕ) = N := by
    exact_mod_cast (by rw [Nat.mul_comm (N / d), Nat.div_add_mod] : N / d * d + N % d = N)
  have he :
    ((U / d : ℕ) : ℚ) - ((Z / d : ℕ) : ℚ) - ((U : ℚ) - Z) / d =
      (((Z % d : ℕ) : ℚ) - (U % d : ℕ)) / d := by
    apply mul_right_cancel₀ hd'.ne'
    rw [sub_mul, div_mul_cancel₀ _ hd'.ne', div_mul_cancel₀ _ hd'.ne', sub_mul]
    linarith only [hm U, hm Z]
  rw [he, abs_div, abs_of_pos hd', div_le_one hd', abs_le]
  exact
    ⟨by
      linarith only [Nat.cast_nonneg (α := ℚ) (Z % d),
        show ((U % d : ℕ) : ℚ) < d from Nat.cast_lt.mpr (Nat.mod_lt U hd)],
      by
      linarith only [Nat.cast_nonneg (α := ℚ) (U % d),
        show ((Z % d : ℕ) : ℚ) < d from Nat.cast_lt.mpr (Nat.mod_lt Z hd)]⟩

/-- Separate the length term of the joint mean square from the error due to integer parts.
The error is at most the squared absolute mass of the combined coefficients. -/
public theorem jutila_joint_square_error (S : Finset ℕ) (c : ℕ → ℚ) (V : ℕ) (ξ : ℕ → ℚ) {Z U : ℕ}
    (hZU : Z ≤ U) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let d (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
    |(∑ n ∈ Finset.Ioc Z U,
            (jutilaWeightSum S c n * (∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k)) ^ 2) -
          ((U : ℚ) - Z) * ∑ i ∈ I, ∑ j ∈ I, b i * b j / Nat.lcm (d i) (d j)| ≤
      (∑ i ∈ I, |b i|) ^ 2 := by
  intro I d b
  have he := jutila_joint_square_eq S c V ξ hZU
  change
    _ =
      ∑ i ∈ I,
        ∑ j ∈ I,
          b i * b j *
            (((U / Nat.lcm (d i) (d j) : ℕ) : ℚ) - ((Z / Nat.lcm (d i) (d j) : ℕ) : ℚ)) at he
  rw [he, Finset.mul_sum, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hd (i : (Σ _ : ℕ, Finset ℕ) × ℕ) (hi : i ∈ I) : 0 < d i := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
    have hsub := Finset.mem_powerset.mp (Finset.mem_sigma.mp hi₁).2
    exact
      Nat.lcm_pos (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hsub hp)).pos)
        (Finset.mem_Ioc.mp hi₂).1
  let k := Nat.lcm (d i) (d j)
  have hk := Nat.lcm_pos (hd i hi) (hd j hj)
  change |b i * b j * (((U / k : ℕ) : ℚ) - ((Z / k : ℕ) : ℚ)) - ((U : ℚ) - Z) * (b i * b j / k)| ≤ _
  have hr :
    b i * b j * (((U / k : ℕ) : ℚ) - ((Z / k : ℕ) : ℚ)) - ((U : ℚ) - Z) * (b i * b j / k) =
      (b i * b j) * (((U / k : ℕ) : ℚ) - ((Z / k : ℕ) : ℚ) - ((U : ℚ) - Z) / k) := by
    ring
  rw [hr, abs_mul, abs_mul]
  exact
    mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (interval_multiple_error Z U k hk)

/-- For nonnegative real part and positive smoothing scale, pull out the largest smoothing
and real-part weights on the interval to bound the squared coefficient energy. -/
private theorem smooth_energy_le {Z U : ℕ} (u : ℕ → ℂ) {α Y : ℝ} (hα : 0 ≤ α) (hY : 0 < Y) :
    let a (n : ℕ) := u n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤
      (((Z + 1 : ℕ) : ℝ) ^ (-2 * α) * Real.exp (-2 * (((Z + 1 : ℕ) : ℝ) / Y))) *
        ∑ n ∈ Finset.Ioc Z U, ‖u n‖ ^ 2 := by
  intro a
  let z : ℝ := (Z + 1 : ℕ)
  have hz : 0 < z := Nat.cast_pos.mpr (Nat.succ_pos Z)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnz : z ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1
  have hn₀ := hz.trans_le hnz
  have hn₁ : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le Z)).trans (Finset.mem_Ioc.mp hn).1
  have hpow : (n : ℝ) ^ (-α) ≤ z ^ (-α) := Real.rpow_le_rpow_of_nonpos hz hnz (neg_nonpos.mpr hα)
  have hexp : Real.exp (-((n : ℝ) / Y)) ≤ Real.exp (-(z / Y)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hnz hY.le))
  have hw : ‖realWeightedCoeff a α n‖ ≤ z ^ (-α) * (‖u n‖ * Real.exp (-(z / Y))) := by
    simp only [realWeightedCoeff, a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), max_eq_right hn₁]
    rw [mul_comm (-α), ← Real.rpow_def_of_pos hn₀]
    exact
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Real.rpow_nonneg hz.le _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans_eq ?_
  have hz2 : (z ^ (-α)) ^ (2 : ℕ) = z ^ (-2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le, Nat.cast_ofNat]
    congr 1
    ring
  rw [mul_pow, mul_pow, hz2, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  change _ = z ^ (-2 * α) * Real.exp (-2 * (z / Y)) * _
  rw [show 2 * -(z / Y) = -2 * (z / Y) by ring]
  ring

/-- The smoothed square weight is nonnegative at every natural index.
Use the cast bound for the real power and the positive exponential in energy sums. -/
private theorem jutila_smooth_sq_nonneg (α Y : ℝ) (n : ℕ) :
    0 ≤ (n : ℝ) ^ (-2 * α) * Real.exp (-2 * ((n : ℝ) / Y)) := by
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le

/-- Use the joint pseudocharacter and divisor coefficient mean to bound the smoothed detector
energy, with the absolute-mass error for the interval count. -/
public theorem jutila_joint_energy_le (S : Finset ℕ) (c : ℕ → ℚ) (V : ℕ) (ξ : ℕ → ℚ) {Z U : ℕ}
    (hZU : Z ≤ U) {α Y : ℝ} (hα : 0 ≤ α) (hY : 0 < Y) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let d (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
    let a (n : ℕ) : ℂ :=
      (jutilaWeightSum S c n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
        (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤
      (((Z + 1 : ℕ) : ℝ) ^ (-2 * α) * Real.exp (-2 * (((Z + 1 : ℕ) : ℝ) / Y))) *
        ((((U : ℚ) - Z) * (∑ i ∈ I, ∑ j ∈ I, b i * b j / Nat.lcm (d i) (d j)) +
              (∑ i ∈ I, |b i|) ^ 2 :
            ℚ) :
          ℝ) := by
  intro I d b a
  let u (n : ℕ) : ℚ := jutilaWeightSum S c n * ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k
  have h := smooth_energy_le (Z := Z) (U := U) (fun n ↦ (u n : ℂ)) hα hY
  dsimp only [u] at h
  simp only [Rat.cast_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (jutila_smooth_sq_nonneg α Y (Z + 1)))
  have he := jutila_joint_square_error S c V ξ hZU
  have hb := sub_le_iff_le_add.mp ((le_abs_self _).trans he)
  rw [add_comm] at hb
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  simp only [← Rat.cast_mul]
  change (∑ n ∈ Finset.Ioc Z U, ‖(u n : ℂ)‖ ^ 2) ≤ _
  simpa only [u, Complex.norm_ratCast, sq_abs, Rat.cast_sum, Rat.cast_pow] using hb'

/-- Bound the separated-zero count by the joint least-common-multiple mean of the detector
coefficients. This keeps the divisor coefficients inside the arithmetic quadratic form. -/
public theorem jutila_box_count_le_joint {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {α δ T r : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hαγ : α ≤ 1 - δ) (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
            let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
            let c (k : ℕ) : ℚ := (k : ℚ)⁻¹
            let I := (S.sigma (fun k ↦ k.primeFactors.powerset)).product (Finset.Ioc 0 V)
            let d (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
            let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
            let W :=
              ((Z + 1 : ℕ) : ℝ) ^ (-2 * α) * Real.exp (-2 * (((Z + 1 : ℕ) : ℝ) / Y)) *
                ((((U : ℚ) - Z) * (∑ i ∈ I, ∑ j ∈ I, b i * b j / Nat.lcm (d i) (d j)) +
                      (∑ i ∈ I, |b i|) ^ 2 :
                    ℚ) :
                  ℝ)
            ∀ (H : DirichletCharacter ℂ q → Finset ℝ) (β : DirichletCharacter ℂ q → ℝ → ℝ),
              (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                (∀ χ,
                  ∀ t ∈ H χ,
                    χ.IsPrimitive ∧
                      χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                  2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) *
                    (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
                    W := by
  intro S m
  obtain ⟨Y, U, hY, hU, hcount⟩ :=
    jutila_box_separated_count hq hR hV hZ ξ hξ hsmall hα hδ hαγ hT hr
  refine ⟨Y, U, hY, hU, ?_⟩
  intro C c I d b W H β hH hsep hz
  let a (n : ℕ) : ℂ :=
    (jutilaWeightSum S c n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
      (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
  have hC : 0 ≤ C := by exact jutila_level_nonneg _ _ hT
  have hW : (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤ W :=
    jutila_joint_energy_le S c V ξ hU hα.le (zero_lt_one.trans_le hY)
  have he := jutila_sieve_energy_le (Z := Z) (U := U) (α := α) (γ := 1 - δ) (r := r) hC a
  dsimp only at hcount he
  refine ((hcount H β hH hsep hz).trans he).trans ?_
  exact mul_le_mul_of_nonneg_left hW (jutila_box_factor_nonneg hC _ _ _)

/-- Group a weighted finite sum by the common value of its divisor index. -/
private theorem sum_fibers_mul {ι : Type*} {K : Type*} [CommSemiring K] (I : Finset ι)
    (D : Finset ℕ) (d : ι → ℕ) (b : ι → K) (hd : ∀ i ∈ I, d i ∈ D) (f : ℕ → K) :
    (∑ i ∈ I, b i * f (d i)) = ∑ k ∈ D, (∑ i ∈ I with d i = k, b i) * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to hd (fun i ↦ b i * f (d i))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- Grouping a signed coefficient sequence can only decrease its absolute mass. -/
private theorem grouped_abs_mass_le {ι : Type*} (I : Finset ι) (D : Finset ℕ) (d : ι → ℕ)
    (b : ι → ℝ) (hd : ∀ i ∈ I, d i ∈ D) :
    (∑ k ∈ D, |∑ i ∈ I with d i = k, b i|) ≤ ∑ i ∈ I, |b i| := by
  calc
    _ ≤ ∑ k ∈ D, ∑ i ∈ I with d i = k, |b i| :=
      Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise_of_maps_to hd (fun i ↦ |b i|)

/-- Group both arguments of a finite kernel by divisor, summing the coefficients in each fiber. -/
private theorem indexed_quadratic_eq {ι : Type*} {K : Type*} [CommSemiring K] (I : Finset ι)
    (D : Finset ℕ) (d : ι → ℕ) (b : ι → K) (hd : ∀ i ∈ I, d i ∈ D) (F : ℕ → ℕ → K) :
    let B (v : ℕ) := ∑ i ∈ I with d i = v, b i
    (∑ i ∈ I, ∑ j ∈ I, b i * b j * F (d i) (d j)) = ∑ v ∈ D, ∑ w ∈ D, B v * B w * F v w := by
  intro B
  calc
    _ = ∑ i ∈ I, b i * (∑ j ∈ I, b j * F (d i) (d j)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i ∈ I, b i * (∑ w ∈ D, B w * F (d i) w) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_fibers_mul I D d b hd]
    _ = ∑ v ∈ D, B v * (∑ w ∈ D, B w * F v w) :=
      sum_fibers_mul I D d b hd (fun v ↦ ∑ w ∈ D, B w * F v w)
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

/-- After grouping equal divisor indices, the interval rounding error costs
the squared absolute mass of the grouped coefficients. -/
private theorem grouped_square_error {ι : Type*} (I : Finset ι) (M : ℕ) (d : ι → ℕ) (b : ι → ℚ)
    (hd : ∀ i ∈ I, d i ∈ Finset.Icc 1 M) {Z U : ℕ} (hZU : Z ≤ U) :
    let D := Finset.Icc 1 M
    let B (v : ℕ) := ∑ i ∈ I with d i = v, b i
    |(∑ n ∈ Finset.Ioc Z U, (∑ i ∈ I, if d i ∣ n then b i else 0) ^ 2) -
          ((U : ℚ) - Z) * ∑ i ∈ I, ∑ j ∈ I, b i * b j / Nat.lcm (d i) (d j)| ≤
      (∑ v ∈ D, |B v|) ^ 2 := by
  intro D B
  rw [divisor_indexed_square_Ioc I d b hZU]
  let F (v w : ℕ) : ℚ := ((U / Nat.lcm v w : ℕ) : ℚ) - ((Z / Nat.lcm v w : ℕ) : ℚ)
  have hF := indexed_quadratic_eq I D d b hd F
  have hL := indexed_quadratic_eq I D d b hd (fun v w ↦ (Nat.lcm v w : ℚ)⁻¹)
  dsimp only [F] at hF
  simp only [← div_eq_mul_inv] at hL
  rw [hF, hL, Finset.mul_sum, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw ↦ ?_)
  let k := Nat.lcm v w
  have hk : 0 < k := Nat.lcm_pos (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hw).1
  change |B v * B w * (((U / k : ℕ) : ℚ) - ((Z / k : ℕ) : ℚ)) - ((U : ℚ) - Z) * (B v * B w / k)| ≤ _
  have he :
    B v * B w * (((U / k : ℕ) : ℚ) - ((Z / k : ℕ) : ℚ)) - ((U : ℚ) - Z) * (B v * B w / k) =
      (B v * B w) * (((U / k : ℕ) : ℚ) - ((Z / k : ℕ) : ℚ) - ((U : ℚ) - Z) / k) := by
    ring
  rw [he, abs_mul, abs_mul]
  exact
    mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (interval_multiple_error Z U k hk)

/-- The indexed reciprocal-lcm quadratic form is a totient-weighted sum of squares. First group
coefficients with the same divisor, then apply the divisor-indexed identity. -/
public theorem indexed_lcm_eq_totient {ι : Type*} (I : Finset ι) (M : ℕ) (d : ι → ℕ) (b : ι → ℝ)
    (hd : ∀ i ∈ I, d i ∈ Finset.Icc 1 M) :
    (∑ i ∈ I, ∑ j ∈ I, b i * b j / (Nat.lcm (d i) (d j) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 M, (k.totient : ℝ) * (∑ i ∈ I with k ∣ d i, b i / d i) ^ 2 := by
  let D := Finset.Icc 1 M
  let B (k : ℕ) := ∑ i ∈ I with d i = k, b i
  have hidx := indexed_quadratic_eq I D d b hd (fun v w ↦ (Nat.lcm v w : ℝ)⁻¹)
  simp only [← div_eq_mul_inv] at hidx
  rw [hidx, Arithmetic.lcm_quadratic_eq_totient]
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  let J := I.filter (fun i ↦ k ∣ d i)
  have hJ (i : ι) (hi : i ∈ J) : d i ∈ D.filter (fun v ↦ k ∣ v) :=
    Finset.mem_filter.mpr ⟨hd i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hJ (fun i ↦ b i / d i)]
  apply Finset.sum_congr rfl
  intro v hv
  have he : J.filter (fun i ↦ d i = v) = I.filter (fun i ↦ d i = v) := by
    ext i
    simp only [J, Finset.mem_filter]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · exact fun h ↦ ⟨⟨h.1, h.2.symm ▸ (Finset.mem_filter.mp hv).2⟩, h.2⟩
  rw [he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- A prime absent from both the cutoff divisor and the totient index contributes zero.
Pair the subsets of the remaining primes with those obtained by adjoining that prime. -/
private theorem jutila_subset_sum_eq_zero {p k d : ℕ} {P : Finset ℕ} (hp : p.Prime) (hpP : p ∉ P)
    (hpd : p.Coprime d) (hpk : p.Coprime k) (hP : ∀ l ∈ P, p.Coprime l) :
    (∑ A ∈ (insert p P).powerset,
        if k ∣ Nat.lcm (∏ l ∈ A, l) d then (∏ l ∈ A, -(l : ℝ)) / (Nat.lcm (∏ l ∈ A, l) d : ℝ)
        else 0) =
      0 := by
  let f (A : Finset ℕ) : ℝ :=
    if k ∣ Nat.lcm (∏ l ∈ A, l) d then (∏ l ∈ A, -(l : ℝ)) / (Nat.lcm (∏ l ∈ A, l) d : ℝ) else 0
  change ∑ A ∈ (insert p P).powerset, f A = 0
  rw [Finset.sum_powerset_insert hpP, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro A hA
  have hpa : p ∉ A := fun ha ↦ hpP (Finset.mem_powerset.mp hA ha)
  let a := ∏ l ∈ A, l
  let L := Nat.lcm a d
  have hL : p.Coprime L :=
    ((Nat.Coprime.prod_right fun l hl ↦ hP l (Finset.mem_powerset.mp hA hl)).mul_right
          hpd).of_dvd_right
      (Nat.lcm_dvd_mul a d)
  have hmul : Nat.lcm (p * a) d = p * L := by
    apply Nat.dvd_antisymm
    · exact
        Nat.lcm_dvd (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_left a d))
          ((Nat.dvd_lcm_right a d).trans (Nat.dvd_mul_left L p))
    · exact
        hL.mul_dvd_of_dvd_of_dvd ((Nat.dvd_mul_right p a).trans (Nat.dvd_lcm_left (p * a) d))
          (Nat.lcm_dvd ((Nat.dvd_mul_left a p).trans (Nat.dvd_lcm_left (p * a) d))
            (Nat.dvd_lcm_right (p * a) d))
  have he : f (insert p A) = -f A := by
    dsimp only [f]
    rw [Finset.prod_insert hpa, Finset.prod_insert hpa]
    change
      (if k ∣ Nat.lcm (p * a) d then _ / (Nat.lcm (p * a) d : ℝ) else 0) =
        -(if k ∣ L then _ / (L : ℝ) else 0)
    simp only [hmul, hpk.symm.dvd_mul_left]
    split
    · rw [Nat.cast_mul, neg_mul, neg_div, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    · exact neg_zero.symm
  rw [he, add_neg_cancel]

/-- In the totient coefficient at `k`, the sum over subsets for an auxiliary modulus `r`
vanishes if `r` has a prime factor dividing neither `k` nor the cutoff divisor `d`. -/
private theorem jutila_corr_sum_eq_zero {r p k d : ℕ} (hp : p ∈ r.primeFactors) (hpd : ¬p ∣ d)
    (hpk : ¬p ∣ k) :
    (∑ A ∈ r.primeFactors.powerset,
        if k ∣ Nat.lcm (∏ l ∈ A, l) d then
          (jutilaCorrCoeff r 1 A : ℝ) / (Nat.lcm (∏ l ∈ A, l) d : ℝ)
        else 0) =
      0 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he :=
    jutila_subset_sum_eq_zero hprime (Finset.notMem_erase p r.primeFactors)
      (hprime.coprime_iff_not_dvd.mpr hpd) (hprime.coprime_iff_not_dvd.mpr hpk)
      (fun l hl ↦
        hprime.coprime_iff_not_dvd.mpr fun hdvd ↦
          (Finset.ne_of_mem_erase hl)
            ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hl)).dvd_iff_eq
                hprime.ne_one |>.mp
              hdvd))
  rw [Finset.insert_erase hp] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro A hA
  rw [jutilaCorrCoeff_one (Finset.mem_powerset.mp hA)]
  simp only [Rat.cast_prod, Rat.cast_neg, Rat.cast_natCast]

/-- For positive indices and squarefree auxiliary moduli, the totient coefficient receives
contributions only from moduli dividing the product of the index and the cutoff divisor. -/
private theorem jutila_corr_sum_eq_zero_of_not_dvd {r k d : ℕ} (hr : Squarefree r) (hk : 0 < k)
    (hd : 0 < d) (h : ¬r ∣ k * d) :
    (∑ A ∈ r.primeFactors.powerset,
        if k ∣ Nat.lcm (∏ l ∈ A, l) d then
          (jutilaCorrCoeff r 1 A : ℝ) / (Nat.lcm (∏ l ∈ A, l) d : ℝ)
        else 0) =
      0 := by
  have hsub : ¬r.primeFactors ⊆ (k * d).primeFactors := by
    intro hs
    apply h
    rw [← Nat.prod_primeFactors_of_squarefree hr]
    exact (Nat.prod_primeFactors_dvd_iff (Nat.mul_pos hk hd).ne').mpr hs
  obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp hsub
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hn : ¬p ∣ k * d := fun hh ↦
    hp' (Nat.mem_primeFactors.mpr ⟨hprime, hh, (Nat.mul_pos hk hd).ne'⟩)
  exact
    jutila_corr_sum_eq_zero hp (fun hh ↦ hn (dvd_mul_of_dvd_right hh k))
      (fun hh ↦ hn (dvd_mul_of_dvd_left hh d))

/-- A squarefree modulus dividing `k * d` already divides the least common multiple. -/
private theorem squarefree_dvd_lcm_of_dvd_mul {r k d : ℕ} (hr : Squarefree r) (hk : 0 < k)
    (hd : 0 < d) (hrd : r ∣ k * d) : r ∣ Nat.lcm k d := by
  rw [← Nat.prod_primeFactors_of_squarefree hr]
  apply (Nat.prod_primeFactors_dvd_iff (Nat.lcm_pos hk hd).ne').mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpd := hprime.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans hrd)
  exact
    Nat.mem_primeFactors.mpr
      ⟨hprime,
        hpd.elim (fun h ↦ h.trans (Nat.dvd_lcm_left k d)) (fun h ↦ h.trans (Nat.dvd_lcm_right k d)),
        (Nat.lcm_pos hk hd).ne'⟩

/-- The prime-subset sum vanishes unless adjoining the modulus or the index to the
cutoff divisor gives the same least common multiple. -/
private theorem jutila_corr_sum_eq_zero_of_lcm_ne {r k d : ℕ} (hr : Squarefree r) (hk : 0 < k)
    (hd : 0 < d) (hne : Nat.lcm r d ≠ Nat.lcm k d) :
    (∑ A ∈ r.primeFactors.powerset,
        if k ∣ Nat.lcm (∏ l ∈ A, l) d then
          (jutilaCorrCoeff r 1 A : ℝ) / (Nat.lcm (∏ l ∈ A, l) d : ℝ)
        else 0) =
      0 := by
  by_cases hrd : r ∣ k * d
  · have hn : ¬k ∣ Nat.lcm r d := fun hh ↦
      hne
        (Nat.dvd_antisymm
          (Nat.lcm_dvd (squarefree_dvd_lcm_of_dvd_mul hr hk hd hrd) (Nat.dvd_lcm_right k d))
          (Nat.lcm_dvd hh (Nat.dvd_lcm_right r d)))
    apply Finset.sum_eq_zero
    intro A hA
    have hAr : (∏ p ∈ A, p) ∣ r := by
      rw [← Nat.prod_primeFactors_of_squarefree hr]
      exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hA)
    exact
      ite_eq_right
        (fun hh ↦
          hn (hh.trans (Nat.lcm_dvd (hAr.trans (Nat.dvd_lcm_left r d)) (Nat.dvd_lcm_right r d))))
  · exact jutila_corr_sum_eq_zero_of_not_dvd hr hk hd hrd

/-- On the surviving support, each contributing subset has the same denominator.
The remaining sum is a signed sum of prime products over subsets attaining that denominator. -/
private theorem jutila_corr_sum_common_denominator {r k d : ℕ} (hr : Squarefree r)
    (he : Nat.lcm r d = Nat.lcm k d) :
    (∑ A ∈ r.primeFactors.powerset,
        if k ∣ Nat.lcm (∏ l ∈ A, l) d then
          (jutilaCorrCoeff r 1 A : ℝ) / (Nat.lcm (∏ l ∈ A, l) d : ℝ)
        else 0) =
      (∑ A ∈ r.primeFactors.powerset with Nat.lcm (∏ l ∈ A, l) d = Nat.lcm k d, ∏ l ∈ A, -(l : ℝ)) /
        (Nat.lcm k d : ℝ) := by
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  have hAr : (∏ p ∈ A, p) ∣ r := by
    rw [← Nat.prod_primeFactors_of_squarefree hr]
    exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hA)
  let L := Nat.lcm (∏ p ∈ A, p) d
  change
    (if k ∣ L then (jutilaCorrCoeff r 1 A : ℝ) / (L : ℝ) else 0) = if L = Nat.lcm k d then _ else 0
  by_cases hk : k ∣ L
  · have hL : L = Nat.lcm k d :=
      Nat.dvd_antisymm (he ▸ Nat.lcm_dvd (hAr.trans (Nat.dvd_lcm_left r d)) (Nat.dvd_lcm_right r d))
        (Nat.lcm_dvd hk (Nat.dvd_lcm_right _ d))
    simp only [hL, Nat.dvd_lcm_left, ite_true, jutilaCorrCoeff_one (Finset.mem_powerset.mp hA),
      Rat.cast_prod, Rat.cast_neg, Rat.cast_natCast]
  · have hn : L ≠ Nat.lcm k d := fun hh ↦ hk (hh.symm ▸ Nat.dvd_lcm_left k d)
    simp only [hk, hn, ite_false]

/-- A subset attains the full least common multiple exactly when it contains every prime
of the squarefree modulus that is absent from the cutoff divisor. -/
private theorem jutila_lcm_subset_iff {r d : ℕ} (hr : Squarefree r) (hd : 0 < d) {A : Finset ℕ}
    (hA : A ⊆ r.primeFactors) :
    Nat.lcm (∏ p ∈ A, p) d = Nat.lcm r d ↔ r.primeFactors \ d.primeFactors ⊆ A := by
  have hP p (hp : p ∈ A) := Nat.prime_of_mem_primeFactors (hA hp)
  let a := ∏ p ∈ A, p
  have ha : 0 < a := Finset.prod_pos fun p hp ↦ (hP p hp).pos
  have hAr : a ∣ r := by
    rw [← Nat.prod_primeFactors_of_squarefree hr]
    exact Finset.prod_dvd_prod_of_subset A r.primeFactors id hA
  constructor
  · intro he p hp
    obtain ⟨hpr, hpd⟩ := Finset.mem_sdiff.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpr
    have hpL : p ∣ Nat.lcm a d :=
      he.symm ▸ (Nat.dvd_of_mem_primeFactors hpr).trans (Nat.dvd_lcm_left r d)
    obtain hpa | hpd' := hprime.dvd_mul.mp (hpL.trans (Nat.lcm_dvd_mul a d))
    · rw [← Nat.primeFactors_prod hP]
      exact Nat.mem_primeFactors.mpr ⟨hprime, hpa, ha.ne'⟩
    · exact (hpd (Nat.mem_primeFactors.mpr ⟨hprime, hpd', hd.ne'⟩)).elim
  · intro hs
    have hrL : r ∣ Nat.lcm a d := by
      rw [← Nat.prod_primeFactors_of_squarefree hr]
      apply (Nat.prod_primeFactors_dvd_iff (Nat.lcm_pos ha hd).ne').mpr
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, (Nat.lcm_pos ha hd).ne'⟩
      by_cases hpd : p ∈ d.primeFactors
      · exact (Nat.dvd_of_mem_primeFactors hpd).trans (Nat.dvd_lcm_right a d)
      · have hpa := hs (Finset.mem_sdiff.mpr ⟨hp, hpd⟩)
        exact (Finset.dvd_prod_of_mem id hpa).trans (Nat.dvd_lcm_left a d)
    exact
      Nat.dvd_antisymm (Nat.lcm_dvd (hAr.trans (Nat.dvd_lcm_left r d)) (Nat.dvd_lcm_right r d))
        (Nat.lcm_dvd hrL (Nat.dvd_lcm_right a d))

/-- A product sum over subsets containing a fixed subset factors into the fixed product
and one Euler factor for each freely chosen element. -/
private theorem sum_prod_powerset_superset {P M : Finset ℕ} (hMP : M ⊆ P) (f : ℕ → ℝ) :
    (∑ A ∈ P.powerset with M ⊆ A, ∏ p ∈ A, f p) = (∏ p ∈ M, f p) * ∏ p ∈ P \ M, (1 + f p) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  symm
  have hdis (B : Finset ℕ) (hB : B ∈ (P \ M).powerset) : Disjoint M B :=
    Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB)
  refine Finset.sum_bij (fun B _ ↦ M ∪ B) ?_ ?_ ?_ ?_
  · intro B hB
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr
            (Finset.union_subset hMP ((Finset.mem_powerset.mp hB).trans Finset.sdiff_subset)),
          Finset.subset_union_left⟩
  · intro B hB C hC he
    simpa only [Finset.union_sdiff_cancel_left (hdis B hB),
      Finset.union_sdiff_cancel_left (hdis C hC)] using congrArg (fun A ↦ A \ M) he
  · intro A hA
    obtain ⟨hAP, hMA⟩ := Finset.mem_filter.mp hA
    exact
      ⟨A \ M,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left M (Finset.mem_powerset.mp hAP)),
        (Finset.union_comm M (A \ M)).trans (Finset.sdiff_union_of_subset hMA)⟩
  · intro B hB
    exact (Finset.prod_union (hdis B hB)).symm

/-- Evaluate the signed subset sum left after taking the common denominator out of a
totient coefficient. Primes not dividing the cutoff are forced, and all others are optional. -/
private theorem jutila_subset_euler_product {r k d : ℕ} (hr : Squarefree r) (hd : 0 < d)
    (he : Nat.lcm r d = Nat.lcm k d) :
    (∑ A ∈ r.primeFactors.powerset with Nat.lcm (∏ p ∈ A, p) d = Nat.lcm k d, ∏ p ∈ A, -(p : ℝ)) =
      (∏ p ∈ r.primeFactors \ d.primeFactors, -(p : ℝ)) *
        ∏ p ∈ r.primeFactors \ (r.primeFactors \ d.primeFactors), (1 - (p : ℝ)) := by
  rw [← he]
  have hf :=
    Finset.filter_congr (s := r.primeFactors.powerset)
      (fun A hA ↦ jutila_lcm_subset_iff hr hd (Finset.mem_powerset.mp hA))
  rw [hf]
  simpa only [sub_eq_add_neg] using
    sum_prod_powerset_superset (P := r.primeFactors) (M := r.primeFactors \ d.primeFactors)
      Finset.sdiff_subset (fun p ↦ -(p : ℝ))

/-- The forced prime factors cancel against the least common multiple. The optional primes
give the totient of the gcd, and the sign depends on the number of primes of the modulus. -/
private theorem jutila_euler_quotient {r d : ℕ} (hr : Squarefree r) (hd : 0 < d) :
    ((∏ p ∈ r.primeFactors \ d.primeFactors, -(p : ℝ)) *
          ∏ p ∈ r.primeFactors \ (r.primeFactors \ d.primeFactors), (1 - (p : ℝ))) /
        (Nat.lcm r d : ℝ) =
      (-1 : ℝ) ^ r.primeFactors.card * ((r.gcd d).totient : ℝ) / (d : ℝ) := by
  let g := r.gcd d
  let M := r.primeFactors \ d.primeFactors
  let N := r.primeFactors ∩ d.primeFactors
  let a := ∏ p ∈ M, p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r hd
  have ha : 0 < a :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
  have hgN : g.primeFactors = N := Nat.primeFactors_gcd hr.ne_zero hd.ne'
  have hs : Squarefree g := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left r d) hr
  have hgprod : (∏ p ∈ N, p) = g := by rw [← hgN, Nat.prod_primeFactors_of_squarefree hs]
  have hpart : M ∪ N = r.primeFactors := Finset.sdiff_union_inter _ _
  have hdis : Disjoint M N := Finset.disjoint_sdiff_inter _ _
  have hprod : a * g = r := by
    rw [← hgprod, ← Finset.prod_union hdis, hpart, Nat.prod_primeFactors_of_squarefree hr]
  have hlcm : Nat.lcm r d = a * d := by
    apply Nat.mul_left_cancel hg
    rw [Nat.gcd_mul_lcm, ← hprod]
    ac_rfl
  have hcard : M.card + N.card = r.primeFactors.card := by
    rw [← Finset.card_union_of_disjoint hdis, hpart]
  have htot : (∏ p ∈ N, ((p : ℝ) - 1)) = (g.totient : ℝ) := by
    have ht := Nat.totient_mul_prod_primeFactors g
    rw [Nat.prod_primeFactors_of_squarefree hs] at ht
    have htn : g.totient = ∏ p ∈ g.primeFactors, (p - 1) :=
      Nat.mul_left_cancel hg ((Nat.mul_comm g g.totient).trans ht)
    rw [htn, hgN, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    simpa only [Nat.cast_one] using
      (Nat.cast_sub (R := ℝ) (Nat.prime_of_mem_primeFactors (hgN.symm ▸ hp)).one_le).symm
  have hneg (p : ℕ) : (1 : ℝ) - p = -((p : ℝ) - 1) := (neg_sub _ _).symm
  rw [Finset.sdiff_sdiff_self_left]
  change ((∏ p ∈ M, -(p : ℝ)) * ∏ p ∈ N, (1 - (p : ℝ))) / _ = _
  have hcast : (a : ℝ) = ∏ p ∈ M, (p : ℝ) := Nat.cast_prod _ _
  simp only [hneg, Finset.prod_neg, hlcm, Nat.cast_mul]
  rw [← hcast, htot]
  rw [← hcard, pow_add]
  have he :
    (-1 : ℝ) ^ M.card * (a : ℝ) * ((-1 : ℝ) ^ N.card * (g.totient : ℝ)) =
      (a : ℝ) * (((-1 : ℝ) ^ M.card * (-1 : ℝ) ^ N.card) * (g.totient : ℝ)) := by
    ac_rfl
  rw [he, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ha.ne')]

/-- Restrict each totient coefficient using the least common multiple with the cutoff
divisor. The surviving moduli share the index's least common multiple with the cutoff.
The signed subset sum reduces to the totient of the gcd divided by the cutoff divisor. -/
public theorem jutila_totient_coeff_eq {S : Finset ℕ} (hS : ∀ r ∈ S, Squarefree r) {k : ℕ}
    (hk : 0 < k) (V : ℕ) (c ξ : ℕ → ℚ) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let D (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
    (∑ i ∈ I with k ∣ D i, (b i : ℝ) / (D i : ℝ)) =
      ∑ d ∈ Finset.Ioc 0 V,
        (ξ d : ℝ) *
          ∑ r ∈ S with Nat.lcm r d = Nat.lcm k d,
            (c r : ℝ) * (((-1 : ℝ) ^ r.primeFactors.card * ((r.gcd d).totient : ℝ)) / (d : ℝ)) := by
  intro I D b
  simp only [I, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have he :
    (∑ A ∈ r.primeFactors.powerset,
        if k ∣ D (⟨r, A⟩, d) then (b (⟨r, A⟩, d) : ℝ) / (D (⟨r, A⟩, d) : ℝ) else 0) =
      ((ξ d : ℝ) * (c r : ℝ)) *
        (∑ A ∈ r.primeFactors.powerset,
          if k ∣ Nat.lcm (∏ p ∈ A, p) d then
            (jutilaCorrCoeff r 1 A : ℝ) / (Nat.lcm (∏ p ∈ A, p) d : ℝ)
          else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    by_cases ha : k ∣ Nat.lcm (∏ p ∈ A, p) d
    · simp only [D, b, ha, ite_true, Rat.cast_mul, div_eq_mul_inv]
      ac_rfl
    · simp only [D, ha, ite_false, mul_zero]
  rw [he, mul_assoc]
  by_cases hrd : Nat.lcm r d = Nat.lcm k d
  · have hE := jutila_subset_euler_product (hS r hr) (Finset.mem_Ioc.mp hd).1 hrd
    have hQ := jutila_euler_quotient (hS r hr) (Finset.mem_Ioc.mp hd).1
    rw [hrd] at hQ
    simp only [hrd, ite_true, jutila_corr_sum_common_denominator (hS r hr) hrd, hE, hQ]
  · have hz := jutila_corr_sum_eq_zero_of_lcm_ne (hS r hr) hk (Finset.mem_Ioc.mp hd).1 hrd
    simp only [hrd, ite_false, hz, mul_zero]

/-- The first totient coefficient is a divisor sum with the explicit Euler factor
signed totient for each squarefree auxiliary modulus `r` dividing the cutoff divisor. -/
public theorem jutila_totient_coeff_one {S : Finset ℕ} (hS : ∀ r ∈ S, Squarefree r) (V : ℕ)
    (c ξ : ℕ → ℚ) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let D (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
    (∑ i ∈ I with 1 ∣ D i, (b i : ℝ) / (D i : ℝ)) =
      ∑ d ∈ Finset.Ioc 0 V,
        (ξ d : ℝ) *
          ∑ r ∈ S with r ∣ d,
            (c r : ℝ) * (((-1 : ℝ) ^ r.primeFactors.card * (r.totient : ℝ)) / (d : ℝ)) := by
  intro I D b
  rw [jutila_totient_coeff_eq hS Nat.zero_lt_one V c ξ]
  simp only [Nat.lcm_eq_right (one_dvd _)]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  have hf : (S.filter fun r ↦ Nat.lcm r d = d) = S.filter (fun r ↦ r ∣ d) := by
    apply Finset.filter_congr
    intro r _
    exact ⟨fun h ↦ h ▸ Nat.dvd_lcm_left r d, Nat.lcm_eq_right⟩
  rw [hf]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨_, hrd⟩ := Finset.mem_filter.mp hr
  rw [Nat.gcd_eq_left hrd]

/-- Squared smoothing weight for a Dirichlet coefficient at index `n`.
The real part `α` supplies the power and `Y` supplies the exponential scale. -/
@[expose]
public noncomputable def jutilaSmoothSq (α Y : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-2 * α) * Real.exp (-2 * ((n : ℝ) / Y))

/-- For real part above one half the squared smoothing weights have a tail bound independent
of the upper cutoff. Keep the exponential at the left endpoint and integrate the power. -/
public theorem jutila_smooth_sum_le {Z U : ℕ} (hZ : 0 < Z) {α Y : ℝ} (hα : 1 / 2 < α) (hY : 0 < Y) :
    (∑ n ∈ Finset.Ioc Z U, jutilaSmoothSq α Y n) ≤
      ((Z : ℝ) ^ (1 - 2 * α) / (2 * α - 1)) * Real.exp (-2 * ((Z : ℝ) / Y)) := by
  let w (n : ℕ) := (n : ℝ) ^ (-2 * α)
  have hz := Nat.cast_pos (α := ℝ).mpr hZ
  have hex : -2 * α < -1 := by linarith only [hα]
  have hm : AntitoneOn (fun x : ℝ ↦ x ^ (-2 * α)) (Set.Icc (Z : ℝ) U) := fun _ hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (hz.trans_le hx.1) hxy (by linarith only [hex])
  have hi :=
    hm.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt hex hz)
      (fun x hx ↦ Real.rpow_nonneg (hz.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt hex hz, show -2 * α + 1 = -(2 * α - 1) by ring, neg_div_neg_eq,
    show -(2 * α - 1) = 1 - 2 * α by ring] at hi
  have hp : (∑ n ∈ Finset.Ioc Z U, w n) ≤ (Z : ℝ) ^ (1 - 2 * α) / (2 * α - 1) := by
    simpa only [Finset.sum_Ico_add' w, Finset.Ico_add_one_add_one_eq_Ioc, w] using hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have hn' : (Z : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le
  exact
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hn' hY.le) (by norm_num only)))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Transfer a linear interval-prefix estimate to decreasing nonnegative weights.
The slope is multiplied by the sum of the weights, and the additive error is charged once. -/
private theorem weighted_interval_prefix_le (f w : ℕ → ℝ) (Z U : ℕ) (A B : ℝ) (hZU : Z < U)
    (hw : ∀ n, Z < n → w (n + 1) ≤ w n) (hp : ∀ n, 0 ≤ w n)
    (hF : ∀ n, Z < n → (∑ j ∈ Finset.Ioc Z n, f j) ≤ A * ((n : ℝ) - Z) + B) :
    (∑ n ∈ Finset.Ioc Z U, f n * w n) ≤ A * (∑ n ∈ Finset.Ioc Z U, w n) + B * w (Z + 1) := by
  let E (n : ℕ) := A * ((n : ℝ) - Z) + B - ∑ j ∈ Finset.Ioc Z n, f j
  have hE (n : ℕ) (hn : Z < n) : 0 ≤ E n := sub_nonneg.mpr (hF n hn)
  suffices h :
    (∑ n ∈ Finset.Ioc Z U, f n * w n) + E U * w U ≤ A * (∑ n ∈ Finset.Ioc Z U, w n) + B * w (Z + 1)
    by exact (le_add_of_nonneg_right (mul_nonneg (hE U hZU) (hp U))).trans h
  induction U, hZU using Nat.le_induction with
  | base =>
    simp only [Finset.sum_Ioc_succ_top (show Z ≤ Z from le_rfl), Finset.Ioc_self, Finset.sum_empty,
      zero_add, E, Nat.cast_succ, add_sub_cancel_left]
    apply le_of_eq
    ring
  | succ n hn
    ih =>
    have he : E (n + 1) = E n + A - f (n + 1) := by
      simp only [E, Nat.cast_succ, Finset.sum_Ioc_succ_top (Nat.le_of_succ_le hn)]
      ring
    simp only [Finset.sum_Ioc_succ_top (Nat.le_of_succ_le hn), he]
    linarith only [ih, mul_le_mul_of_nonneg_left (hw n hn) (hE n hn)]

/-- Use the exact smoothing and real-part weights in the joint coefficient energy.
Partial summation charges the interval rounding error only at the first index. -/
private theorem jutila_joint_energy_weighted (S : Finset ℕ) (c : ℕ → ℚ) (V : ℕ) (ξ : ℕ → ℚ)
    {Z U : ℕ} (hZU : Z < U) {α Y : ℝ} (hα : 0 ≤ α) (hY : 0 < Y) (M : ℕ) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let d (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
    let a (n : ℕ) : ℂ :=
      (jutilaWeightSum S c n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
        (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    let w (n : ℕ) := (n : ℝ) ^ (-2 * α) * Real.exp (-2 * ((n : ℝ) / Y))
    (∀ i ∈ I, d i ∈ Finset.Icc 1 M) →
      (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤
        (∑ i ∈ I, ∑ j ∈ I, (b i : ℝ) * (b j : ℝ) / Nat.lcm (d i) (d j)) *
            (∑ n ∈ Finset.Ioc Z U, w n) +
          (∑ k ∈ Finset.Icc 1 M, |∑ i ∈ I with d i = k, (b i : ℝ)|) ^ 2 * w (Z + 1) := by
  intro I d b a w hd
  let u (n : ℕ) : ℚ := jutilaWeightSum S c n * ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k
  let f (n : ℕ) : ℝ := ((u n : ℝ) ^ 2)
  have hcoef (n : ℕ) (hn : Z < n) : ‖realWeightedCoeff a α n‖ ^ 2 = f n * w n := by
    have hn₁ : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le Z)).trans hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
    simp only [realWeightedCoeff, a, f, u, Rat.cast_mul, norm_mul, Complex.norm_ratCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), max_eq_right hn₁, w]
    rw [mul_comm (-α), ← Real.rpow_def_of_pos hn₀]
    simp only [mul_pow, sq_abs]
    rw [← Real.exp_natCast_mul]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le, Nat.cast_ofNat]
    rw [show (2 : ℝ) * -((n : ℝ) / Y) = -2 * ((n : ℝ) / Y) by ring]
    ring_nf
  calc
    _ = ∑ n ∈ Finset.Ioc Z U, f n * w n :=
      Finset.sum_congr rfl fun n hn ↦ hcoef n (Finset.mem_Ioc.mp hn).1
    _ ≤ _ := by
      apply weighted_interval_prefix_le f w Z U _ _ hZU
      · intro n hn
        have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
        have hn' : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
        dsimp only [w]
        exact
          mul_le_mul (Real.rpow_le_rpow_of_nonpos hn₀ hn' (by linarith only [hα]))
            (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hn' hY.le) (by norm_num only)))
            (Real.exp_pos _).le (Real.rpow_nonneg hn₀.le _)
      · intro n
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_pos _).le
      · intro n hn
        have he := grouped_square_error I M d b hd hn.le
        dsimp only at he
        rw [divisor_indexed_square_Ioc I d b hn.le, ← jutila_joint_square_eq S c V ξ hn.le] at he
        have hb := sub_le_iff_le_add.mp ((le_abs_self _).trans he)
        have hb' := (Rat.cast_le (K := ℝ)).mpr (hb.trans_eq (add_comm _ _))
        simpa only [I, d, b, u, f, Rat.cast_sum, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
          Rat.cast_div, Rat.cast_natCast, Rat.cast_abs, Rat.cast_pow, mul_comm] using hb'

/-- Each joint divisor index is positive and at most the product of the cutoffs. -/
private theorem jutila_divisor_index_mem {S : Finset ℕ} {R V : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (i : (Σ _ : ℕ, Finset ℕ) × ℕ)
    (hi : i ∈ (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)) :
    (∏ p ∈ i.1.2, p).lcm i.2 ∈ Finset.Icc 1 (R * V) := by
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
  obtain ⟨hr, hW⟩ := Finset.mem_sigma.mp hi₁
  obtain ⟨hrR, hsq⟩ := Finset.mem_filter.mp (hS hr)
  have hW' := Finset.mem_powerset.mp hW
  have hprod : 0 < ∏ p ∈ i.1.2, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hW' hp)).pos
  have hdiv : (∏ p ∈ i.1.2, p) ∣ i.1.1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ id hW'
  have hprodR : (∏ p ∈ i.1.2, p) ≤ R :=
    (Nat.le_of_dvd (Finset.mem_Icc.mp hrR).1 hdiv).trans (Finset.mem_Icc.mp hrR).2
  have hi₂' := Finset.mem_Ioc.mp hi₂
  exact
    Finset.mem_Icc.mpr
      ⟨Nat.lcm_pos hprod hi₂'.1,
        (Nat.le_of_dvd (Nat.mul_pos hprod hi₂'.1) (Nat.lcm_dvd_mul _ _)).trans
          (Nat.mul_le_mul hprodR hi₂'.2)⟩

/-- Diagonalize the joint detector energy. Auxiliary moduli at most `R` give divisor indices at
most `R * V`. The totient main term is multiplied by the sum of exact squared weights. -/
public theorem jutila_joint_energy_totient_le {S : Finset ℕ} {R : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (c : ℕ → ℚ) (V : ℕ) (ξ : ℕ → ℚ) {Z U : ℕ}
    (hZU : Z ≤ U) {α Y : ℝ} (hα : 0 ≤ α) (hY : 0 < Y) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let d (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := Nat.lcm (∏ p ∈ i.1.2, p) i.2
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 * ξ i.2
    let a (n : ℕ) : ℂ :=
      (jutilaWeightSum S c n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
        (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    let w := jutilaSmoothSq α Y
    (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤
      (∑ k ∈ Finset.Icc 1 (R * V),
            (k.totient : ℝ) * (∑ i ∈ I with k ∣ d i, (b i : ℝ) / (d i : ℝ)) ^ 2) *
          (∑ n ∈ Finset.Ioc Z U, w n) +
        (∑ k ∈ Finset.Icc 1 (R * V), |∑ i ∈ I with d i = k, (b i : ℝ)|) ^ 2 * w (Z + 1) := by
  intro I d b a w
  rcases eq_or_lt_of_le hZU with rfl | hlt
  · simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, zero_add]
    exact mul_nonneg (sq_nonneg _) (jutila_smooth_sq_nonneg α Y (Z + 1))
  have hd : ∀ i ∈ I, d i ∈ Finset.Icc 1 (R * V) := jutila_divisor_index_mem hS
  have he := indexed_lcm_eq_totient I (R * V) d (fun i ↦ (b i : ℝ)) hd
  have h := jutila_joint_energy_weighted S c V ξ hlt hα hY (R * V) hd
  change
    (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤
      (∑ i ∈ I, ∑ j ∈ I, (b i : ℝ) * (b j : ℝ) / Nat.lcm (d i) (d j)) *
          (∑ n ∈ Finset.Ioc Z U, w n) +
        (∑ k ∈ Finset.Icc 1 (R * V), |∑ i ∈ I with d i = k, (b i : ℝ)|) ^ 2 * w (Z + 1) at h
  rwa [he] at h

/-- The signed joint coefficient at one common divisor index, before taking
the absolute value in the rounding estimate. -/
@[expose]
public noncomputable def jutilaGroupedCoeff (S : Finset ℕ) (c : ℕ → ℚ) (V : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    ℝ :=
  let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
  ∑ i ∈ I with (∏ p ∈ i.1.2, p).lcm i.2 = k, (c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 : ℚ) * w i.2

/-- Expand the detector coefficient into its signed grouped divisor indicators.
The joint divisor indices are bounded by the product of the cutoffs. -/
public theorem jutila_grouped_coeff_expand {S : Finset ℕ} {R V n : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hn : 0 < n) (c : ℕ → ℚ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (R * V) with k ∣ n, jutilaGroupedCoeff S c V w k) =
      (jutilaWeightSum S c n : ℝ) * ∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, w d := by
  let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
  let d (i : (Σ _ : ℕ, Finset ℕ) × ℕ) := (∏ p ∈ i.1.2, p).lcm i.2
  let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) : ℝ := (c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 : ℚ) * w i.2
  let f (k : ℕ) : ℝ := if k ∣ n then 1 else 0
  have he := sum_fibers_mul I (Finset.Icc 1 (R * V)) d b (jutila_divisor_index_mem hS) f
  have hf (x : ℝ) (k : ℕ) : x * f k = if k ∣ n then x else 0 := by
    simp only [f, mul_ite, mul_one, mul_zero]
  simp only [hf, ← Finset.sum_filter] at he
  change (∑ k ∈ Finset.Icc 1 (R * V) with k ∣ n, ∑ i ∈ I with d i = k, b i) = _
  rw [← he]
  have hi : n.divisors ∩ Finset.Ioc 0 V = (Finset.Ioc 0 V).filter (fun k ↦ k ∣ n) := by
    ext k
    rw [Finset.mem_inter, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, hn.ne'⟩, h.1⟩⟩
  have hw (r : ℕ) :
    (jutilaWeight r n : ℝ) =
      ∑ W ∈ r.primeFactors.powerset,
        if (∏ p ∈ W, p) ∣ n then (jutilaCorrCoeff r 1 W : ℝ) else 0 := by
    have h :
      jutilaWeight r n =
        ∑ W ∈ r.primeFactors.powerset, if (∏ p ∈ W, p) ∣ n then jutilaCorrCoeff r 1 W else 0 := by
      simpa only [jutilaWeight_one, mul_one, Nat.primeFactors_one, Finset.union_empty] using
        jutila_correlation_expand r 1 hn.ne'
    rw [h, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro W _
    by_cases hW : (∏ p ∈ W, p) ∣ n <;> simp only [hW, ite_true, ite_false, Rat.cast_zero]
  dsimp only [I, d, b]
  rw [hi, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_sigma,
    jutilaWeightSum_eq_sum, Rat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Rat.cast_mul, hw, Finset.mul_sum (s := r.primeFactors.powerset), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro W _
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hW : (∏ p ∈ W, p) ∣ n <;> by_cases hk : k ∣ n <;>
    simp only [Nat.lcm_dvd_iff, hW, hk, and_self, false_and, and_false, ite_true, ite_false,
      Rat.cast_mul, zero_mul, mul_zero]

/-- Below the joint divisor bound, the grouped expansion runs over the whole
divisor set of the detector index. -/
public theorem jutila_grouped_coeff_sum {S : Finset ℕ} {R V n : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hn : 0 < n) (hnM : n ≤ R * V) (c : ℕ → ℚ)
    (w : ℕ → ℝ) :
    (∑ k ∈ n.divisors, jutilaGroupedCoeff S c V w k) =
      (jutilaWeightSum S c n : ℝ) * ∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, w d := by
  have hD : (Finset.Icc 1 (R * V)).filter (fun k ↦ k ∣ n) = n.divisors := by
    ext k
    constructor
    · intro hk
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hk).2, hn.ne'⟩
    · intro hk
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk, (Nat.divisor_le hk).trans hnM⟩,
            Nat.dvd_of_mem_divisors hk⟩
  simpa only [hD] using jutila_grouped_coeff_expand (V := V) hS hn c w

/-- Signed discrepancy between the weighted sum over multiples and its density
prediction on the same interval. The sign is retained for the joint quadratic form. -/
@[expose]
public noncomputable def jutilaMultipleError (Z U : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ioc Z U with d ∣ n, w n) - (∑ n ∈ Finset.Ioc Z U, w n) / (d : ℝ)

/-- Above the top endpoint there are no positive multiples in the interval.
The signed discrepancy is precisely the negative density prediction. -/
public theorem jutila_multiple_error_of_gt {Z U d : ℕ} (h : U < d) (w : ℕ → ℝ) :
    jutilaMultipleError Z U w d = -((∑ n ∈ Finset.Ioc Z U, w n) / (d : ℝ)) := by
  unfold jutilaMultipleError
  have he : (Finset.Ioc Z U).filter (fun n ↦ d ∣ n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hnI, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₀, hnU⟩ := Finset.mem_Ioc.mp hnI
    exact (not_lt_of_ge ((Nat.le_of_dvd ((Nat.zero_le Z).trans_lt hn₀) hd).trans hnU)) h
  rw [he, Finset.sum_empty, zero_sub]

/-- Expand the weighted second moment of divisor indicators into the totient
main term and the signed weighted discrepancy over pairs of divisor indices. -/
public theorem jutila_weighted_divisor_square_eq (M Z U : ℕ) (B w : ℕ → ℝ) :
    let D := Finset.Icc 1 M
    (∑ n ∈ Finset.Ioc Z U, (∑ k ∈ D with k ∣ n, B k) ^ 2 * w n) =
      (∑ k ∈ D, (k.totient : ℝ) * (∑ d ∈ D with k ∣ d, B d / (d : ℝ)) ^ 2) *
          (∑ n ∈ Finset.Ioc Z U, w n) +
        ∑ v ∈ D, ∑ t ∈ D, B v * B t * jutilaMultipleError Z U w (v.lcm t) := by
  intro D
  let N := Finset.Ioc Z U
  let L := ∑ n ∈ N, w n
  calc
    _ = ∑ n ∈ N, ∑ v ∈ D, ∑ t ∈ D, if v.lcm t ∣ n then (B v * B t) * w n else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_filter, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      by_cases hv : v ∣ n <;> by_cases ht : t ∣ n <;>
        simp only [Nat.lcm_dvd_iff, hv, ht, and_self, false_and, and_false, ite_true, ite_false,
          zero_mul, mul_zero]
    _ = ∑ v ∈ D, ∑ t ∈ D, B v * B t * (L / (v.lcm t : ℝ) + jutilaMultipleError Z U w (v.lcm t)) :=
      by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      dsimp only [L, N, jutilaMultipleError]
      exact (add_sub_cancel _ _).symm
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [← Arithmetic.lcm_quadratic_eq_totient]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
      exact
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Reindex the weighted multiples by their quotient. This removes all
divisibility tests from the signed discrepancy at a fixed modulus. -/
public theorem jutila_multiple_error_eq_quotient (Z U : ℕ) {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ) :
    jutilaMultipleError Z U w d =
      (∑ n ∈ Finset.Ioc (Z / d) (U / d), w (n * d)) - (∑ n ∈ Finset.Ioc Z U, w n) / (d : ℝ) := by
  unfold jutilaMultipleError
  congr 1
  symm
  refine Finset.sum_bij (fun n _ ↦ n * d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro n hn
    obtain ⟨hnZ, hnU⟩ := Finset.mem_Ioc.mp hn
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hnZ, (Nat.le_div_iff_mul_le hd).mp hnU⟩,
          dvd_mul_left d n⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro n hn
    obtain ⟨hnI, hnd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnZ, hnU⟩ := Finset.mem_Ioc.mp hnI
    refine ⟨n / d, Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hnU⟩, Nat.div_mul_cancel hnd⟩
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rwa [Nat.div_mul_cancel hnd]

/-- The exact energy involves only pairs whose least common multiple occurs
below the upper cutoff. On that support the signed error is combined with the density term. -/
public theorem jutila_weighted_square_truncated (M Z U : ℕ) (B w : ℕ → ℝ) :
    let D := Finset.Icc 1 M
    let L := ∑ n ∈ Finset.Ioc Z U, w n
    (∑ n ∈ Finset.Ioc Z U, (∑ k ∈ D with k ∣ n, B k) ^ 2 * w n) =
      ∑ v ∈ D,
        ∑ t ∈ D with v.lcm t ≤ U,
          B v * B t * (L / (v.lcm t : ℝ) + jutilaMultipleError Z U w (v.lcm t)) := by
  intro D L
  rw [jutila_weighted_divisor_square_eq, ← Arithmetic.lcm_quadratic_eq_totient]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : v.lcm t ≤ U
  · rw [ite_eq_left ht]
    simp only [div_eq_mul_inv]
    ring
  · rw [ite_eq_right ht, jutila_multiple_error_of_gt (Nat.lt_of_not_ge ht)]
    simp only [div_eq_mul_inv]
    ring

/-- Signed coefficient of a least common multiple in the square of a divisor sum.
Both copies of the original coefficients are combined before weighting by the modulus. -/
@[expose]
public noncomputable def jutilaLcmSquareCoeff (M : ℕ) (B : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ ((Finset.Icc 1 M).product (Finset.Icc 1 M)).filter (fun p ↦ p.1.lcm p.2 = d), B p.1 * B p.2

/-- Group the truncated moment by one least common multiple. Quotient sums retain
all cancellation between pairs with that same least common multiple. -/
public theorem jutila_weighted_square_by_lcm (M Z U : ℕ) (B w : ℕ → ℝ) :
    let D := Finset.Icc 1 M
    (∑ n ∈ Finset.Ioc Z U, (∑ k ∈ D with k ∣ n, B k) ^ 2 * w n) =
      ∑ d ∈ Finset.Icc 1 U,
        jutilaLcmSquareCoeff M B d * (∑ n ∈ Finset.Ioc (Z / d) (U / d), w (n * d)) := by
  intro D
  let I := (D.product D).filter (fun p ↦ p.1.lcm p.2 ≤ U)
  let f (p : ℕ × ℕ) := p.1.lcm p.2
  let b (p : ℕ × ℕ) := B p.1 * B p.2
  let g (d : ℕ) := ∑ n ∈ Finset.Ioc (Z / d) (U / d), w (n * d)
  have hI (p : ℕ × ℕ) (hp : p ∈ I) : f p ∈ Finset.Icc 1 U := by
    obtain ⟨hD, hU⟩ := Finset.mem_filter.mp hp
    obtain ⟨hv, ht⟩ := Finset.mem_product.mp hD
    exact Finset.mem_Icc.mpr ⟨Nat.lcm_pos (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp ht).1, hU⟩
  calc
    _ = ∑ v ∈ D, ∑ t ∈ D with v.lcm t ≤ U, B v * B t * g (v.lcm t) := by
      rw [jutila_weighted_square_truncated M Z U B w]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro t ht
      have htD := (Finset.mem_filter.mp ht).1
      rw [jutila_multiple_error_eq_quotient Z U
          (Nat.lcm_pos (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp htD).1),
        add_sub_cancel]
    _ = ∑ p ∈ I, b p * g (f p) := by
      dsimp only [I, b, f]
      simp only [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    _ = _ := by
      rw [sum_fibers_mul I (Finset.Icc 1 U) f b hI g]
      apply Finset.sum_congr rfl
      intro d hd
      congr 1
      have he : I.filter (fun p ↦ f p = d) = (D.product D).filter (fun p ↦ f p = d) := by
        ext p
        simp only [I, f, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ (Finset.mem_Icc.mp hd).2⟩, h.2⟩⟩
      rw [he]
      rfl

/-- Rewrite the signed energy on the right of the separated-zero estimate
as one sum over the moduli that have a positive multiple below the upper cutoff. -/
public theorem jutila_signed_energy_by_lcm (M Z U : ℕ) (B W : ℕ → ℝ) :
    let D := Finset.Icc 1 M
    (∑ k ∈ D, (k.totient : ℝ) * (∑ d ∈ D with k ∣ d, B d / (d : ℝ)) ^ 2) *
          (∑ n ∈ Finset.Ioc Z U, W n) +
        (∑ v ∈ D, ∑ t ∈ D, B v * B t * jutilaMultipleError Z U W (v.lcm t)) =
      ∑ d ∈ Finset.Icc 1 U,
        jutilaLcmSquareCoeff M B d * (∑ n ∈ Finset.Ioc (Z / d) (U / d), W (n * d)) :=
  (jutila_weighted_divisor_square_eq M Z U B W).symm.trans (jutila_weighted_square_by_lcm M Z U B W)

/-- Express the real-weight detector energy as the totient main term plus the
signed rounding term, without estimating the two-variable discrepancy by absolute mass. -/
public theorem jutila_detector_energy_signed_eq {S : Finset ℕ} {R : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (c : ℕ → ℚ) (V Z U : ℕ) (w : ℕ → ℝ) (α Y : ℝ) :
    let D := Finset.Icc 1 (R * V)
    let B := jutilaGroupedCoeff S c V w
    let W := jutilaSmoothSq α Y
    (∑ n ∈ Finset.Ioc Z U,
        ((jutilaWeightSum S c n : ℝ) * ∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, w d) ^ 2 * W n) =
      (∑ k ∈ D, (k.totient : ℝ) * (∑ d ∈ D with k ∣ d, B d / (d : ℝ)) ^ 2) *
          (∑ n ∈ Finset.Ioc Z U, W n) +
        ∑ v ∈ D, ∑ t ∈ D, B v * B t * jutilaMultipleError Z U W (v.lcm t) := by
  intro D B W
  calc
    _ = ∑ n ∈ Finset.Ioc Z U, (∑ k ∈ D with k ∣ n, B k) ^ 2 * W n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn₀ := (Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1
      rw [jutila_grouped_coeff_expand hS hn₀ c w]
    _ = _ := jutila_weighted_divisor_square_eq (R * V) Z U B W

/-- Initial divisor cancellation forces each grouped coefficient through the
lower cutoff to be the Möbius value times the detector's coefficient at one. -/
public theorem jutila_grouped_coeff_initial {S : Finset ℕ} {R V Z : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hZ : Z ≤ R * V) (hV : 1 ≤ V) (c : ℕ → ℚ)
    (w : ℕ → ℝ) (h1 : w 1 = 1)
    (hsmall : ∀ n, 1 < n → n ≤ Z → ∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, w d = 0) {k : ℕ} (hk : 0 < k)
    (hkZ : k ≤ Z) :
    jutilaGroupedCoeff S c V w k = (ArithmeticFunction.moebius k : ℝ) * (∑ r ∈ S, (c r : ℝ)) := by
  let B := jutilaGroupedCoeff S c V w
  let A := ∑ r ∈ S, (c r : ℝ)
  let f (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ) * A
  have hsum (n : ℕ) (hn : 0 < n) (hnZ : n ≤ Z) :
    (∑ d ∈ n.divisors, B d) = ∑ d ∈ n.divisors, f d := by
    have hμ :=
      congrArg (fun a : ArithmeticFunction ℝ ↦ a n)
        (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
    rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at hμ
    change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = (if n = 1 then 1 else 0) at hμ
    dsimp only [f]
    rw [← Finset.sum_mul, hμ, jutila_grouped_coeff_sum hS hn (hnZ.trans hZ)]
    by_cases h : n = 1
    · subst n
      have hi : (1 : ℕ).divisors ∩ Finset.Ioc 0 V = {1} := by
        rw [Nat.divisors_one, Finset.singleton_inter_of_mem (Finset.mem_Ioc.mpr ⟨Nat.one_pos, hV⟩)]
      rw [hi, Finset.sum_singleton, h1, mul_one, ite_eq_left rfl, one_mul, jutilaWeightSum_eq_sum,
        Rat.cast_sum]
      simp only [A, jutilaWeight_at_one, mul_one]
    · rw [hsmall n (lt_of_le_of_ne hn (Ne.symm h)) hnZ, mul_zero, ite_eq_right h, zero_mul]
  change B k = f k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hmem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk.ne'⟩
    have he : (∑ d ∈ k.divisors.erase k, B d) = ∑ d ∈ k.divisors.erase k, f d := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdne, hdmem⟩ := Finset.mem_erase.mp hd
      have hdle := Nat.divisor_le hdmem
      exact ih d (lt_of_le_of_ne hdle hdne) (Nat.pos_of_mem_divisors hdmem) (hdle.trans hkZ)
    have ht := hsum k hk hkZ
    rw [← Finset.sum_erase_add _ B hmem, ← Finset.sum_erase_add _ f hmem, he] at ht
    exact add_left_cancel ht

/-- Absolute mass after grouping the signed joint coefficients by their divisor index.
Real cutoff weights allow the same expression before and after rational approximation. -/
@[expose]
public noncomputable def jutilaGroupedMass (S : Finset ℕ) (c : ℕ → ℚ) (M V : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, |jutilaGroupedCoeff S c V w k|

/-- The initial squarefree indices give a lower bound for the grouped absolute
mass. Cancellation in the divisor sum does not remove these absolute values. -/
public theorem jutila_grouped_graham_mass_ge {S : Finset ℕ} {R V Z : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hR : 1 ≤ R) (hZ : 1 ≤ Z) (hZV : Z < V)
    (c : ℕ → ℚ) :
    let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
    (((Finset.Icc 1 Z).filter Squarefree).card : ℝ) * |∑ r ∈ S, (c r : ℝ)| ≤
      jutilaGroupedMass S c (R * V) V w := by
  intro w
  have hL : 0 < Real.log ((V : ℝ) / Z) :=
    Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hZ)).mpr (Nat.cast_lt.mpr hZV))
  have hV : 1 ≤ V := hZ.trans hZV.le
  have hZ' : Z ≤ R * V := hZV.le.trans (Nat.le_mul_of_pos_left V hR)
  have hw₁ : w 1 = 1 := by
    dsimp only [w]
    rw [Arithmetic.grahamWeight_of_le Nat.one_pos hZ hZV.le, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, one_mul, div_self hL.ne']
  have hsmall (n : ℕ) (hn : 1 < n) (hnZ : n ≤ Z) : ∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, w d = 0 := by
    have hi : n.divisors ∩ Finset.Ioc 0 V = n.divisors :=
      Finset.inter_eq_left.mpr fun d hd ↦
        Finset.mem_Ioc.mpr
          ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans (hnZ.trans hZV.le)⟩
    rw [hi]
    dsimp only [w]
    rw [← Finset.sum_div, Arithmetic.sum_grahamWeight_eq_zero hn hnZ hZV.le, zero_div]
  calc
    _ = ∑ k ∈ (Finset.Icc 1 Z).filter Squarefree, |jutilaGroupedCoeff S c V w k| := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hkI, hkS⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk₀, hkZ⟩ := Finset.mem_Icc.mp hkI
      rw [jutila_grouped_coeff_initial hS hZ' hV c w hw₁ hsmall hk₀ hkZ, abs_mul, ← Int.cast_abs,
        ArithmeticFunction.abs_moebius_eq_one_of_squarefree hkS, Int.cast_one, one_mul]
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right hZ'))
        (fun _ _ _ ↦ abs_nonneg _)

/-- Perturbing each cutoff weight by at most epsilon changes the grouped mass
by at most epsilon times the absolute mass of the fixed joint coefficient kernel. -/
private theorem jutila_grouped_mass_perturb (S : Finset ℕ) (c : ℕ → ℚ) (M V : ℕ) (u w : ℕ → ℝ)
    {ε : ℝ} (h : ∀ d ∈ Finset.Ioc 0 V, |u d - w d| ≤ ε) :
    jutilaGroupedMass S c M V u ≤
      jutilaGroupedMass S c M V w +
        ε *
          ∑ k ∈ Finset.Icc 1 M,
            ∑ i ∈ (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V) with
              (∏ p ∈ i.1.2, p).lcm i.2 = k,
              |((c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 : ℚ) : ℝ)| := by
  dsimp only [jutilaGroupedMass, jutilaGroupedCoeff]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  let J :=
    ((S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)).filter
      (fun i ↦ (∏ p ∈ i.1.2, p).lcm i.2 = k)
  let a (i : (Σ _ : ℕ, Finset ℕ) × ℕ) : ℝ := (c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 : ℚ)
  let A := ∑ i ∈ J, a i * u i.2
  let B := ∑ i ∈ J, a i * w i.2
  change |A| ≤ |B| + ε * ∑ i ∈ J, |a i|
  have ht := abs_add_le B (A - B)
  rw [add_sub_cancel] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  dsimp only [A, B]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [← mul_sub, abs_mul, mul_comm ε]
  exact
    mul_le_mul_of_nonneg_left (h _ (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2)
      (abs_nonneg _)

/-- The absolute mass in the interval rounding error factors into the cutoff weights
and an auxiliary modulus sum with one factor `1 + p` for each prime of the modulus. -/
private theorem jutila_rounding_mass_eq (S : Finset ℕ) (V : ℕ) (c : ℕ → ℚ) (w : ℕ → ℝ) :
    let I := (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V)
    let b (i : (Σ _ : ℕ, Finset ℕ) × ℕ) : ℝ := (c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 : ℚ) * w i.2
    (∑ i ∈ I, |b i|) =
      (∑ r ∈ S, |(c r : ℝ)| * ∏ p ∈ r.primeFactors, (1 + (p : ℝ))) *
        (∑ d ∈ Finset.Ioc 0 V, |w d|) := by
  intro I b
  simp only [I, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_sigma, b, Rat.cast_mul,
    abs_mul, ← Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_mul, Finset.prod_one_add]
  apply congrArg (fun x : ℝ ↦ x * ∑ d ∈ Finset.Ioc 0 V, |w d|)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  have habs (p : ℕ) : |(p : ℝ)| = (p : ℝ) := abs_of_nonneg (Nat.cast_nonneg p)
  simp only [jutilaCorrCoeff_one (Finset.mem_powerset.mp hA), Rat.cast_prod, Rat.cast_neg,
    Rat.cast_natCast, Finset.abs_prod, abs_neg, habs]

/-- For a squarefree modulus the normalized product in the rounding error is the sum
of reciprocal divisors. Complementary divisors convert the normalized divisor sum. -/
private theorem jutila_rounding_product_eq {r : ℕ} (hr : Squarefree r) :
    (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1 + (p : ℝ))) = ∑ d ∈ r.divisors, (d : ℝ)⁻¹ := by
  have hp : (∏ p ∈ r.primeFactors, (1 + (p : ℝ))) = ((∑ d ∈ r.divisors, d : ℕ) : ℝ) := by
    rw [Nat.sum_divisors hr.ne_zero, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hr (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add,
      Nat.cast_add, Nat.cast_one]
  rw [hp, Nat.cast_sum, Finset.mul_sum, ← Nat.sum_div_divisors r (fun d ↦ (d : ℝ)⁻¹)]
  apply Finset.sum_congr rfl
  intro d hd
  have h := Nat.mem_divisors.mp hd
  have hd0 := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div h.1 (Nat.cast_ne_zero.mpr hd0.ne'), inv_div, div_eq_mul_inv, mul_comm]

/-- The sum of reciprocal divisors over positive integers up to `R` is at most `2 * R`.
Reverse the divisor sum and bound the number of multiples by `R / d`. -/
private theorem jutila_sum_reciprocal_divisors_le (R : ℕ) :
    (∑ r ∈ Finset.Icc 1 R, ∑ d ∈ r.divisors, (d : ℝ)⁻¹) ≤ 2 * (R : ℝ) := by
  have hdiv (r : ℕ) (hr : r ∈ Finset.Icc 1 R) :
    r.divisors = (Finset.Icc 1 R).filter (fun d ↦ d ∣ r) := by
    have hr0 := (Finset.mem_Icc.mp hr).1
    ext d
    constructor
    · intro hd
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
              ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans (Finset.mem_Icc.mp hr).2⟩,
            (Nat.mem_divisors.mp hd).1⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, (show 0 < r from hr0).ne'⟩
  calc
    _ = ∑ d ∈ Finset.Icc 1 R, ∑ r ∈ (Finset.Icc 1 R).filter (fun r ↦ d ∣ r), (d : ℝ)⁻¹ := by
      simp_rw [Finset.sum_congr rfl
          (fun r hr ↦ congrArg (fun A : Finset ℕ ↦ ∑ d ∈ A, (d : ℝ)⁻¹) (hdiv r hr))]
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 R, (R : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [Arithmetic.sum_multiples_eq_quotient hd0, Finset.sum_const, Nat.card_Icc]
      simp only [add_tsub_cancel_right, nsmul_eq_mul]
      refine
        (mul_le_mul_of_nonneg_right Nat.cast_div_le (inv_nonneg.mpr (Nat.cast_nonneg d))).trans ?_
      rw [div_eq_mul_inv, mul_assoc, pow_two, mul_inv_rev]
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg R)
      have hset : Finset.Icc 1 R = Finset.Ioo 0 (R + 1) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_Ioo, Nat.lt_succ_iff, Nat.succ_le_iff]
      rw [hset]
      simpa only [Nat.cast_zero, zero_add, div_one] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (R + 1))

/-- The rounding mass factor for reciprocal auxiliary weights is at most twice the modulus
cutoff. The squarefree restriction permits expansion into reciprocal divisors. -/
private theorem jutila_reciprocal_mass_le {S : Finset ℕ} {R : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) :
    (∑ r ∈ S, |(((r : ℚ)⁻¹ : ℚ) : ℝ)| * ∏ p ∈ r.primeFactors, (1 + (p : ℝ))) ≤ 2 * (R : ℝ) := by
  refine
    Eq.trans_le ?_
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ (Finset.mem_filter.mp (hS hr)).1)
            (fun r _ _ ↦ Finset.sum_nonneg fun d _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d))).trans
        (jutila_sum_reciprocal_divisors_le R))
  apply Finset.sum_congr rfl
  intro r hr
  rw [Rat.cast_inv, Rat.cast_natCast, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r))]
  exact jutila_rounding_product_eq (Finset.mem_filter.mp (hS hr)).2

/-- Recover the absolute-mass rounding bound without grouping when no sharper
estimate for the signed coefficient fibers is available. -/
public theorem jutila_grouped_mass_le {S : Finset ℕ} {R V : ℕ}
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (w : ℕ → ℝ) :
    jutilaGroupedMass S (fun k ↦ (k : ℚ)⁻¹) (R * V) V w ≤
      2 * (R : ℝ) * ∑ d ∈ Finset.Ioc 0 V, |w d| := by
  dsimp only [jutilaGroupedMass, jutilaGroupedCoeff]
  refine (grouped_abs_mass_le _ _ _ _ (jutila_divisor_index_mem hS)).trans ?_
  rw [jutila_rounding_mass_eq S V (fun k ↦ (k : ℚ)⁻¹) w]
  exact
    mul_le_mul_of_nonneg_right (jutila_reciprocal_mass_le hS)
      (Finset.sum_nonneg fun d _ ↦ abs_nonneg (w d))

/-- Bound the separated-zero count with the joint arithmetic main term in totient-square form.
The signed gcd-totient coefficients retain the cancellation needed for the density exponent. -/
private theorem jutila_totient_count_of_mass {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) {A : ℝ} (hA : 0 ≤ A) {α δ T r : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hαγ : α ≤ 1 - δ) (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaBoxCutoffs q R Z A α δ T ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              ∀ (ξ : ℕ → ℚ),
                ξ 1 = 1 →
                  (∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) →
                    (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) ≤ A →
                      let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
                      let c (k : ℕ) : ℚ := (k : ℚ)⁻¹
                      let W :=
                        (∑ k ∈ Finset.Icc 1 (R * V),
                              (k.totient : ℝ) *
                                (∑ d ∈ Finset.Ioc 0 V,
                                    (ξ d : ℝ) *
                                      ∑ s ∈ S with Nat.lcm s d = Nat.lcm k d,
                                        (c s : ℝ) *
                                          (((-1 : ℝ) ^ s.primeFactors.card *
                                              ((s.gcd d).totient : ℝ)) /
                                            (d : ℝ))) ^
                                  2) *
                            (∑ n ∈ Finset.Ioc Z U, jutilaSmoothSq α Y n) +
                          (jutilaGroupedMass S c (R * V) V (fun d ↦ (ξ d : ℝ))) ^ 2 *
                            jutilaSmoothSq α Y (Z + 1)
                      ∀ (H : DirichletCharacter ℂ q → Finset ℝ)
                        (β : DirichletCharacter ℂ q → ℝ → ℝ),
                        (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                          (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                          (∀ χ,
                            ∀ t ∈ H χ,
                              χ.IsPrimitive ∧
                                χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                          r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                            2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) *
                              (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
                              W := by
  intro S m
  obtain ⟨Y, U, hcut, hY, hU, hcount⟩ :=
    jutila_separated_count_of_mass hq hR hV hZ hA hα hδ hαγ hT hr
  refine ⟨Y, U, hcut, hY, hU, ?_⟩
  intro ξ hξ hsmall hξA C c W H β hH hsep hz
  let a (n : ℕ) : ℂ :=
    (jutilaWeightSum S c n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ) *
      (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
  have hC : 0 ≤ C := by exact jutila_level_nonneg _ _ hT
  have hS : S ⊆ (Finset.Icc 1 R).filter Squarefree := by
    intro k hk
    obtain ⟨hupper, hpos, hsq, _⟩ := Finset.mem_filter.mp hk
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hupper)⟩, hsq⟩
  have hsq (k : ℕ) (hk : k ∈ S) : Squarefree k := (Finset.mem_filter.mp (hS hk)).2
  have hW : (∑ n ∈ Finset.Ioc Z U, ‖realWeightedCoeff a α n‖ ^ 2) ≤ W := by
    have h := jutila_joint_energy_totient_le hS c V ξ hU hα.le (zero_lt_one.trans_le hY)
    dsimp only at h
    refine h.trans ?_
    dsimp only [W]
    apply add_le_add
    · apply le_of_eq
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [jutila_totient_coeff_eq hsq (Finset.mem_Icc.mp hk).1 V c ξ]
    · simp only [jutilaGroupedMass, jutilaGroupedCoeff, Rat.cast_mul, le_refl]
  have he := jutila_sieve_energy_le (Z := Z) (U := U) (α := α) (γ := 1 - δ) (r := r) hC a
  have hcount := hcount ξ hξ hsmall hξA
  dsimp only at hcount he
  refine ((hcount H β hH hsep hz).trans he).trans ?_
  exact mul_le_mul_of_nonneg_left hW (jutila_box_factor_nonneg hC _ _ _)

/-- Specialize the common cutoffs to a fixed rational cutoff weight. -/
public theorem jutila_box_count_le_totient {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {α δ T r : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hαγ : α ≤ 1 - δ) (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
            let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
            let c (k : ℕ) : ℚ := (k : ℚ)⁻¹
            let W :=
              (∑ k ∈ Finset.Icc 1 (R * V),
                    (k.totient : ℝ) *
                      (∑ d ∈ Finset.Ioc 0 V,
                          (ξ d : ℝ) *
                            ∑ s ∈ S with Nat.lcm s d = Nat.lcm k d,
                              (c s : ℝ) *
                                (((-1 : ℝ) ^ s.primeFactors.card * ((s.gcd d).totient : ℝ)) /
                                  (d : ℝ))) ^
                        2) *
                  (∑ n ∈ Finset.Ioc Z U, jutilaSmoothSq α Y n) +
                (jutilaGroupedMass S c (R * V) V (fun d ↦ (ξ d : ℝ))) ^ 2 *
                  jutilaSmoothSq α Y (Z + 1)
            ∀ (H : DirichletCharacter ℂ q → Finset ℝ) (β : DirichletCharacter ℂ q → ℝ → ℝ),
              (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                (∀ χ,
                  ∀ t ∈ H χ,
                    χ.IsPrimitive ∧
                      χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                  2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) *
                    (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
                    W := by
  intro S m
  obtain ⟨Y, U, _, hY, hU, hcount⟩ :=
    jutila_totient_count_of_mass hq hR hV hZ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hα hδ hαγ hT
      hr
  exact ⟨Y, U, hY, hU, hcount ξ hξ hsmall le_rfl⟩

/-- Approximate the normalized Graham weight by rational coefficients within any positive
tolerance. Exact initial Möbius values preserve normalization and divisor cancellation.
The absolute mass bound controls the rounding term in the separated-zero estimate. -/
public theorem exists_rat_graham_weight {Z V : ℕ} (hZ : 1 ≤ Z) (hZV : Z < V) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℕ → ℚ,
      ξ 1 = 1 ∧
        (∀ n : ℕ, 1 < n → n ≤ Z → ∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, ξ d = 0) ∧
        (∀ d ∈ Finset.Ioc 0 V,
          |(ξ d : ℝ) - Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)| < ε) ∧
        (∑ d ∈ Finset.Ioc 0 V, |(ξ d : ℝ)|) ≤ (V : ℝ) * (1 + ε) := by
  let L := Real.log ((V : ℝ) / Z)
  let w (d : ℕ) := Arithmetic.grahamWeight Z V d / L
  have hL : 0 < L := Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hZ)).mpr (Nat.cast_lt.mpr hZV))
  have happrox (d : ℕ) : ∃ q : ℚ, |(q : ℝ) - w d| < ε := by
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn ((sub_lt_self (w d) hε).trans (lt_add_of_pos_right _ hε))
    exact ⟨q, abs_lt.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩⟩
  choose v hv using happrox
  let ξ (d : ℕ) : ℚ := if d ≤ Z then (ArithmeticFunction.moebius d : ℚ) else v d
  have hξ (d : ℕ) (hd : 0 < d) (hdZ : d ≤ Z) : (ξ d : ℝ) = w d := by
    simp only [ξ, hdZ, ite_true, Rat.cast_intCast, w, Arithmetic.grahamWeight_of_le hd hdZ hZV.le]
    change _ = _ * L / L
    rw [mul_div_cancel_right₀ _ hL.ne']
  have he (d : ℕ) (hd : d ∈ Finset.Ioc 0 V) : |(ξ d : ℝ) - w d| < ε := by
    by_cases hdZ : d ≤ Z
    · rw [hξ d (Finset.mem_Ioc.mp hd).1 hdZ, sub_self, abs_zero]
      exact hε
    · simpa only [ξ, hdZ, ite_false] using hv d
  refine ⟨ξ, ?_, ?_, he, ?_⟩
  · simp only [ξ, hZ, ite_true, ArithmeticFunction.moebius_apply_one, Int.cast_one]
  · intro n hn hnZ
    have hdZ (d : ℕ) (hd : d ∈ n.divisors) : d ≤ Z := (Nat.divisor_le hd).trans hnZ
    have hi : n.divisors ∩ Finset.Ioc 0 V = n.divisors :=
      Finset.inter_eq_left.mpr
        (fun d hd ↦ Finset.mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, (hdZ d hd).trans hZV.le⟩)
    rw [hi]
    apply (Rat.cast_injective (α := ℝ))
    rw [Rat.cast_sum, Rat.cast_zero]
    rw [Finset.sum_congr rfl (fun d hd ↦ hξ d (Nat.pos_of_mem_divisors hd) (hdZ d hd))]
    dsimp only [w]
    rw [← Finset.sum_div, Arithmetic.sum_grahamWeight_eq_zero hn hnZ hZV.le, zero_div]
  · calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 V, (1 + ε) := by
        apply Finset.sum_le_sum
        intro d hd
        have hw : |w d| ≤ 1 := by
          rw [show w d = Arithmetic.grahamWeight Z V d / L from rfl, abs_div, abs_of_pos hL,
            div_le_iff₀ hL, one_mul]
          exact
            Arithmetic.abs_grahamWeight_le hZ hZV.le (Finset.mem_Ioc.mp hd).1
              (Finset.mem_Ioc.mp hd).2
        have ht := abs_add_le ((ξ d : ℝ) - w d) (w d)
        rw [sub_add_cancel] at ht
        exact ht.trans ((add_le_add (he d hd).le hw).trans_eq (add_comm ε 1))
      _ = _ := by rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]

/-- The signed contribution of cutoff divisor `d` to totient index `k`, before multiplication
by the cutoff weight. The auxiliary moduli are restricted by their least common multiple. -/
public noncomputable def jutilaGcdKernel (S : Finset ℕ) (c : ℕ → ℚ) (k d : ℕ) : ℝ :=
  ∑ s ∈ S with Nat.lcm s d = Nat.lcm k d,
    (c s : ℝ) * (((-1 : ℝ) ^ s.primeFactors.card * ((s.gcd d).totient : ℝ)) / (d : ℝ))

/-- Dividing the least common multiple by the positive cutoff gives the part of the
auxiliary modulus left after dividing by its gcd with the cutoff. -/
private theorem jutila_lcm_div_eq (r : ℕ) {d : ℕ} (hd : 0 < d) : Nat.lcm r d / d = r / r.gcd d := by
  have hg := Nat.gcd_pos_of_pos_right r hd
  have he : Nat.lcm r d = (r / r.gcd d) * d := by
    apply Nat.mul_left_cancel hg
    rw [Nat.gcd_mul_lcm, ← Nat.mul_assoc, Nat.mul_comm (r.gcd d) (r / r.gcd d),
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rw [he, Nat.mul_div_cancel _ hd]

/-- Reindex the auxiliary modulus sum by the gcd with the cutoff divisor. For squarefree
moduli the other factor is fixed by the index and is coprime to the cutoff. -/
public theorem jutila_gcd_kernel_eq_divisor_sum {S : Finset ℕ} (hS : ∀ r ∈ S, Squarefree r)
    (c : ℕ → ℚ) (k : ℕ) {d : ℕ} (hd : 0 < d) :
    let a := k / k.gcd d
    jutilaGcdKernel S c k d =
      if a.Coprime d then
        ∑ g ∈ d.divisors with a * g ∈ S,
          (c (a * g) : ℝ) * (((-1 : ℝ) ^ (a * g).primeFactors.card * (g.totient : ℝ)) / (d : ℝ))
      else 0 := by
  intro a
  have hquot (r : ℕ) (hr : Nat.lcm r d = Nat.lcm k d) : r / r.gcd d = a := by
    rw [← jutila_lcm_div_eq r hd, hr, jutila_lcm_div_eq k hd]
  have hfactor (r : ℕ) (hr : Nat.lcm r d = Nat.lcm k d) : a * r.gcd d = r := by
    rw [← hquot r hr, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  by_cases ha : a.Coprime d
  · rw [ite_eq_left ha, jutilaGcdKernel]
    refine Finset.sum_bij (fun r _ ↦ r.gcd d) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrS, he⟩ := Finset.mem_filter.mp hr
      exact
        Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r d, hd.ne'⟩,
            (show a * r.gcd d ∈ S by rwa [hfactor r he])⟩
    · intro r hr s hs he
      rw [← hfactor r (Finset.mem_filter.mp hr).2, ← hfactor s (Finset.mem_filter.mp hs).2, he]
    · intro g hg
      obtain ⟨hgD, hgS⟩ := Finset.mem_filter.mp hg
      have hgd := (Nat.mem_divisors.mp hgD).1
      have hG : Nat.gcd (a * g) d = g := Nat.gcd_mul_of_coprime_of_dvd ha hgd
      have hQ : Nat.lcm (a * g) d / d = Nat.lcm k d / d := by
        rw [jutila_lcm_div_eq _ hd, jutila_lcm_div_eq _ hd, hG,
          Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors hgD)]
      have he : Nat.lcm (a * g) d = Nat.lcm k d := by
        have hh := congrArg (fun x : ℕ ↦ x * d) hQ
        rwa [Nat.div_mul_cancel (Nat.dvd_lcm_right _ d),
          Nat.div_mul_cancel (Nat.dvd_lcm_right _ d)] at hh
      exact ⟨a * g, Finset.mem_filter.mpr ⟨hgS, he⟩, hG⟩
    · intro r hr
      rw [hfactor r (Finset.mem_filter.mp hr).2]
  · rw [ite_eq_right ha, jutilaGcdKernel]
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hrS, he⟩ := Finset.mem_filter.mp hr
    exact (ha (hquot r he ▸ Nat.coprime_div_gcd_of_squarefree (hS r hrS))).elim

/-- For reciprocal auxiliary weights, the quotient factor can be taken outside the divisor
sum. Each surviving divisor contributes its signed normalized totient. -/
public theorem jutila_gcd_kernel_reciprocal {S : Finset ℕ} (hS : ∀ r ∈ S, Squarefree r) (k : ℕ)
    {d : ℕ} (hd : 0 < d) :
    let a := k / k.gcd d
    jutilaGcdKernel S (fun r ↦ (r : ℚ)⁻¹) k d =
      if a.Coprime d then
        ((-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * d)) *
          ∑ g ∈ d.divisors with a * g ∈ S,
            (-1 : ℝ) ^ g.primeFactors.card * ((g.totient : ℝ) / (g : ℝ))
      else 0 := by
  intro a
  rw [jutila_gcd_kernel_eq_divisor_sum hS _ k hd]
  by_cases ha : a.Coprime d
  · rw [ite_eq_left ha, ite_eq_left ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    have hag := ha.of_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hg).1)
    rw [hag.primeFactors_mul, Finset.card_union_of_disjoint hag.disjoint_primeFactors, pow_add]
    simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, div_eq_mul_inv,
      mul_inv_rev]
    have hA : k / k.gcd d = a := rfl
    rw [hA]
    ring
  · have ha' : ¬(k / k.gcd d).Coprime d := ha
    simp only [ha, ha', ite_false]

/-- The complete divisor sum of the signed normalized totient on a squarefree integer
is its reciprocal. Each prime contributes the local factor `1 - (p - 1) / p = 1 / p`. -/
private theorem jutila_full_divisor_sum {d : ℕ} (hd : Squarefree d) :
    (∑ g ∈ d.divisors, (-1 : ℝ) ^ g.primeFactors.card * ((g.totient : ℝ) / (g : ℝ))) =
      (d : ℝ)⁻¹ := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n ↦ (n.totient : ℝ) / (n : ℝ), by rw [Nat.cast_zero, div_zero]⟩
  have hf : f.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change (Nat.totient 1 : ℝ) / (1 : ℕ) = 1
      simp only [Nat.totient_one, Nat.cast_one, div_one]
    · intro m n hmn
      change
        ((m * n).totient : ℝ) / ((m * n : ℕ) : ℝ) =
          (m.totient : ℝ) / (m : ℝ) * ((n.totient : ℝ) / (n : ℝ))
      rw [Nat.totient_mul hmn, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
  have hsum := hf.prodPrimeFactors_one_sub f hd.ne_zero
  calc
    _ = ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℝ) * f g := by
      apply Finset.sum_congr rfl
      intro g hg
      have hgs := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hg) hd
      have hc : g.primeFactors.card = ArithmeticFunction.cardFactors g := by
        rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors,
          List.toFinset_card_of_nodup hgs.nodup_primeFactorsList]
      rw [hc, ArithmeticFunction.moebius_apply_of_squarefree hgs, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
      rfl
    _ = ∏ p ∈ d.primeFactors, (1 - f p) := hsum.symm
    _ = ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
      change 1 - ((p.totient : ℝ) / (p : ℝ)) = _
      rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one, sub_div, div_self hp₀,
        sub_sub_cancel, one_div]
    _ = _ := by
      rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

/-- If the cutoff is squarefree and every associated auxiliary modulus is available,
the reciprocal kernel is its quotient sign divided by `a * d²`. -/
public theorem jutila_kernel_of_full_divisors {S : Finset ℕ} (hS : ∀ s ∈ S, Squarefree s) (k : ℕ)
    {d : ℕ} (hd : Squarefree d) :
    let a := k / k.gcd d
    a.Coprime d →
      (∀ g ∈ d.divisors, a * g ∈ S) →
      jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d =
        (-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * (d : ℝ) ^ 2) := by
  intro a ha hall
  rw [jutila_gcd_kernel_reciprocal hS k (Nat.pos_of_ne_zero hd.ne_zero)]
  change
    (if a.Coprime d then
        ((-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * d)) *
          ∑ g ∈ d.divisors with a * g ∈ S,
            (-1 : ℝ) ^ g.primeFactors.card * ((g.totient : ℝ) / (g : ℝ))
      else 0) =
      _
  rw [ite_eq_left ha, Finset.filter_true_of_mem hall, jutila_full_divisor_sum hd]
  simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
  ring

/-- Evaluate the kernel in the Jutila box when the full product of the quotient and cutoff
lies within the auxiliary modulus bound and is coprime to the conductor. -/
public theorem jutila_box_kernel_of_full_divisors (q R k : ℕ) {d : ℕ} (hd : Squarefree d) :
    let a := k / k.gcd d
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    a.Coprime d →
      Squarefree a →
      a * d ≤ R →
      (a * d).Coprime q →
      jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d =
        (-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * (d : ℝ) ^ 2) := by
  intro a S ha hsa hR hq
  apply jutila_kernel_of_full_divisors (fun s hs ↦ (Finset.mem_filter.mp hs).2.2.1) k hd ha
  intro g hg
  have hdiv : a * g ∣ a * d := Nat.mul_dvd_mul_left a (Nat.dvd_of_mem_divisors hg)
  have hpos : 0 < a * g := Nat.mul_pos (Nat.pos_of_ne_zero hsa.ne_zero) (Nat.pos_of_mem_divisors hg)
  have hs := Squarefree.squarefree_of_dvd hdiv ((Nat.squarefree_mul ha).mpr ⟨hsa, hd⟩)
  have hle :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((Nat.squarefree_mul ha).mpr ⟨hsa, hd⟩).ne_zero) hdiv).trans
      hR
  exact
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpos, hs, hq.of_dvd_left hdiv⟩

/-- For a squarefree cutoff, removing its gcd with the conductor leaves precisely the
divisors of the cutoff that are coprime to the conductor. -/
private theorem jutila_dvd_coprime_iff {d q g : ℕ} (hd : Squarefree d) :
    g ∣ d ∧ g.Coprime q ↔ g ∣ d / d.gcd q := by
  have hsplit : d / d.gcd q * d.gcd q = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d q)
  constructor
  · rintro ⟨hgd, hgq⟩
    have hg := hgq.of_dvd_right (Nat.gcd_dvd_right d q)
    exact hg.dvd_of_dvd_mul_right (hsplit.symm ▸ hgd)
  · intro hg
    exact
      ⟨hg.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d q)),
        (Nat.coprime_div_gcd_of_squarefree hd).of_dvd_left hg⟩

/-- In the conductor-restricted box, remove the conductor primes from the cutoff divisor.
With admissible quotient `a`, the remaining divisors are truncated only at `R / a`. -/
public theorem jutila_box_kernel_truncated (q R k : ℕ) {d : ℕ} (hd : Squarefree d) :
    let a := k / k.gcd d
    let b := d / d.gcd q
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    a.Coprime d →
      Squarefree a →
      a.Coprime q →
      jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d =
        ((-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * d)) *
          ∑ g ∈ b.divisors with g ≤ R / a,
            (-1 : ℝ) ^ g.primeFactors.card * ((g.totient : ℝ) / (g : ℝ)) := by
  intro a b S ha hsa haq
  have hd₀ := Nat.pos_of_ne_zero hd.ne_zero
  have ha₀ := Nat.pos_of_ne_zero hsa.ne_zero
  have hbD : b ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d q)
  have hb₀ := (Squarefree.squarefree_of_dvd hbD hd).ne_zero
  have hS (s : ℕ) (hs : s ∈ S) : Squarefree s := (Finset.mem_filter.mp hs).2.2.1
  rw [jutila_gcd_kernel_reciprocal hS k hd₀]
  change (if a.Coprime d then _ else 0) = _
  rw [ite_eq_left ha]
  have hfilter : (d.divisors.filter fun g ↦ a * g ∈ S) = b.divisors.filter (fun g ↦ g ≤ R / a) := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hgd, _⟩, hgS⟩
      obtain ⟨hle, _, _, hgq⟩ := Finset.mem_filter.mp hgS
      have hgb := (jutila_dvd_coprime_iff hd).mp ⟨hgd, hgq.of_dvd_left (Nat.dvd_mul_left g a)⟩
      exact
        ⟨⟨hgb, hb₀⟩,
          (Nat.le_div_iff_mul_le ha₀).mpr
            (mul_comm a g ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hle))⟩
    · rintro ⟨⟨hgb, _⟩, hle⟩
      obtain ⟨hgd, hgq⟩ := (jutila_dvd_coprime_iff hd).mpr hgb
      have hgs := Squarefree.squarefree_of_dvd hgd hd
      have hag := ha.of_dvd_right hgd
      have hR := (Nat.le_div_iff_mul_le ha₀).mp hle
      exact
        ⟨⟨hgd, hd.ne_zero⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mul_comm g a ▸ hR)),
              Nat.mul_pos ha₀ (Nat.pos_of_ne_zero hgs.ne_zero),
              (Nat.squarefree_mul hag).mpr ⟨hsa, hgs⟩, haq.mul_left hgq⟩⟩
  rw [hfilter]

/-- The truncated signed divisor sum differs from the reciprocal by the complementary
divisor tail. Each omitted divisor has absolute contribution at most one. -/
private theorem jutila_divisor_tail_le {b : ℕ} (hb : Squarefree b) (M : ℕ) :
    |(∑ g ∈ b.divisors with g ≤ M, (-1 : ℝ) ^ g.primeFactors.card * ((g.totient : ℝ) / (g : ℝ))) -
          (b : ℝ)⁻¹| ≤
      ((b.divisors.filter (fun g ↦ M < g)).card : ℝ) := by
  let f (g : ℕ) := (-1 : ℝ) ^ g.primeFactors.card * ((g.totient : ℝ) / (g : ℝ))
  change |(∑ g ∈ b.divisors with g ≤ M, f g) - (b : ℝ)⁻¹| ≤ _
  have hp := Finset.sum_filter_add_sum_filter_not b.divisors (fun g ↦ g ≤ M) f
  simp only [not_le] at hp
  have hf : (∑ g ∈ b.divisors, f g) = (b : ℝ)⁻¹ := jutila_full_divisor_sum hb
  rw [hf] at hp
  rw [← hp, sub_add_cancel_left, abs_neg]
  calc
    _ ≤ ∑ g ∈ b.divisors with M < g, |f g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ b.divisors with M < g, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro g hg
      have hg₀ : (0 : ℝ) < g :=
        Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1)
      simp only [f, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact (div_le_iff₀ hg₀).mpr (by simpa only [one_mul] using Nat.cast_le.mpr (Nat.totient_le g))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Complementary divisors inject the omitted tail into the positive integers up to
`b / (M + 1)`, giving a numerical bound with no divisor count. -/
private theorem jutila_divisor_tail_card_le {b : ℕ} (hb : 0 < b) (M : ℕ) :
    (b.divisors.filter (fun g ↦ M < g)).card ≤ b / (M + 1) := by
  have hcard : (Finset.Icc 1 (b / (M + 1))).card = b / (M + 1) := by
    rw [Nat.card_Icc, add_tsub_cancel_right]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun g ↦ b / g)
  · intro g hg
    obtain ⟨hgD, hgM⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
    exact
      Finset.mem_coe.mpr
        (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.divisor_le hgD) (Nat.pos_of_mem_divisors hgD),
            Nat.div_le_div_left (Nat.succ_le_of_lt hgM) (Nat.succ_pos _)⟩)
  · intro g hg j hj he
    exact
      (Nat.div_eq_iff_eq_of_dvd_dvd hb.ne'
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).1)
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1)).mp
        he

/-- The signed truncated divisor sum has absolute error at most the number of possible
complementary divisors in its omitted tail. -/
public theorem jutila_divisor_tail_error_le {b : ℕ} (hb : Squarefree b) (M : ℕ) :
    |(∑ g ∈ b.divisors with g ≤ M, (-1 : ℝ) ^ g.primeFactors.card * ((g.totient : ℝ) / (g : ℝ))) -
          (b : ℝ)⁻¹| ≤
      ((b / (M + 1) : ℕ) : ℝ) :=
  (jutila_divisor_tail_le hb M).trans
    (Nat.cast_le.mpr (jutila_divisor_tail_card_le (Nat.pos_of_ne_zero hb.ne_zero) M))

/-- In the Jutila box the reciprocal kernel equals its conductor-adjusted complete value
up to the contribution of divisors above the auxiliary cutoff. -/
public theorem jutila_box_kernel_error_le (q R k : ℕ) {d : ℕ} (hd : Squarefree d) :
    let a := k / k.gcd d
    let b := d / d.gcd q
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    a.Coprime d →
      Squarefree a →
      a.Coprime q →
      |jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d -
            ((-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * d)) * (b : ℝ)⁻¹| ≤
        (((b.divisors.filter (fun g ↦ R / a < g)).card : ℕ) : ℝ) / ((a : ℝ) * d) := by
  intro a b S ha hsa haq
  rw [jutila_box_kernel_truncated q R k hd ha hsa haq, ← mul_sub, abs_mul]
  have hb : Squarefree b :=
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d q)) hd
  simp only [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [one_div_mul_eq_div]
  exact
    div_le_div_of_nonneg_right (jutila_divisor_tail_le hb (R / a))
      (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg d))

/-- The complete conductor-adjusted kernel, before truncation at the auxiliary modulus bound.
It is supported on quotients that can occur in squarefree, conductor-coprime auxiliary moduli. -/
public noncomputable def jutilaCompleteKernel (q k d : ℕ) : ℝ :=
  let a := k / k.gcd d
  let b := d / d.gcd q
  if a.Coprime d ∧ Squarefree a ∧ a.Coprime q then
    ((-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * d)) * (b : ℝ)⁻¹
  else 0

/-- The kernel error is bounded by the number of missing divisors divided by
the index-cutoff least common multiple. This can improve the reciprocal cutoff
bound even when the index and conductor are coprime. -/
public theorem jutila_kernel_truncation_divisors_le (q R k : ℕ) {d : ℕ} (hd : Squarefree d) :
    let a := k / k.gcd d
    let b := d / d.gcd q
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    |jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d - jutilaCompleteKernel q k d| ≤
      (((b.divisors.filter (fun g ↦ R / a < g)).card : ℕ) : ℝ) / ((a : ℝ) * d) := by
  intro a b S
  have hd₀ := Nat.pos_of_ne_zero hd.ne_zero
  have hS (s : ℕ) (hs : s ∈ S) : Squarefree s := (Finset.mem_filter.mp hs).2.2.1
  by_cases ha : a.Coprime d ∧ Squarefree a ∧ a.Coprime q
  · change
      |jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d -
            (if a.Coprime d ∧ Squarefree a ∧ a.Coprime q then _ else 0)| ≤
        _
    rw [ite_eq_left ha]
    exact jutila_box_kernel_error_le q R k hd ha.1 ha.2.1 ha.2.2
  · have hz : jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d = 0 := by
      rw [jutila_gcd_kernel_eq_divisor_sum hS _ k hd₀]
      change (if a.Coprime d then _ else 0) = 0
      by_cases had : a.Coprime d
      · rw [ite_eq_left had]
        apply Finset.sum_eq_zero
        intro g hg
        have hgS := (Finset.mem_filter.mp hg).2
        have hdiv : a ∣ a * g := Nat.dvd_mul_right a g
        exact
          (ha
              ⟨had, Squarefree.squarefree_of_dvd hdiv (hS _ hgS),
                (Finset.mem_filter.mp hgS).2.2.2.of_dvd_left hdiv⟩).elim
      · exact ite_eq_right had
    change
      |jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d -
            (if a.Coprime d ∧ Squarefree a ∧ a.Coprime q then _ else 0)| ≤
        _
    rw [hz, ite_eq_right ha, sub_self, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- On squarefree cutoffs the truncation error vanishes when the full divisor range fits.
Outside that range the error retains the reciprocal common factor of the cutoff and conductor. -/
public theorem jutila_kernel_truncation_gcd_le (q R k : ℕ) {d : ℕ} (hR : 0 < R)
    (hd : Squarefree d) :
    let a := k / k.gcd d
    let b := d / d.gcd q
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    |jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d - jutilaCompleteKernel q k d| ≤
      if R < a * b then ((R : ℝ) * (d.gcd q : ℝ))⁻¹ else 0 := by
  intro a b S
  have he := jutila_kernel_truncation_divisors_le q R k hd
  have hcard : _ ≤ (((b / (R / a + 1) : ℕ) : ℝ) / ((a : ℝ) * d)) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr
        (jutila_divisor_tail_card_le
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) (Nat.gcd_dvd_left d q))
            (Nat.gcd_pos_of_pos_left q (Nat.pos_of_ne_zero hd.ne_zero)))
          (R / a)))
      (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg d))
  refine (he.trans hcard).trans ?_
  by_cases hcut : R < a * b
  · rw [ite_eq_left hcut]
    have ha₀ : 0 < a :=
      Nat.pos_of_ne_zero
        (fun ha ↦ by
          rw [ha, zero_mul] at hcut
          exact (Nat.not_lt_zero _ hcut).elim)
    have hd₀ := Nat.pos_of_ne_zero hd.ne_zero
    have hden : (0 : ℝ) < (a : ℝ) * d := mul_pos (Nat.cast_pos.mpr ha₀) (Nat.cast_pos.mpr hd₀)
    have hq : (R : ℝ) < (a : ℝ) * ((R / a + 1 : ℕ) : ℝ) := by
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (R / a)) ha₀)
    have hbg : (b : ℝ) * (d.gcd q : ℝ) = (d : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left d q))
    have hRg : (0 : ℝ) < (R : ℝ) * (d.gcd q : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hR) (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left q hd₀))
    apply (div_le_iff₀ hden).mpr
    refine Nat.cast_div_le.trans ?_
    have hM : (0 : ℝ) < ((R / a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    apply (div_le_iff₀ hM).mpr
    have hmain := mul_le_mul_of_nonneg_right hq.le (Nat.cast_nonneg (α := ℝ) d)
    rw [mul_assoc]
    apply (le_inv_mul_iff₀ hRg).mpr
    calc
      _ = (R : ℝ) * ((b : ℝ) * (d.gcd q : ℝ)) := by rw [mul_comm (b : ℝ), mul_assoc]
      _ ≤ _ := by
        rw [hbg]; exact hmain.trans_eq (by ring)
  · rw [ite_eq_right hcut]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha, Nat.cast_zero, zero_mul, div_zero]
    · have hb : b ≤ R / a :=
        (Nat.le_div_iff_mul_le ha).mpr
          (by
            rw [Nat.mul_comm]; exact Nat.le_of_not_gt hcut)
      rw [Nat.div_eq_of_lt (Nat.lt_succ_of_le hb), Nat.cast_zero, zero_div]

/-- Dropping the common factor gives a conductor-independent truncation bound of `1/R`. -/
public theorem jutila_kernel_truncation_le (q R k : ℕ) {d : ℕ} (hR : 0 < R) (hd : Squarefree d) :
    let a := k / k.gcd d
    let b := d / d.gcd q
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    |jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d - jutilaCompleteKernel q k d| ≤
      if R < a * b then (R : ℝ)⁻¹ else 0 := by
  intro a b S
  refine (jutila_kernel_truncation_gcd_le q R k hR hd).trans ?_
  split
  · apply inv_anti₀ (Nat.cast_pos.mpr hR)
    exact
      le_mul_of_one_le_right (Nat.cast_nonneg R)
        (Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left q (Nat.pos_of_ne_zero hd.ne_zero)))
  · exact le_rfl

/-- Sum the missing-divisor bound across a row with arbitrary real cutoff weights.
Only squarefree cutoff indices are needed when the weights vanish elsewhere. -/
public theorem jutila_row_truncation_divisors_le (q R k V : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d, ¬Squarefree d → w d = 0) :
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    |(∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d) -
          ∑ d ∈ Finset.Ioc 0 V, w d * jutilaCompleteKernel q k d| ≤
      ∑ d ∈ (Finset.Ioc 0 V).filter Squarefree,
        let a := k / k.gcd d
        let b := d / d.gcd q
        |w d| * (((b.divisors.filter (fun g ↦ R / a < g)).card : ℕ) : ℝ) / ((a : ℝ) * d) := by
  intro S
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  by_cases hd : Squarefree d
  · rw [ite_eq_left hd, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (jutila_kernel_truncation_divisors_le q R k hd) (abs_nonneg _)
  · rw [ite_eq_right hd, hw d hd, abs_zero, zero_mul]

/-- Expand a cutoff row with reciprocal least-common-multiple weights into
positive sums over multiples of the divisors of the row index. -/
public theorem jutila_recip_lcm_row (k V : ℕ) (hk : 0 < k) (f : ℕ → ℝ) :
    (∑ d ∈ Finset.Ioc 0 V, f d / (k.lcm d : ℝ)) =
      (k : ℝ)⁻¹ *
        ∑ e ∈ k.divisors, (e.totient : ℝ) * ∑ d ∈ Finset.Ioc 0 V with e ∣ d, f d / (d : ℝ) := by
  have hterm (d : ℕ) (hd : 0 < d) :
    f d / (k.lcm d : ℝ) = (k : ℝ)⁻¹ * ∑ e ∈ k.divisors with e ∣ d, (e.totient : ℝ) * (f d / d) := by
    have hf : (k.divisors.filter fun e ↦ e ∣ d) = k.divisors.filter (fun e ↦ e ∣ k.gcd d) := by
      apply Finset.filter_congr
      intro e he
      exact
        ⟨fun h ↦ Nat.dvd_gcd (Nat.dvd_of_mem_divisors he) h, fun h ↦
          h.trans (Nat.gcd_dvd_right k d)⟩
    rw [hf, Nat.divisors_filter_dvd_of_dvd hk.ne' (Nat.gcd_dvd_left k d), ← Finset.sum_mul, ←
      Nat.cast_sum, Nat.sum_totient]
    have hL : (k.gcd d : ℝ) * (k.lcm d : ℝ) = (k : ℝ) * (d : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm k d
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hLR : (0 : ℝ) < k.lcm d := Nat.cast_pos.mpr (Nat.lcm_pos hk hd)
    apply (div_eq_iff hLR.ne').mpr
    have he : (k : ℝ)⁻¹ * (d : ℝ)⁻¹ * ((k.gcd d : ℝ) * (k.lcm d : ℝ)) = 1 := by
      rw [hL]
      calc
        _ = ((k : ℝ)⁻¹ * k) * ((d : ℝ)⁻¹ * d) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel₀ hkR.ne', inv_mul_cancel₀ hdR.ne', one_mul]
    rw [div_eq_mul_inv]
    symm
    calc
      _ = f d * ((k : ℝ)⁻¹ * (d : ℝ)⁻¹ * ((k.gcd d : ℝ) * (k.lcm d : ℝ))) := by ring
      _ = _ := by rw [he, mul_one]
  calc
    _ =
        ∑ d ∈ Finset.Ioc 0 V,
          (k : ℝ)⁻¹ * ∑ e ∈ k.divisors with e ∣ d, (e.totient : ℝ) * (f d / d) :=
      Finset.sum_congr rfl fun d hd ↦ hterm d (Finset.mem_Ioc.mp hd).1
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      exact Finset.sum_comm

/-- Expand the divisor count and sum over complementary factors to bound the
reciprocal-weighted divisor count by a squared harmonic sum. -/
private theorem sum_divisor_count_inv_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ)) ≤
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ^ 2 := by
  let S := Finset.Icc 1 N
  let H := ∑ n ∈ S, (n : ℝ)⁻¹
  have hD (n : ℕ) (hn : n ∈ S) : n.divisors = S.filter (fun d ↦ d ∣ n) := by
    obtain ⟨hn₀, hnN⟩ := Finset.mem_Icc.mp hn
    ext d
    constructor
    · intro hd
      have hdn := Nat.dvd_of_mem_divisors hd
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn₀ hdn).trans hnN⟩, hdn⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, Nat.ne_of_gt (show 0 < n from hn₀)⟩
  calc
    _ = ∑ n ∈ S, ∑ d ∈ S with d ∣ n, (n : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← hD n hn, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = ∑ d ∈ S, ∑ n ∈ S with d ∣ n, (n : ℝ)⁻¹ := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ d ∈ S, (d : ℝ)⁻¹ * H := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Arithmetic.sum_multiples_eq_quotient (Finset.mem_Icc.mp hd).1, Finset.mul_sum]
      simp only [Nat.cast_mul, mul_inv_rev, mul_comm (d : ℝ)⁻¹]
      exact
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
          (fun _ _ _ ↦
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    _ = _ := by rw [← Finset.sum_mul, pow_two]

/-- Squarefree multiples split into coprime factors. Their reciprocal-weighted
divisor counts are bounded by the local divisor count times a harmonic square. -/
private theorem squarefree_multiple_divisor_le {e : ℕ} (he : 0 < e) (V : ℕ) :
    (∑ d ∈ Finset.Ioc 0 V with e ∣ d, if Squarefree d then (d.divisors.card : ℝ) / (d : ℝ) else 0) ≤
      ((e.divisors.card : ℝ) / (e : ℝ)) * (∑ d ∈ Finset.Icc 1 V, (d : ℝ)⁻¹) ^ 2 := by
  have hI : Finset.Ioc 0 V = Finset.Icc 1 V := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]
  have hn : 0 ≤ (e.divisors.card : ℝ) / (e : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hI, Arithmetic.sum_multiples_eq_quotient he]
  calc
    _ ≤
        ∑ m ∈ Finset.Icc 1 (V / e),
          ((e.divisors.card : ℝ) / (e : ℝ)) * ((m.divisors.card : ℝ) / (m : ℝ)) :=
      by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hs : Squarefree (e * m)
      · rw [ite_eq_left hs, (Nat.coprime_of_squarefree_mul hs).card_divisors_mul, Nat.cast_mul,
          Nat.cast_mul, div_mul_div_comm]
      · rw [ite_eq_right hs]
        exact mul_nonneg hn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (LE.le.trans ?_ (sum_divisor_count_inv_le V)) hn
      exact
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self V e))
          (fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- At a squarefree index, the convolution power of zeta assigns one of the
available factors to each prime. -/
private theorem zeta_power_squarefree {k : ℕ} (hk : Squarefree k) (j : ℕ) :
    (ArithmeticFunction.zeta ^ j) k = j ^ k.primeFactors.card := by
  have hp (p : ℕ) (hp : p.Prime) (j : ℕ) : (ArithmeticFunction.zeta ^ j) p = j := by
    induction j with
    | zero => simp only [pow_zero, ArithmeticFunction.one_apply_ne hp.ne_one]
    | succ j ih =>
      rw [pow_succ', ArithmeticFunction.zeta_mul_apply, hp.divisors,
        Finset.sum_insert (fun h ↦ hp.ne_one (Finset.mem_singleton.mp h).symm),
        Finset.sum_singleton, ih, (ArithmeticFunction.isMultiplicative_zeta.pow (k := j)).map_one,
        Nat.add_comm]
  have hm := ArithmeticFunction.isMultiplicative_zeta.pow (k := j)
  rw [← hm.prod_primeFactors hk]
  exact
    (Finset.prod_congr rfl fun p hp' ↦ hp p (Nat.prime_of_mem_primeFactors hp') j).trans
      (Finset.prod_const j)

/-- Each convolution with zeta costs one harmonic factor on a reciprocal-weighted
initial segment. Expanding by divisors and passing to complementary factors proves the bound. -/
private theorem zeta_power_harmonic_le (N j : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 N, (((ArithmeticFunction.zeta ^ j) n : ℕ) : ℝ) / (n : ℝ)) ≤
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ^ j := by
  let S := Finset.Icc 1 N
  let H := ∑ n ∈ S, (n : ℝ)⁻¹
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_of_lt hN⟩
    simp only [ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div,
      zero_div, Finset.sum_ite_eq', h1, ite_true, div_one, le_rfl]
  | succ j ih =>
    let f (n : ℕ) : ℝ := ((ArithmeticFunction.zeta ^ j) n : ℝ)
    have hD (n : ℕ) (hn : n ∈ S) : n.divisors = S.filter (fun d ↦ d ∣ n) := by
      obtain ⟨hn₀, hnN⟩ := Finset.mem_Icc.mp hn
      ext d
      constructor
      · intro hd
        have hdn := Nat.dvd_of_mem_divisors hd
        exact
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn₀ hdn).trans hnN⟩,
              hdn⟩
      · intro hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, Nat.ne_of_gt (show 0 < n from hn₀)⟩
    calc
      _ = ∑ n ∈ S, ∑ d ∈ S with d ∣ n, f d / (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [pow_succ', ArithmeticFunction.zeta_mul_apply, hD n hn, Nat.cast_sum, Finset.sum_div]
      _ = ∑ d ∈ S, ∑ n ∈ S with d ∣ n, f d / (n : ℝ) := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ d ∈ S, (f d / (d : ℝ)) * H := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Arithmetic.sum_multiples_eq_quotient (Finset.mem_Icc.mp hd).1, Finset.mul_sum]
        have he (m : ℕ) : f d / ((d * m : ℕ) : ℝ) = (f d / (d : ℝ)) * (m : ℝ)⁻¹ := by
          rw [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
          ring
        simp only [he]
        exact
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
            (f := fun m : ℕ ↦ (f d / (d : ℝ)) * (m : ℝ)⁻¹)
            (fun m _ _ ↦
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d))
                (inv_nonneg.mpr (Nat.cast_nonneg m)))
      _ ≤ _ := by
        rw [← Finset.sum_mul, pow_succ]
        exact
          mul_le_mul_of_nonneg_right ih
            (Finset.sum_nonneg fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))

/-- A squarefree prime-factor weight has a harmonic-power bound with no
dependence on the distribution of the prime factors in the cutoff interval. -/
public theorem squarefree_factor_power_inv_le (N j : ℕ) (hN : 0 < N) :
    (∑ k ∈ (Finset.Icc 1 N).filter Squarefree, (j : ℝ) ^ k.primeFactors.card / (k : ℝ)) ≤
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ^ j := by
  calc
    _ =
        ∑ k ∈ (Finset.Icc 1 N).filter Squarefree,
          (((ArithmeticFunction.zeta ^ j) k : ℕ) : ℝ) / (k : ℝ) :=
      by
      apply Finset.sum_congr rfl
      intro k hk
      rw [zeta_power_squarefree (Finset.mem_filter.mp hk).2, Nat.cast_pow]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (((ArithmeticFunction.zeta ^ j) k : ℕ) : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ _ := zeta_power_harmonic_le N j hN

/-- On a squarefree row, the totient-weighted divisor coefficient is bounded
by the third zeta convolution power. -/
public theorem jutila_row_divisor_factor_le {k : ℕ} (hk : Squarefree k) :
    (∑ e ∈ k.divisors, (e.totient : ℝ) * ((e.divisors.card : ℝ) / (e : ℝ))) ≤
      (3 : ℝ) ^ k.primeFactors.card := by
  have htwo (e : ℕ) : (ArithmeticFunction.zeta ^ 2) e = e.divisors.card := by
    rw [pow_two, ArithmeticFunction.zeta_mul_apply]
    calc
      _ = ∑ _d ∈ e.divisors, 1 := by
        exact
          Finset.sum_congr rfl fun d hd ↦
            ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  calc
    _ ≤ ∑ e ∈ k.divisors, (e.divisors.card : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      have he₀ : 0 < (e : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors he)
      rw [← mul_div_assoc]
      apply (div_le_iff₀ he₀).mpr
      rw [mul_comm ((e.divisors.card : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le e)) (Nat.cast_nonneg _)
    _ = (((ArithmeticFunction.zeta ^ 3) k : ℕ) : ℝ) := by
      rw [pow_succ' _ 2, ArithmeticFunction.zeta_mul_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ congrArg (fun n : ℕ ↦ (n : ℝ)) (htwo e).symm
    _ = _ := by rw [zeta_power_squarefree hk, Nat.cast_pow, Nat.cast_ofNat]

/-- The squared row divisor coefficients cost the ninth power of the harmonic
sum. Squaring the third zeta factor replaces its prime value by nine. -/
public theorem jutila_row_divisor_square_le {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ (Finset.Icc 1 N).filter Squarefree,
        (∑ e ∈ k.divisors, (e.totient : ℝ) * ((e.divisors.card : ℝ) / (e : ℝ))) ^ 2 / (k : ℝ)) ≤
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ^ 9 := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (squarefree_factor_power_inv_le N 9 hN)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  have h₀ : 0 ≤ ∑ e ∈ k.divisors, (e.totient : ℝ) * ((e.divisors.card : ℝ) / (e : ℝ)) :=
    Finset.sum_nonneg fun e _ ↦
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc
    _ ≤ ((3 : ℝ) ^ k.primeFactors.card) ^ 2 :=
      pow_le_pow_left₀ h₀ (jutila_row_divisor_factor_le (Finset.mem_filter.mp hk).2) 2
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num only [Nat.cast_ofNat]

/-- Majorize the full row error by a harmonic square times a row divisor sum
after expanding the reciprocal least common multiple. -/
public theorem jutila_row_truncation_harmonic_le (q R k V : ℕ) (hk : 0 < k) (w : ℕ → ℝ)
    (hunit : ∀ d ∈ Finset.Ioc 0 V, |w d| ≤ 1) (hw : ∀ d, ¬Squarefree d → w d = 0) :
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    |(∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d) -
          ∑ d ∈ Finset.Ioc 0 V, w d * jutilaCompleteKernel q k d| ≤
      (k : ℝ)⁻¹ *
        ((∑ e ∈ k.divisors, (e.totient : ℝ) * ((e.divisors.card : ℝ) / (e : ℝ))) *
          (∑ d ∈ Finset.Icc 1 V, (d : ℝ)⁻¹) ^ 2) := by
  intro S
  let f (d : ℕ) : ℝ := if Squarefree d then (d.divisors.card : ℝ) else 0
  refine (jutila_row_truncation_divisors_le q R k V w hw).trans ?_
  calc
    _ ≤ ∑ d ∈ (Finset.Ioc 0 V).filter Squarefree, (d.divisors.card : ℝ) / (k.lcm d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdV, _⟩ := Finset.mem_filter.mp hd
      let a := k / k.gcd d
      let b := d / d.gcd q
      have hdl : k.lcm d = a * d := by
        dsimp only [a]
        rw [← jutila_lcm_div_eq k (Finset.mem_Ioc.mp hdV).1,
          Nat.div_mul_cancel (Nat.dvd_lcm_right k d)]
      have hsub : b.divisors ⊆ d.divisors := by
        intro g hg
        exact
          Nat.mem_divisors.mpr
            ⟨(Nat.dvd_of_mem_divisors hg).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d q)),
              (Finset.mem_Ioc.mp hdV).1.ne'⟩
      have hc := Finset.card_le_card ((Finset.filter_subset (fun g ↦ R / a < g) _).trans hsub)
      change |w d| * (((b.divisors.filter (fun g ↦ R / a < g)).card : ℕ) : ℝ) / ((a : ℝ) * d) ≤ _
      rw [hdl, Nat.cast_mul]
      apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg d))
      simpa only [one_mul] using
        mul_le_mul (hunit d hdV) (Nat.cast_le.mpr hc) (Nat.cast_nonneg _) zero_le_one
    _ = ∑ d ∈ Finset.Ioc 0 V, f d / (k.lcm d : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun d _ ↦ by simp only [f, ite_div, zero_div]
    _ ≤ _ := by
      rw [jutila_recip_lcm_row _ _ hk, Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg k))
      apply Finset.sum_le_sum
      intro e he
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg e.totient)
      simpa only [f, ite_div, zero_div] using
        squarefree_multiple_divisor_le (Nat.pos_of_mem_divisors he) V

/-- Sum the squared row truncation errors over squarefree indices. The cutoff
harmonic factor has degree four and the row-index harmonic factor has degree nine. -/
public theorem jutila_row_truncation_square_le (q R V N : ℕ) (hN : 0 < N) (w : ℕ → ℝ)
    (hunit : ∀ d ∈ Finset.Ioc 0 V, |w d| ≤ 1) (hw : ∀ d, ¬Squarefree d → w d = 0) :
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    (∑ k ∈ (Finset.Icc 1 N).filter Squarefree,
        (k.totient : ℝ) *
          ((∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d) -
              ∑ d ∈ Finset.Ioc 0 V, w d * jutilaCompleteKernel q k d) ^
            2) ≤
      (∑ d ∈ Finset.Icc 1 V, (d : ℝ)⁻¹) ^ 4 * (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ^ 9 := by
  intro S
  let H := ∑ d ∈ Finset.Icc 1 V, (d : ℝ)⁻¹
  let a (k : ℕ) := ∑ e ∈ k.divisors, (e.totient : ℝ) * ((e.divisors.card : ℝ) / (e : ℝ))
  calc
    _ ≤ ∑ k ∈ (Finset.Icc 1 N).filter Squarefree, H ^ 4 * (a k ^ 2 / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk₀
      have he := jutila_row_truncation_harmonic_le q R k V hk₀ w hunit hw
      rw [← sq_abs]
      calc
        _ ≤ (k : ℝ) * ((k : ℝ)⁻¹ * (a k * H ^ 2)) ^ 2 :=
          mul_le_mul (Nat.cast_le.mpr (Nat.totient_le k)) (pow_le_pow_left₀ (abs_nonneg _) he 2)
            (sq_nonneg _) hkR.le
        _ = _ := by
          rw [div_eq_mul_inv]
          calc
            _ = ((k : ℝ) * (k : ℝ)⁻¹) * (H ^ 4 * (a k ^ 2 * (k : ℝ)⁻¹)) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hkR.ne', one_mul]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact
        mul_le_mul_of_nonneg_left (jutila_row_divisor_square_le hN)
          (pow_nonneg (Finset.sum_nonneg fun d _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d)) _)

/-- The conductor condition for the quotient of a squarefree index is equivalent to
the cutoff containing the whole common factor of the index and the conductor. -/
private theorem jutila_index_quot_coprime_iff {k d q : ℕ} (hk : Squarefree k) :
    (k / k.gcd d).Coprime q ↔ k.gcd q ∣ d := by
  let a := k / k.gcd d
  have ha : a * k.gcd d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k d)
  constructor
  · intro hac
    have he := hac.gcd_mul_left_cancel (k.gcd d)
    rw [ha] at he
    exact he ▸ (Nat.gcd_dvd_left (k.gcd d) q).trans (Nat.gcd_dvd_right k d)
  · intro hd
    have had : a ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k d)
    have he : a.gcd q ∣ k.gcd q :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left a q).trans had) (Nat.gcd_dvd_right a q)
    exact
      Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_one_of_dvd_coprimes (Nat.coprime_div_gcd_of_squarefree hk) (Nat.gcd_dvd_left a q)
          (he.trans hd))

/-- On a squarefree number the parity sign of its prime factors is its Möbius value. -/
private theorem jutila_sign_eq_moebius {n : ℕ} (hn : Squarefree n) :
    (-1 : ℝ) ^ n.primeFactors.card = (ArithmeticFunction.moebius n : ℝ) := by
  have hc : n.primeFactors.card = ArithmeticFunction.cardFactors n := by
    rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors,
      List.toFinset_card_of_nodup hn.nodup_primeFactorsList]
  rw [hc, ArithmeticFunction.moebius_apply_of_squarefree hn, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- The quotient sign of the index times the cutoff Möbius sign equals the index
Möbius sign times the Möbius sign of the cutoff quotient. -/
private theorem jutila_gcd_moebius_sign {k d : ℕ} (hk : Squarefree k) (hd : Squarefree d) :
    (-1 : ℝ) ^ (k / k.gcd d).primeFactors.card * (ArithmeticFunction.moebius d : ℝ) =
      (ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius (d / k.gcd d) : ℝ) := by
  let g := k.gcd d
  let a := k / g
  let b := d / g
  have ha : a * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k d)
  have hb : b * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right k d)
  have has : Squarefree a :=
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k d)) hk
  have hac : a.Coprime g :=
    (Nat.coprime_div_gcd_of_squarefree hk).of_dvd_right (Nat.gcd_dvd_right k d)
  have hbc : b.Coprime g := by
    have hc := (Nat.coprime_div_gcd_of_squarefree hd).of_dvd_right (Nat.gcd_dvd_right d k)
    simpa only [Nat.gcd_comm d k] using hc
  have hmk := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hac
  have hmd := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hbc
  rw [ha] at hmk
  rw [hb] at hmd
  change (-1 : ℝ) ^ a.primeFactors.card * (ArithmeticFunction.moebius d : ℝ) = _
  rw [jutila_sign_eq_moebius has, hmk, hmd, Int.cast_mul, Int.cast_mul]
  change _ = _ * (ArithmeticFunction.moebius b : ℝ)
  ring

/-- The logarithmic part of the Graham weight on a positive cutoff divisor at most `V`.
The term from the lower cutoff is present only for `d ≤ Z`. -/
@[expose]
public noncomputable def jutilaGrahamLog (Z V d : ℕ) : ℝ :=
  Real.log ((V : ℝ) / d) - (if d ≤ Z then Real.log ((Z : ℝ) / d) else 0)

/-- On its support the Graham weight is the Möbius value times the logarithmic cutoff. -/
private theorem jutila_graham_log_factor {Z V d : ℕ} (hd : d ≤ V) :
    Arithmetic.grahamWeight Z V d = (ArithmeticFunction.moebius d : ℝ) * jutilaGrahamLog Z V d := by
  by_cases hz : d ≤ Z
  · simp only [Arithmetic.grahamWeight, Arithmetic.logMobiusWeight, jutilaGrahamLog, hd, hz,
      ite_true, mul_sub]
  · simp only [Arithmetic.grahamWeight, Arithmetic.logMobiusWeight, jutilaGrahamLog, hd, hz,
      ite_true, ite_false, sub_zero]

/-- The complete weighted kernel factors an index Möbius sign from each row.
The remaining sign is the Möbius value of the cutoff divided by its gcd with the index. -/
private theorem jutila_complete_graham_term {q k d Z V : ℕ} (hk : Squarefree k) (hdV : d ≤ V) :
    let a := k / k.gcd d
    let b := d / d.gcd q
    Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z) * jutilaCompleteKernel q k d =
      ((ArithmeticFunction.moebius k : ℝ) / Real.log ((V : ℝ) / Z)) *
        (if Squarefree d ∧ k.gcd q ∣ d then
          (ArithmeticFunction.moebius (d / k.gcd d) : ℝ) * jutilaGrahamLog Z V d / ((a : ℝ) * d * b)
        else 0) := by
  intro a b
  rw [jutila_graham_log_factor hdV, jutilaCompleteKernel]
  change
    _ *
        (if a.Coprime d ∧ Squarefree a ∧ a.Coprime q then
          ((-1 : ℝ) ^ a.primeFactors.card / ((a : ℝ) * d)) * (b : ℝ)⁻¹
        else 0) =
      _
  by_cases hd : Squarefree d
  · have hac : a.Coprime d := Nat.coprime_div_gcd_of_squarefree hk
    have has : Squarefree a :=
      Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k d)) hk
    by_cases hq : k.gcd q ∣ d
    · have haq : a.Coprime q := (jutila_index_quot_coprime_iff hk).mpr hq
      have hsign := jutila_gcd_moebius_sign hk hd
      change (-1 : ℝ) ^ a.primeFactors.card * (ArithmeticFunction.moebius d : ℝ) = _ at hsign
      rw [ite_eq_left ⟨hac, has, haq⟩, ite_eq_left ⟨hd, hq⟩]
      calc
        _ =
            ((-1 : ℝ) ^ a.primeFactors.card * (ArithmeticFunction.moebius d : ℝ)) *
              (jutilaGrahamLog Z V d / Real.log ((V : ℝ) / Z) / ((a : ℝ) * d) * (b : ℝ)⁻¹) :=
          by ring
        _ = _ := by
          rw [hsign]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    · have hn : ¬a.Coprime q := fun h ↦ hq ((jutila_index_quot_coprime_iff hk).mp h)
      rw [ite_eq_right (fun hh ↦ hn hh.2.2), ite_eq_right (fun hh ↦ hq hh.2), mul_zero, mul_zero]
  · simp only [hd, false_and, ite_false, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd,
      Int.cast_zero, zero_mul, zero_div, mul_zero]

/-- Pull the common Möbius sign and log normalization out of the complete Graham row. -/
public theorem jutila_complete_graham_sum (q k Z V : ℕ) (hk : Squarefree k) :
    (∑ d ∈ Finset.Ioc 0 V,
        Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z) * jutilaCompleteKernel q k d) =
      ((ArithmeticFunction.moebius k : ℝ) / Real.log ((V : ℝ) / Z)) *
        ∑ d ∈ Finset.Ioc 0 V with Squarefree d ∧ k.gcd q ∣ d,
          (ArithmeticFunction.moebius (d / k.gcd d) : ℝ) * jutilaGrahamLog Z V d /
            (((k / k.gcd d : ℕ) : ℝ) * d * (d / d.gcd q : ℕ)) := by
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := jutila_complete_graham_term (q := q) (Z := Z) hk (Finset.mem_Ioc.mp hd).2
  dsimp only at ht
  by_cases h : Squarefree d ∧ k.gcd q ∣ d
  · rw [ite_eq_left h] at ht ⊢
    exact ht
  · rw [ite_eq_right h, mul_zero] at ht
    rw [ite_eq_right h]
    exact ht

/-- Split a squarefree cutoff into its gcd with the index and a quotient coprime to the
index. The common conductor factor lies in the gcd, so it restricts only the outer sum. -/
private theorem jutila_sum_by_cutoff_gcd {k q V : ℕ} (hk : Squarefree k) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ Finset.Ioc 0 V with Squarefree d ∧ k.gcd q ∣ d, F (k.gcd d) (d / k.gcd d)) =
      ∑ g ∈ k.divisors with k.gcd q ∣ g,
        ∑ m ∈ Finset.Ioc 0 (V / g) with Squarefree m ∧ m.Coprime k, F g m := by
  rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ ↦ F p.1 p.2)]
  let f (d : ℕ) : Σ _ : ℕ, ℕ := ⟨k.gcd d, d / k.gcd d⟩
  refine Finset.sum_bij (fun d _ ↦ f d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd
    obtain ⟨hdI, hds, hq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd₀, hdV⟩ := Finset.mem_Ioc.mp hdI
    have hg := Nat.gcd_dvd_right k d
    have hg₀ := Nat.gcd_pos_of_pos_right k hd₀
    have hmul := Nat.div_mul_cancel hg
    have hcop : (d / k.gcd d).Coprime k := by
      simpa only [Nat.gcd_comm d k] using Nat.coprime_div_gcd_of_squarefree (n := k) hds
    exact
      Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left k d, hk.ne_zero⟩,
              Nat.dvd_gcd (Nat.gcd_dvd_left k q) hq⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr
                ⟨Nat.div_pos (Nat.le_of_dvd hd₀ hg) hg₀,
                  (Nat.le_div_iff_mul_le hg₀).mpr (hmul.trans_le hdV)⟩,
              Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hg) hds, hcop⟩⟩
  · intro d _ e _ h
    have he := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2 * p.1) h
    simpa only [f, Nat.div_mul_cancel (Nat.gcd_dvd_right k d),
      Nat.div_mul_cancel (Nat.gcd_dvd_right k e)] using he
  · rintro ⟨g, m⟩ hgm
    obtain ⟨hg, hm⟩ := Finset.mem_sigma.mp hgm
    obtain ⟨hgD, hgq⟩ := Finset.mem_filter.mp hg
    obtain ⟨hmI, hms, hmk⟩ := Finset.mem_filter.mp hm
    have hgk := Nat.dvd_of_mem_divisors hgD
    have hg₀ := Nat.pos_of_mem_divisors hgD
    have hm₀ := (Finset.mem_Ioc.mp hmI).1
    have hmg := hmk.of_dvd_right hgk
    have hgcd : k.gcd (g * m) = g := by
      rw [Nat.gcd_comm k, Nat.mul_comm g m, Nat.gcd_mul_of_coprime_of_dvd hmk hgk]
    have hdiv : g * m / g = m := by rw [Nat.mul_comm g m, Nat.mul_div_cancel _ hg₀]
    have hle : g * m ≤ V := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hg₀).mp (Finset.mem_Ioc.mp hmI).2
    refine
      ⟨g * m,
        Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hg₀ hm₀, hle⟩,
            (Nat.squarefree_mul hmg.symm).mpr ⟨Squarefree.squarefree_of_dvd hgk hk, hms⟩,
            hgq.trans (Nat.dvd_mul_right _ _)⟩,
        ?_⟩
    simp only [f, hgcd, hdiv]

/-- In a complete Graham row, split the cutoff into `g * m` with `g ∣ k` and
`m.Coprime k`. The conductor factor depending on `k` and `g` is constant in the
inner Möbius sum, which has weight `gcd(m,q) / m²` times the logarithmic cutoff. -/
public theorem jutila_complete_graham_by_gcd (q k Z V : ℕ) (hk : Squarefree k) :
    (∑ d ∈ Finset.Ioc 0 V,
        Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z) * jutilaCompleteKernel q k d) =
      ((ArithmeticFunction.moebius k : ℝ) / Real.log ((V : ℝ) / Z)) *
        ∑ g ∈ k.divisors with k.gcd q ∣ g,
          ((k.gcd q : ℕ) : ℝ) / ((k : ℝ) * g) *
            ∑ m ∈ Finset.Ioc 0 (V / g) with Squarefree m ∧ m.Coprime k,
              (ArithmeticFunction.moebius m : ℝ) * jutilaGrahamLog Z V (g * m) *
                (((m.gcd q : ℕ) : ℝ) / (m : ℝ) ^ 2) := by
  rw [jutila_complete_graham_sum q k Z V hk]
  congr 1
  let F (g m : ℕ) :=
    (ArithmeticFunction.moebius m : ℝ) * jutilaGrahamLog Z V (g * m) /
      (((k / g : ℕ) : ℝ) * ((g * m : ℕ) : ℝ) * ((g * m / (g * m).gcd q : ℕ) : ℝ))
  have he := jutila_sum_by_cutoff_gcd (k := k) (q := q) (V := V) hk F
  have hpoint (d : ℕ) : k.gcd d * (d / k.gcd d) = d := by
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right k d)]
  have hf :
    (∑ d ∈ Finset.Ioc 0 V with Squarefree d ∧ k.gcd q ∣ d,
        (ArithmeticFunction.moebius (d / k.gcd d) : ℝ) * jutilaGrahamLog Z V d /
          (((k / k.gcd d : ℕ) : ℝ) * d * (d / d.gcd q : ℕ))) =
      ∑ d ∈ Finset.Ioc 0 V with Squarefree d ∧ k.gcd q ∣ d, F (k.gcd d) (d / k.gcd d) := by
    apply Finset.sum_congr rfl
    intro d _
    simp only [F, hpoint d]
  rw [hf, he]
  apply Finset.sum_congr rfl
  intro g hg
  obtain ⟨hgD, hgq⟩ := Finset.mem_filter.mp hg
  have hgk := Nat.dvd_of_mem_divisors hgD
  have hgg : g.gcd q = k.gcd q :=
    Nat.dvd_antisymm (Nat.dvd_gcd ((Nat.gcd_dvd_left g q).trans hgk) (Nat.gcd_dvd_right g q))
      (Nat.dvd_gcd hgq (Nat.gcd_dvd_right k q))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hmI, _, hmk⟩ := Finset.mem_filter.mp hm
  have hgm := (hmk.of_dvd_right hgk).symm
  have hgmq : (g * m).gcd q = k.gcd q * m.gcd q := by
    rw [Nat.gcd_comm (g * m) q, hgm.gcd_mul q, Nat.gcd_comm q g, Nat.gcd_comm q m, hgg]
  have hpos : 0 < g * m := Nat.mul_pos (Nat.pos_of_mem_divisors hgD) (Finset.mem_Ioc.mp hmI).1
  have hneq : (((g * m).gcd q : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left q hpos).ne'
  have hkg : (((k / g : ℕ) : ℝ) * ((g * m : ℕ) : ℝ)) = (k : ℝ) * (m : ℝ) := by
    exact_mod_cast (show (k / g) * (g * m) = k * m by rw [← Nat.mul_assoc, Nat.div_mul_cancel hgk])
  dsimp only [F]
  rw [hkg, Nat.cast_div (Nat.gcd_dvd_left _ _) hneq, hgmq, Nat.cast_mul, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, pow_two]
  ring

/-- The inverse-square prefix beginning at one is at most two. -/
private theorem jutila_inverse_square_le (X : ℕ) : (∑ m ∈ Finset.Icc 1 X, ((m : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have he : Finset.Icc 1 X = Finset.Ioo 0 (X + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioo, Nat.succ_le_iff, Nat.lt_succ_iff]
  rw [he]
  simpa only [Nat.cast_zero, zero_add, div_one] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (X + 1))

/-- Bound the conductor-weighted inverse-square prefix uniformly in the cutoff.
Expanding the gcd as a totient divisor sum contributes `φ(e) / e²` per conductor divisor. -/
public theorem jutila_gcd_inv_sq_sum_le {q : ℕ} (hq : 0 < q) (X : ℕ) :
    (∑ m ∈ Finset.Icc 1 X, (m.gcd q : ℝ) / (m : ℝ) ^ 2) ≤
      2 * ∑ e ∈ q.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2 := by
  have he (m : ℕ) :
    (m.gcd q : ℝ) / (m : ℝ) ^ 2 = ∑ e ∈ q.divisors with e ∣ m, (e.totient : ℝ) / (m : ℝ) ^ 2 := by
    have hf : (q.divisors.filter fun e ↦ e ∣ m) = q.divisors.filter (fun e ↦ e ∣ m.gcd q) := by
      apply Finset.filter_congr
      intro e he
      exact
        ⟨fun h ↦ Nat.dvd_gcd h (Nat.dvd_of_mem_divisors he), fun h ↦ h.trans (Nat.gcd_dvd_left m q)⟩
    rw [hf, Nat.divisors_filter_dvd_of_dvd hq.ne' (Nat.gcd_dvd_right m q), ← Finset.sum_div, ←
      Nat.cast_sum, Nat.sum_totient]
  calc
    _ = ∑ m ∈ Finset.Icc 1 X, ∑ e ∈ q.divisors with e ∣ m, (e.totient : ℝ) / (m : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ he m
    _ =
        ∑ e ∈ q.divisors,
          ∑ m ∈ (Finset.Icc 1 X).filter (fun m ↦ e ∣ m), (e.totient : ℝ) / (m : ℝ) ^ 2 :=
      by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      rw [Arithmetic.sum_multiples_eq_quotient (Nat.pos_of_mem_divisors he)]
      have hc :
        (∑ m ∈ Finset.Icc 1 (X / e), (e.totient : ℝ) / ((e * m : ℕ) : ℝ) ^ 2) =
          ((e.totient : ℝ) / (e : ℝ) ^ 2) * (∑ m ∈ Finset.Icc 1 (X / e), ((m : ℝ) ^ 2)⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [Nat.cast_mul, mul_pow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hc, mul_comm (2 : ℝ)]
      exact
        mul_le_mul_of_nonneg_left (jutila_inverse_square_le (X / e))
          (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- On positive cutoff divisors the logarithmic Graham factor lies between zero
and the logarithmic width of the cutoff interval. -/
private theorem jutila_graham_log_bounds {Z V d : ℕ} (hZ : 0 < Z) (hZV : Z < V) (hd : 0 < d)
    (hdV : d ≤ V) : 0 ≤ jutilaGrahamLog Z V d ∧ jutilaGrahamLog Z V d ≤ Real.log ((V : ℝ) / Z) := by
  have hz : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
  have hv : (0 : ℝ) < V := Nat.cast_pos.mpr (hZ.trans hZV)
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hL := Real.log_pos ((one_lt_div hz).mpr (Nat.cast_lt.mpr hZV))
  by_cases hdz : d ≤ Z
  · have he : jutilaGrahamLog Z V d = Real.log ((V : ℝ) / Z) := by
      rw [jutilaGrahamLog, ite_eq_left hdz, Real.log_div hv.ne' hp.ne', Real.log_div hz.ne' hp.ne',
        Real.log_div hv.ne' hz.ne']
      ring
    rw [he]
    exact ⟨hL.le, le_rfl⟩
  · rw [jutilaGrahamLog, ite_eq_right hdz, sub_zero]
    exact
      ⟨Real.log_nonneg ((one_le_div hp).mpr (Nat.cast_le.mpr hdV)),
        Real.log_le_log (div_pos hv hp)
          (div_le_div_of_nonneg_left hv.le hz (Nat.cast_le.mpr (Nat.le_of_not_ge hdz)))⟩

/-- Bound the absolute inner Möbius sum in the complete Graham row. The bound only
depends on the logarithmic width and the totient divisor sum of the conductor. -/
public theorem jutila_graham_inner_le {q g Z V : ℕ} (hq : 0 < q) (hg : 0 < g) (hZ : 0 < Z)
    (hZV : Z < V) (k : ℕ) :
    |∑ m ∈ Finset.Ioc 0 (V / g) with Squarefree m ∧ m.Coprime k,
          (ArithmeticFunction.moebius m : ℝ) * jutilaGrahamLog Z V (g * m) *
            ((m.gcd q : ℝ) / (m : ℝ) ^ 2)| ≤
      Real.log ((V : ℝ) / Z) * (2 * ∑ e ∈ q.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2) := by
  let L := Real.log ((V : ℝ) / Z)
  let J := (Finset.Ioc 0 (V / g)).filter (fun m ↦ Squarefree m ∧ m.Coprime k)
  let v (m : ℕ) := (m.gcd q : ℝ) / (m : ℝ) ^ 2
  have hL : 0 ≤ L :=
    (Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hZ)).mpr (Nat.cast_lt.mpr hZV))).le
  have hv (m : ℕ) : 0 ≤ v m := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hsub : J ⊆ Finset.Icc 1 (V / g) := by
    intro m hm
    exact Finset.mem_Icc.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  change (∑ m ∈ J, |(ArithmeticFunction.moebius m : ℝ) * jutilaGrahamLog Z V (g * m) * v m|) ≤ _
  calc
    _ ≤ ∑ m ∈ J, L * v m := by
      apply Finset.sum_le_sum
      intro m hm
      have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have hmul : g * m ≤ V := (Nat.mul_comm m g) ▸ (Nat.le_div_iff_mul_le hg).mp hmI.2
      obtain ⟨hlog, hlogL⟩ := jutila_graham_log_bounds hZ hZV (Nat.mul_pos hg hmI.1) hmul
      have hμ : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
      rw [abs_mul, abs_mul, abs_of_nonneg hlog, abs_of_nonneg (hv m)]
      exact
        mul_le_mul_of_nonneg_right
          (by simpa only [one_mul] using mul_le_mul hμ hlogL hlog zero_le_one) (hv m)
    _ ≤ L * (∑ m ∈ Finset.Icc 1 (V / g), v m) := by
      rw [← Finset.mul_sum]
      exact
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ hv m)) hL
    _ ≤ _ := mul_le_mul_of_nonneg_left (jutila_gcd_inv_sq_sum_le hq _) hL

/-- Bound a complete Graham row uniformly in its cutoffs. The logarithmic width cancels
against the normalization, leaving two conductor and index divisor sums. -/
public theorem jutila_complete_graham_row_le {q k Z V : ℕ} (hq : 0 < q) (hk : Squarefree k)
    (hZ : 0 < Z) (hZV : Z < V) :
    |∑ d ∈ Finset.Ioc 0 V,
          Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z) * jutilaCompleteKernel q k d| ≤
      (∑ g ∈ k.divisors with k.gcd q ∣ g, (k.gcd q : ℝ) / ((k : ℝ) * g)) *
        (2 * ∑ e ∈ q.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2) := by
  rw [jutila_complete_graham_by_gcd q k Z V hk, abs_mul]
  let L := Real.log ((V : ℝ) / Z)
  let D := 2 * ∑ e ∈ q.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2
  let G := k.divisors.filter (fun g ↦ k.gcd q ∣ g)
  let v (g : ℕ) := (k.gcd q : ℝ) / ((k : ℝ) * g)
  let u (g : ℕ) :=
    ∑ m ∈ Finset.Ioc 0 (V / g) with Squarefree m ∧ m.Coprime k,
      (ArithmeticFunction.moebius m : ℝ) * jutilaGrahamLog Z V (g * m) *
        ((m.gcd q : ℝ) / (m : ℝ) ^ 2)
  change |(ArithmeticFunction.moebius k : ℝ) / L| * |∑ g ∈ G, v g * u g| ≤ (∑ g ∈ G, v g) * D
  have hL : 0 < L := Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hZ)).mpr (Nat.cast_lt.mpr hZV))
  have hv (g : ℕ) : 0 ≤ v g :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hμ : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
  rw [abs_div, abs_of_pos hL]
  calc
    _ ≤ (1 / L) * |∑ g ∈ G, v g * u g| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ hL.le) (abs_nonneg _)
    _ ≤ (1 / L) * ((∑ g ∈ G, v g) * (L * D)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hL.le)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hv g)]
      exact
        mul_le_mul_of_nonneg_left
          (jutila_graham_inner_le hq (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1) hZ hZV k)
          (hv g)
    _ = _ := by
      rw [one_div]
      calc
        _ = (L⁻¹ * L) * ((∑ g ∈ G, v g) * D) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel₀ hL.ne', one_mul]

/-- Divide the admissible divisors by their common conductor factor. This expresses
the multiplier in a complete Graham row as a reciprocal divisor sum. -/
public theorem jutila_gcd_divisor_sum (k q : ℕ) (hk : 0 < k) :
    (∑ g ∈ k.divisors with k.gcd q ∣ g, (k.gcd q : ℝ) / ((k : ℝ) * g)) =
      ∑ h ∈ (k / k.gcd q).divisors, 1 / ((k : ℝ) * h) := by
  let d := k.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hk
  have hdk : d ∣ k := Nat.gcd_dvd_left k q
  have hquot : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd
  symm
  refine Finset.sum_bij (fun h _ ↦ h * d) ?_ ?_ ?_ ?_
  · intro h hh
    have hh₁ := (Nat.mem_divisors.mp hh).1
    have hm : h * d ∣ k := by
      rw [Nat.mul_comm h]
      exact (Nat.dvd_div_iff_mul_dvd hdk).mp hh₁
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm, hk.ne'⟩, dvd_mul_left d h⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hd hab
  · intro g hg
    obtain ⟨hgk, hdg⟩ := Finset.mem_filter.mp hg
    refine ⟨g / d, Nat.mem_divisors.mpr ⟨?_, hquot.ne'⟩, Nat.div_mul_cancel hdg⟩
    apply (Nat.dvd_div_iff_mul_dvd hdk).mpr
    rw [Nat.mul_comm d, Nat.div_mul_cancel hdg]
    exact (Nat.mem_divisors.mp hgk).1
  · intro h _
    rw [Nat.cast_mul, ← mul_assoc]
    rw [mul_comm ((k : ℝ) * h), div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne'), one_div]

/-- The complete rows contribute at most one harmonic sum after squaring and summing.
Enlarging the quotient divisor set removes the conductor from this factor. -/
public theorem jutila_complete_rows_square_le (q : ℕ) {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ (Finset.Icc 1 N).filter Squarefree,
        (k.totient : ℝ) * (∑ h ∈ (k / k.gcd q).divisors, 1 / ((k : ℝ) * h)) ^ 2) ≤
      8 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  calc
    _ ≤ ∑ k ∈ (Finset.Icc 1 N).filter Squarefree, (k : ℝ)⁻¹ * (∑ d ∈ k.divisors, (d : ℝ)⁻¹) ^ 2 :=
      by
      apply Finset.sum_le_sum
      intro k hk
      have hk₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk₀
      have hs : (k / k.gcd q).divisors ⊆ k.divisors := by
        intro d hd
        exact
          Nat.mem_divisors.mpr
            ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k q)),
              Nat.ne_of_gt (show 0 < k from hk₀)⟩
      have hb :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun d : ℕ ↦ (d : ℝ)⁻¹)
          (fun d _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d))
      have he :
        (∑ d ∈ (k / k.gcd q).divisors, 1 / ((k : ℝ) * d)) =
          (k : ℝ)⁻¹ * (∑ d ∈ (k / k.gcd q).divisors, (d : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_div, mul_inv_rev, mul_comm]
      rw [he]
      have hp := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hkR.le)
      have hn : 0 ≤ (k : ℝ)⁻¹ * (∑ d ∈ (k / k.gcd q).divisors, (d : ℝ)⁻¹) :=
        mul_nonneg (inv_nonneg.mpr hkR.le)
          (Finset.sum_nonneg fun d _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d))
      calc
        _ ≤ (k : ℝ) * ((k : ℝ)⁻¹ * ∑ d ∈ k.divisors, (d : ℝ)⁻¹) ^ 2 :=
          mul_le_mul (Nat.cast_le.mpr (Nat.totient_le k)) (pow_le_pow_left₀ hn hp 2) (sq_nonneg _)
            hkR.le
        _ = _ := by
          let r := ∑ d ∈ k.divisors, (d : ℝ)⁻¹
          change (k : ℝ) * ((k : ℝ)⁻¹ * r) ^ 2 = (k : ℝ)⁻¹ * r ^ 2
          rw [pow_two, pow_two]
          calc
            _ = ((k : ℝ) * (k : ℝ)⁻¹) * ((k : ℝ)⁻¹ * (r * r)) := by ac_rfl
            _ = _ := by rw [mul_inv_cancel₀ hkR.ne', one_mul]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ * (∑ d ∈ k.divisors, (d : ℝ)⁻¹) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (sq_nonneg _))
    _ ≤ _ := Arithmetic.reciprocal_divisor_square_le hN

/-- The cardinality bound for reduced tail cutoffs, weighted by the reciprocal
common conductor factor and the reciprocal auxiliary cutoff. -/
@[expose]
public noncomputable def jutilaTailCorrection (q R V k : ℕ) : ℝ :=
  let g := k.gcd q
  (R : ℝ)⁻¹ * (((V / g - R / (k / g) : ℕ) : ℝ) * (g : ℝ)⁻¹)

/-- Split the square of the complete row plus its cutoff correction and sum the
complete part using the harmonic estimate. The correction is kept as a separate sum. -/
public theorem jutila_row_majorant_le (q R V : ℕ) (hN : 0 < R * V) (D : ℝ) :
    let K := (Finset.Icc 1 (R * V)).filter Squarefree
    let a (k : ℕ) := ∑ h ∈ (k / k.gcd q).divisors, 1 / ((k : ℝ) * h)
    let b (k : ℕ) := jutilaTailCorrection q R V k
    (∑ k ∈ K, (k.totient : ℝ) * (a k * D + b k) ^ 2) ≤
      16 * D ^ 2 * (∑ k ∈ Finset.Icc 1 (R * V), (k : ℝ)⁻¹) +
        2 * ∑ k ∈ K, (k.totient : ℝ) * (b k) ^ 2 := by
  intro K a b
  calc
    _ ≤
        ∑ k ∈ K,
          ((2 * D ^ 2) * ((k.totient : ℝ) * (a k) ^ 2) + 2 * ((k.totient : ℝ) * (b k) ^ 2)) :=
      by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ (k.totient : ℝ) * (2 * (a k * D) ^ 2 + 2 * (b k) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a k * D - b k)])
            (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = _ + 2 * ∑ k ∈ K, (k.totient : ℝ) * (b k) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      have h :=
        mul_le_mul_of_nonneg_left (jutila_complete_rows_square_le q hN)
          (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) (sq_nonneg D))
      refine h.trans_eq ?_
      ring

/-- Auxiliary moduli coprime to the conductor can contribute only when the cutoff
divisor contains the common part of the totient index and the conductor. -/
public theorem jutila_kernel_zero_of_gcd_not_dvd {S : Finset ℕ} {q k d : ℕ}
    (hS : ∀ s ∈ S, Squarefree s) (hSq : ∀ s ∈ S, s.Coprime q) (c : ℕ → ℚ) (hd : 0 < d)
    (hk : ¬k.gcd q ∣ d) : jutilaGcdKernel S c k d = 0 := by
  rw [jutila_gcd_kernel_eq_divisor_sum hS c k hd]
  by_cases ha : (k / k.gcd d).Coprime d
  · rw [ite_eq_left ha]
    apply Finset.sum_eq_zero
    intro g hg
    have hgq := hSq _ (Finset.mem_filter.mp hg).2
    have hac : (k / k.gcd d).Coprime q := hgq.of_dvd_left (Nat.dvd_mul_right _ _)
    have he := hac.gcd_mul_left_cancel (k.gcd d)
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left k d)] at he
    exact (hk (he ▸ (Nat.gcd_dvd_left (k.gcd d) q).trans (Nat.gcd_dvd_right k d))).elim
  · exact ite_eq_right ha

/-- The normalized Graham-weighted moment can be estimated with the complete kernel.
Only cutoff divisors for which the full auxiliary range exceeds `R` enter the correction. -/
public theorem jutila_graham_moment_tail_le (q R Z V : ℕ) (hR : 0 < R)
    (K : Finset ℕ := Finset.Icc 1 (R * V)) :
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
    (∑ k ∈ K,
        (k.totient : ℝ) *
          (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d) ^ 2) ≤
      ∑ k ∈ K,
        (k.totient : ℝ) *
          (|∑ d ∈ Finset.Ioc 0 V, w d * jutilaCompleteKernel q k d| +
              (R : ℝ)⁻¹ *
                ∑ d ∈ Finset.Ioc 0 V with k.gcd q ∣ d ∧ R < (k / k.gcd d) * (d / d.gcd q),
                  |w d| * (d.gcd q : ℝ)⁻¹) ^
            2 := by
  intro S w
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k.totient)
  let A := ∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d
  let B := ∑ d ∈ Finset.Ioc 0 V, w d * jutilaCompleteKernel q k d
  change A ^ 2 ≤ (|B| + _) ^ 2
  rw [← sq_abs A]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  have he :
    |A - B| ≤
      (R : ℝ)⁻¹ *
        ∑ d ∈ Finset.Ioc 0 V with k.gcd q ∣ d ∧ R < (k / k.gcd d) * (d / d.gcd q),
          |w d| * (d.gcd q : ℝ)⁻¹ := by
    dsimp only [A, B]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hdV ↦ ?_)
    rw [← mul_sub, abs_mul]
    by_cases hg : k.gcd q ∣ d
    swap
    · have hzero :=
        jutila_kernel_zero_of_gcd_not_dvd (S := S) (fun s hs ↦ (Finset.mem_filter.mp hs).2.2.1)
          (fun s hs ↦ (Finset.mem_filter.mp hs).2.2.2) (fun s ↦ (s : ℚ)⁻¹) (Finset.mem_Ioc.mp hdV).1
          hg
      have hc : ¬(k / k.gcd d).Coprime q := by
        intro ha
        have he := ha.gcd_mul_left_cancel (k.gcd d)
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left k d)] at he
        exact hg (he ▸ (Nat.gcd_dvd_left (k.gcd d) q).trans (Nat.gcd_dvd_right k d))
      have hcomplete : jutilaCompleteKernel q k d = 0 := by
        simp only [jutilaCompleteKernel, hc, and_false, ite_false]
      simp only [hzero, hcomplete, sub_self, abs_zero, mul_zero, hg, false_and, ite_false, le_refl]
    simp only [hg, true_and]
    by_cases hd : Squarefree d
    · have h := jutila_kernel_truncation_gcd_le q R k hR hd
      dsimp only at h
      by_cases hcut : R < (k / k.gcd d) * (d / d.gcd q)
      · rw [ite_eq_left hcut] at h ⊢
        rw [← mul_assoc, mul_comm (R : ℝ)⁻¹, mul_assoc, ← mul_inv_rev, mul_comm (d.gcd q : ℝ)]
        exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      · rw [ite_eq_right hcut] at h ⊢
        simpa only [mul_zero] using mul_le_mul_of_nonneg_left h (abs_nonneg (w d))
    · have hw : w d = 0 := by
        simp only [w, Arithmetic.grahamWeight, Arithmetic.logMobiusWeight,
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd, Int.cast_zero, zero_mul,
          ite_self, sub_self, zero_div]
      simp only [hw, abs_zero, zero_mul, mul_zero]
      split <;> exact le_rfl
  have ht := abs_add_le B (A - B)
  rw [add_sub_cancel] at ht
  exact ht.trans (add_le_add le_rfl he)

/-- Changing each cutoff coefficient by at most `ε` changes the absolute totient coefficient
by at most `ε` times the absolute mass of the corresponding row of the kernel. -/
private theorem jutila_gcd_coeff_abs_le (S : Finset ℕ) (c : ℕ → ℚ) (k V : ℕ) (u w : ℕ → ℝ) {ε : ℝ}
    (h : ∀ d ∈ Finset.Ioc 0 V, |u d - w d| ≤ ε) :
    |∑ d ∈ Finset.Ioc 0 V, u d * jutilaGcdKernel S c k d| ≤
      |∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d| +
        ε * ∑ d ∈ Finset.Ioc 0 V, |jutilaGcdKernel S c k d| := by
  let A := ∑ d ∈ Finset.Ioc 0 V, u d * jutilaGcdKernel S c k d
  let B := ∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d
  change |A| ≤ |B| + _
  have hAB : |A - B| ≤ ε * ∑ d ∈ Finset.Ioc 0 V, |jutilaGcdKernel S c k d| := by
    dsimp only [A, B]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h d hd) (abs_nonneg _)
  have ht := abs_add_le B (A - B)
  rw [add_sub_cancel] at ht
  exact ht.trans (add_le_add le_rfl hAB)

/-- A uniform perturbation of cutoff weights gives a rowwise error bound for the entire
totient-square main term, keeping the signed real-weight coefficients inside the squares. -/
public theorem jutila_gcd_moment_le (S : Finset ℕ) (c : ℕ → ℚ) (K V : ℕ) (u w : ℕ → ℝ) {ε : ℝ}
    (h : ∀ d ∈ Finset.Ioc 0 V, |u d - w d| ≤ ε) :
    (∑ k ∈ Finset.Icc 1 K,
        (k.totient : ℝ) * (∑ d ∈ Finset.Ioc 0 V, u d * jutilaGcdKernel S c k d) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 K,
        (k.totient : ℝ) *
          (|∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d| +
              ε * ∑ d ∈ Finset.Ioc 0 V, |jutilaGcdKernel S c k d|) ^
            2 := by
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k.totient)
  rw [← sq_abs (∑ d ∈ Finset.Ioc 0 V, u d * jutilaGcdKernel S c k d)]
  exact pow_le_pow_left₀ (abs_nonneg _) (jutila_gcd_coeff_abs_le S c k V u w h) 2

/-- Only cutoffs above `R / k` can contribute to the kernel truncation error.
The conductor-adjusted product is at most `k * d`. -/
private theorem jutila_tail_cutoff_lt {R k d q : ℕ} (h : R < (k / k.gcd d) * (d / d.gcd q)) :
    R / k < d := by
  have hkd : R < k * d := h.trans_le (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  have hk : 0 < k := by
    by_contra! hz
    have he := Nat.eq_zero_of_le_zero hz
    simp only [he, zero_mul, Nat.not_lt_zero] at hkd
  exact (Nat.div_lt_iff_lt_mul hk).mpr (Nat.mul_comm k d ▸ hkd)

/-- Divide the supported tail cutoffs by the common factor of the row index and
conductor. The quotient lies above the cutoff for the reduced row index. -/
public theorem jutila_tail_card_le {q k R V : ℕ} (hk : 0 < k) :
    ((Finset.Ioc 0 V).filter (fun d ↦ k.gcd q ∣ d ∧ R < (k / k.gcd d) * (d / d.gcd q))).card ≤
      V / k.gcd q - R / (k / k.gcd q) := by
  let g := k.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hk
  have hkg : 0 < k / g := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k q)) hg
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_injOn (fun d ↦ d / g)
  · intro d hd
    obtain ⟨hdV, hgd, ht⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
    have hd₀ := (Finset.mem_Ioc.mp hdV).1
    have hgk : g ∣ k.gcd d := Nat.dvd_gcd (Nat.gcd_dvd_left k q) hgd
    have hgq : g ∣ d.gcd q := Nat.dvd_gcd hgd (Nat.gcd_dvd_right k q)
    have hle : (k / k.gcd d) * (d / d.gcd q) ≤ (k / g) * (d / g) :=
      Nat.mul_le_mul (Nat.div_le_div_left (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d hk) hgk) hg)
        (Nat.div_le_div_left (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q hd₀) hgq) hg)
    exact
      Finset.mem_coe.mpr
        (Finset.mem_Ioc.mpr
          ⟨(Nat.div_lt_iff_lt_mul hkg).mpr (Nat.mul_comm (k / g) (d / g) ▸ ht.trans_le hle),
            Nat.div_le_div_right (Finset.mem_Ioc.mp hdV).2⟩)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    exact
      (Nat.div_mul_cancel ha').symm.trans
        ((congrArg (fun n : ℕ ↦ n * g) hab).trans (Nat.div_mul_cancel hb'))

/-- Bound the tail of one positive row by the number of possible reduced cutoffs
and the reciprocal of their common conductor factor. -/
private theorem jutila_tail_weight_le {q k R V : ℕ} (hk : 0 < k) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Finset.Ioc 0 V, |w d| ≤ 1) :
    (∑ d ∈ Finset.Ioc 0 V with k.gcd q ∣ d ∧ R < (k / k.gcd d) * (d / d.gcd q),
        |w d| * (d.gcd q : ℝ)⁻¹) ≤
      ((V / k.gcd q - R / (k / k.gcd q) : ℕ) : ℝ) * (k.gcd q : ℝ)⁻¹ := by
  let K := (Finset.Ioc 0 V).filter (fun d ↦ k.gcd q ∣ d ∧ R < (k / k.gcd d) * (d / d.gcd q))
  have hg : 0 < (k.gcd q : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left q hk)
  calc
    _ ≤ ∑ d ∈ K, (k.gcd q : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdV, hgd, _⟩ := Finset.mem_filter.mp hd
      have hgg : k.gcd q ∣ d.gcd q := Nat.dvd_gcd hgd (Nat.gcd_dvd_right k q)
      have hdd := Nat.gcd_pos_of_pos_left q (Finset.mem_Ioc.mp hdV).1
      have hle := inv_anti₀ hg (Nat.cast_le.mpr (Nat.le_of_dvd hdd hgg))
      simpa only [one_mul] using
        mul_le_mul (hw d hdV) hle (inv_nonneg.mpr (Nat.cast_nonneg _)) zero_le_one
    _ = (K.card : ℝ) * (k.gcd q : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jutila_tail_card_le hk)) (inv_nonneg.mpr hg.le)

/-- The tail correction in the Graham-weighted moment is zero up to index `R / V`.
More generally, at index `k` its absolute contribution is at most
`(V - R / k) / R`, using unit absolute normalized Graham weights. -/
public theorem jutila_graham_moment_card_le (q R : ℕ) {Z V : ℕ} (hR : 0 < R) (hZ : 0 < Z)
    (hZV : Z < V) (K : Finset ℕ := Finset.Icc 1 (R * V)) :
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
    (∑ k ∈ K,
        (k.totient : ℝ) *
          (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S (fun s ↦ (s : ℚ)⁻¹) k d) ^ 2) ≤
      ∑ k ∈ K,
        (k.totient : ℝ) *
          (|∑ d ∈ Finset.Ioc 0 V, w d * jutilaCompleteKernel q k d| +
              ((V - R / k : ℕ) : ℝ) / (R : ℝ)) ^
            2 := by
  intro S w
  refine (jutila_graham_moment_tail_le q R Z V hR K).trans ?_
  have hL : 0 < Real.log ((V : ℝ) / Z) :=
    Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hZ)).mpr (Nat.cast_lt.mpr hZV))
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k.totient)
  apply pow_le_pow_left₀
  · exact
      add_nonneg (abs_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
          (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))))
  · apply add_le_add le_rfl
    rw [div_eq_mul_inv ((V - R / k : ℕ) : ℝ) (R : ℝ), mul_comm (((V - R / k : ℕ) : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg R))
    have hsub :
      (Finset.Ioc 0 V).filter (fun d ↦ k.gcd q ∣ d ∧ R < (k / k.gcd d) * (d / d.gcd q)) ⊆
        Finset.Ioc (R / k) V := by
      intro d hd
      obtain ⟨hV, ht⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Ioc.mpr ⟨jutila_tail_cutoff_lt ht.2, (Finset.mem_Ioc.mp hV).2⟩
    refine
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun d _ _ ↦ mul_nonneg (abs_nonneg (w d)) (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans
        ?_
    calc
      _ ≤ ∑ d ∈ Finset.Ioc (R / k) V, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd₀ := (Nat.zero_le (R / k)).trans_lt (Finset.mem_Ioc.mp hd).1
        have hg : (d.gcd q : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left q hd₀))
        calc
          _ ≤ |w d| * 1 := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
          _ ≤ _ := by
            dsimp only [w]
            rw [mul_one, abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
            exact Arithmetic.abs_grahamWeight_le hZ hZV.le hd₀ (Finset.mem_Ioc.mp hd).2
      _ = _ := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]

/-- For a squarefree cutoff, a nonzero kernel requires a squarefree totient index.
The index is the product of its common factor with the cutoff and a coprime quotient. -/
private theorem jutila_kernel_zero_of_not_sq {S : Finset ℕ} (hS : ∀ s ∈ S, Squarefree s) (c : ℕ → ℚ)
    {k d : ℕ} (hd : Squarefree d) (hk : ¬Squarefree k) : jutilaGcdKernel S c k d = 0 := by
  rw [jutila_gcd_kernel_eq_divisor_sum hS c k (Nat.pos_of_ne_zero hd.ne_zero)]
  by_cases ha : (k / k.gcd d).Coprime d
  · rw [ite_eq_left ha]
    apply Finset.sum_eq_zero
    intro g hg
    have hgS := hS _ (Finset.mem_filter.mp hg).2
    have hqa := Squarefree.squarefree_of_dvd (Nat.dvd_mul_right (k / k.gcd d) g) hgS
    have hgd := Nat.gcd_dvd_right k d
    have hgs := Squarefree.squarefree_of_dvd hgd hd
    have hcop := ha.of_dvd_right hgd
    have he : Squarefree ((k / k.gcd d) * k.gcd d) := (Nat.squarefree_mul hcop).mpr ⟨hqa, hgs⟩
    exact (hk (Nat.div_mul_cancel (Nat.gcd_dvd_left k d) ▸ he)).elim
  · exact ite_eq_right ha

/-- The normalized Graham moment is supported on squarefree totient indices.
A nonsquarefree cutoff has zero Möbius weight, and every remaining kernel vanishes
at nonsquarefree indices. -/
public theorem jutila_graham_squarefree_sum {S : Finset ℕ} (hS : ∀ s ∈ S, Squarefree s) (c : ℕ → ℚ)
    (K Z V : ℕ) :
    let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
    (∑ k ∈ Finset.Icc 1 K,
        (k.totient : ℝ) * (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d) ^ 2) =
      ∑ k ∈ (Finset.Icc 1 K).filter Squarefree,
        (k.totient : ℝ) * (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d) ^ 2 := by
  intro w
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hn
  have hks : ¬Squarefree k := fun hs ↦ hn (Finset.mem_filter.mpr ⟨hk, hs⟩)
  have hz : (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d) = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    by_cases hds : Squarefree d
    · rw [jutila_kernel_zero_of_not_sq hS c hds hks, mul_zero]
    · have hwd : w d = 0 := by
        simp only [w, Arithmetic.grahamWeight, Arithmetic.logMobiusWeight,
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hds, Int.cast_zero, zero_mul,
          ite_self, sub_self, zero_div]
      rw [hwd, zero_mul]
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]

/-- A row of the weighted Jutila kernel only needs cutoff divisors that are multiples
of the common part of the totient index and the conductor. -/
public theorem jutila_kernel_sum_filter_gcd {S : Finset ℕ} {q : ℕ} (hS : ∀ s ∈ S, Squarefree s)
    (hSq : ∀ s ∈ S, s.Coprime q) (c : ℕ → ℚ) (w : ℕ → ℝ) (k V : ℕ) :
    (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d) =
      ∑ d ∈ Finset.Ioc 0 V with k.gcd q ∣ d, w d * jutilaGcdKernel S c k d := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd hnot
  rw [jutila_kernel_zero_of_gcd_not_dvd hS hSq c (Finset.mem_Ioc.mp hd).1
      (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hd, h⟩)),
    mul_zero]

/-- After reindexing the common conductor factor, the cutoff sum has length at most
`V / gcd k q`. The weight and kernel are evaluated at the corresponding multiples. -/
public theorem jutila_kernel_sum_conductor_quotient {S : Finset ℕ} {q k : ℕ}
    (hS : ∀ s ∈ S, Squarefree s) (hSq : ∀ s ∈ S, s.Coprime q) (c : ℕ → ℚ) (w : ℕ → ℝ) (V : ℕ)
    (hq : 0 < q) :
    (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d) =
      ∑ m ∈ Finset.Icc 1 (V / k.gcd q), w (k.gcd q * m) * jutilaGcdKernel S c k (k.gcd q * m) := by
  rw [jutila_kernel_sum_filter_gcd hS hSq c w]
  have he : Finset.Ioc 0 V = Finset.Icc 1 V := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]
  rw [he, Arithmetic.sum_multiples_eq_quotient (Nat.gcd_pos_of_pos_right k hq)]

/-- Bound the conductor-reindexed Graham moment in the zero count by explicit divisor sums.
Use the complete-row bound and the separate truncation correction at every squarefree index. -/
public theorem jutila_graham_moment_explicit_le {q R Z V : ℕ} (hq : 0 < q) (hR : 0 < R) (hZ : 0 < Z)
    (hZV : Z < V) :
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    let c (s : ℕ) : ℚ := (s : ℚ)⁻¹
    let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
    let K := (Finset.Icc 1 (R * V)).filter Squarefree
    let D := 2 * ∑ e ∈ q.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2
    (∑ k ∈ K,
        (k.totient : ℝ) *
          (∑ m ∈ Finset.Icc 1 (V / k.gcd q),
              w (k.gcd q * m) * jutilaGcdKernel S c k (k.gcd q * m)) ^
            2) ≤
      ∑ k ∈ K,
        (k.totient : ℝ) *
          ((∑ h ∈ (k / k.gcd q).divisors, 1 / ((k : ℝ) * h)) * D + jutilaTailCorrection q R V k) ^
            2 := by
  intro S c w K D
  have hsq (s : ℕ) (hs : s ∈ S) : Squarefree s := (Finset.mem_filter.mp hs).2.2.1
  have hcq (s : ℕ) (hs : s ∈ S) : s.Coprime q := (Finset.mem_filter.mp hs).2.2.2
  simp_rw [← jutila_kernel_sum_conductor_quotient hsq hcq c w V hq]
  refine (jutila_graham_moment_tail_le q R Z V hR K).trans ?_
  have hL : 0 < Real.log ((V : ℝ) / Z) :=
    Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hZ)).mpr (Nat.cast_lt.mpr hZV))
  have hw (d : ℕ) (hd : d ∈ Finset.Ioc 0 V) : |w d| ≤ 1 := by
    obtain ⟨hd₀, hdV⟩ := Finset.mem_Ioc.mp hd
    dsimp only [w]
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
    exact Arithmetic.abs_grahamWeight_le hZ hZV.le hd₀ hdV
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k.totient)
  apply pow_le_pow_left₀
  · exact
      add_nonneg (abs_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
          (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))))
  · have hsqk := (Finset.mem_filter.mp hk).2
    rw [← jutila_gcd_divisor_sum k q (Nat.pos_of_ne_zero hsqk.ne_zero)]
    exact
      add_le_add (jutila_complete_graham_row_le hq hsqk hZ hZV)
        (mul_le_mul_of_nonneg_left (jutila_tail_weight_le (Nat.pos_of_ne_zero hsqk.ne_zero) w hw)
          (inv_nonneg.mpr (Nat.cast_nonneg R)))

/-- Separate the squared complete coefficients from the squared truncation errors
and bound both by harmonic sums. The resulting estimate uses no row cardinality correction. -/
public theorem jutila_graham_moment_harmonic_le (q R Z V : ℕ) (hq : 0 < q) (hR : 0 < R) (hZ : 0 < Z)
    (hZV : Z < V) :
    let S := (Finset.range (R + 1)).filter (fun s ↦ 0 < s ∧ Squarefree s ∧ Nat.Coprime s q)
    let c (s : ℕ) : ℚ := (s : ℚ)⁻¹
    let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
    let K := (Finset.Icc 1 (R * V)).filter Squarefree
    let D := 2 * ∑ e ∈ q.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2
    let H := ∑ k ∈ Finset.Icc 1 (R * V), (k : ℝ)⁻¹
    (∑ k ∈ K,
        (k.totient : ℝ) *
          (∑ m ∈ Finset.Icc 1 (V / k.gcd q),
              w (k.gcd q * m) * jutilaGcdKernel S c k (k.gcd q * m)) ^
            2) ≤
      16 * D ^ 2 * H + 2 * ((∑ d ∈ Finset.Icc 1 V, (d : ℝ)⁻¹) ^ 4 * H ^ 9) := by
  intro S c w K D H
  have hsq (s : ℕ) (hs : s ∈ S) : Squarefree s := (Finset.mem_filter.mp hs).2.2.1
  have hcq (s : ℕ) (hs : s ∈ S) : s.Coprime q := (Finset.mem_filter.mp hs).2.2.2
  simp_rw [← jutila_kernel_sum_conductor_quotient hsq hcq c w V hq]
  let A (k : ℕ) := ∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d
  let B (k : ℕ) := ∑ d ∈ Finset.Ioc 0 V, w d * jutilaCompleteKernel q k d
  let a (k : ℕ) := ∑ h ∈ (k / k.gcd q).divisors, 1 / ((k : ℝ) * h)
  have hN : 0 < R * V := Nat.mul_pos hR (hZ.trans hZV)
  have hL : 0 < Real.log ((V : ℝ) / Z) :=
    Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hZ)).mpr (Nat.cast_lt.mpr hZV))
  have hw (d : ℕ) (hd : d ∈ Finset.Ioc 0 V) : |w d| ≤ 1 := by
    obtain ⟨hd₀, hdV⟩ := Finset.mem_Ioc.mp hd
    dsimp only [w]
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
    exact Arithmetic.abs_grahamWeight_le hZ hZV.le hd₀ hdV
  have hzero (d : ℕ) (hd : ¬Squarefree d) : w d = 0 := by
    simp only [w, Arithmetic.grahamWeight, Arithmetic.logMobiusWeight,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd, Int.cast_zero, zero_mul, ite_self,
      sub_self, zero_div]
  have htail := jutila_row_truncation_square_le q R V (R * V) hN w hw hzero
  have hmain : (∑ k ∈ K, (k.totient : ℝ) * (B k) ^ 2) ≤ D ^ 2 * (8 * H) := by
    calc
      _ ≤ ∑ k ∈ K, D ^ 2 * ((k.totient : ℝ) * (a k) ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        have hsqk := (Finset.mem_filter.mp hk).2
        have hb : |B k| ≤ a k * D := by
          dsimp only [a]
          rw [← jutila_gcd_divisor_sum k q (Nat.pos_of_ne_zero hsqk.ne_zero)]
          exact jutila_complete_graham_row_le hq hsqk hZ hZV
        calc
          _ ≤ (k.totient : ℝ) * (a k * D) ^ 2 := by
            rw [← sq_abs]
            exact
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (Nat.cast_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (jutila_complete_rows_square_le q hN) (sq_nonneg D)
  calc
    _ ≤ ∑ k ∈ K, (k.totient : ℝ) * (2 * (B k) ^ 2 + 2 * (A k - B k) ^ 2) := by
      apply Finset.sum_le_sum
      intro k _
      exact
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (B k - (A k - B k))])
          (Nat.cast_nonneg _)
    _ =
        2 * (∑ k ∈ K, (k.totient : ℝ) * (B k) ^ 2) +
          2 * (∑ k ∈ K, (k.totient : ℝ) * (A k - B k) ^ 2) :=
      by simp only [mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
    _ ≤ _ := by
      have h :=
        add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num only : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left htail (by norm_num only : (0 : ℝ) ≤ 2))
      refine h.trans_eq ?_
      change 2 * (D ^ 2 * (8 * H)) + 2 * ((∑ d ∈ Finset.Icc 1 V, (d : ℝ)⁻¹) ^ 4 * H ^ 9) = _
      ring

/-- Use normalized Graham weights in the separated-zero estimate. The rational approximation
preserves the detector cancellation. The common detector cutoffs allow the error to tend to zero. -/
public theorem jutila_box_count_le_graham {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hZ : 1 ≤ Z) (hZV : Z < V) {α δ T r : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hαγ : α ≤ 1 - δ)
    (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaBoxCutoffs q R Z (2 * (V : ℝ)) α δ T ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
              let c (k : ℕ) : ℚ := (k : ℚ)⁻¹
              let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
              let W :=
                (∑ k ∈ (Finset.Icc 1 (R * V)).filter Squarefree,
                      (k.totient : ℝ) *
                        (∑ m ∈ Finset.Icc 1 (V / k.gcd q),
                            w (k.gcd q * m) * jutilaGcdKernel S c k (k.gcd q * m)) ^
                          2) *
                    (∑ n ∈ Finset.Ioc Z U, jutilaSmoothSq α Y n) +
                  (jutilaGroupedMass S c (R * V) V w) ^ 2 * jutilaSmoothSq α Y (Z + 1)
              ∀ (H : DirichletCharacter ℂ q → Finset ℝ) (β : DirichletCharacter ℂ q → ℝ → ℝ),
                (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                  (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                  (∀ χ,
                    ∀ t ∈ H χ,
                      χ.IsPrimitive ∧
                        χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                  r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                    2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) *
                      (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
                      W := by
  intro S m
  obtain ⟨Y, U, hcut, hY, hU, hcount⟩ :=
    jutila_totient_count_of_mass hq hR (hZ.trans hZV.le) hZ
      (mul_nonneg zero_le_two (Nat.cast_nonneg V)) hα hδ hαγ hT hr
  refine ⟨Y, U, hcut, hY, hU, ?_⟩
  intro C c w W H β hH hsep hz
  let E :=
    ∑ k ∈ Finset.Icc 1 (R * V),
      ∑ i ∈ (S.sigma (fun r ↦ r.primeFactors.powerset)).product (Finset.Ioc 0 V) with
        (∏ p ∈ i.1.2, p).lcm i.2 = k, |((c i.1.1 * jutilaCorrCoeff i.1.1 1 i.1.2 : ℚ) : ℝ)|
  let F (ε : ℝ) :=
    2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) * (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
      ((∑ k ∈ Finset.Icc 1 (R * V),
            (k.totient : ℝ) *
              (|∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d| +
                  ε * ∑ d ∈ Finset.Ioc 0 V, |jutilaGcdKernel S c k d|) ^
                2) *
          (∑ n ∈ Finset.Ioc Z U, jutilaSmoothSq α Y n) +
        (jutilaGroupedMass S c (R * V) V w + ε * E) ^ 2 * jutilaSmoothSq α Y (Z + 1))
  have hf : Continuous F := by
    dsimp only [F]; fun_prop
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim : r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤ F 0 := by
    apply ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Set.Ioi 0)) hf.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds zero_lt_one : ∀ᶠ ε in nhds (0 : ℝ), ε < 1)] with
      ε hε hε₁
    obtain ⟨ξ, hξ, hsmall, hclose, hmass⟩ := exists_rat_graham_weight hZ hZV (Set.mem_Ioi.mp hε)
    have hmass' : (∑ d ∈ Finset.Ioc 0 V, |(ξ d : ℝ)|) ≤ 2 * (V : ℝ) := by
      rw [mul_comm (2 : ℝ)]
      exact hmass.trans (mul_le_mul_of_nonneg_left (by linarith only [hε₁]) (Nat.cast_nonneg V))
    have hm :=
      jutila_gcd_moment_le S c (R * V) V (fun d ↦ (ξ d : ℝ)) w (fun d hd ↦ (hclose d hd).le)
    have hweight := jutila_smooth_sq_nonneg α Y
    have hs : 0 ≤ ∑ n ∈ Finset.Ioc Z U, jutilaSmoothSq α Y n :=
      Finset.sum_nonneg fun n _ ↦ hweight n
    have hE :=
      add_le_add (mul_le_mul_of_nonneg_right hm hs)
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (jutila_grouped_mass_perturb S c (R * V) V (fun d ↦ (ξ d : ℝ)) w
              (fun d hd ↦ (hclose d hd).le))
            2)
          (hweight (Z + 1)))
    have hc := hcount ξ hξ hsmall hmass'
    dsimp only at hc
    refine (hc H β hH hsep hz).trans ?_
    dsimp only [F]
    apply mul_le_mul_of_nonneg_left _ (jutila_box_factor_nonneg (jutila_level_nonneg U q hT) _ _ _)
    exact hE
  have hsq (k : ℕ) (hk : k ∈ S) : Squarefree k := (Finset.mem_filter.mp hk).2.2.1
  have hmain := jutila_graham_squarefree_sum hsq c (R * V) Z V
  change
    (∑ k ∈ Finset.Icc 1 (R * V),
        (k.totient : ℝ) * (∑ d ∈ Finset.Ioc 0 V, w d * jutilaGcdKernel S c k d) ^ 2) =
      _ at hmain
  have hcq (k : ℕ) (hk : k ∈ S) : k.Coprime q := (Finset.mem_filter.mp hk).2.2.2
  dsimp only [W]
  simp_rw [← jutila_kernel_sum_conductor_quotient hsq hcq c w V (Nat.zero_lt_one.trans hq)]
  simpa only [F, zero_mul, add_zero, mul_one, sq_abs, hmain] using hlim

/-- Give a separated-zero estimate entirely in terms of divisor sums, the contour-selected
cutoffs, and explicit analytic weights. The integrated main weight is uniform in `U`. -/
public theorem jutila_box_count_le_explicit {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hZ : 1 ≤ Z) (hZV : Z < V) {α δ T r : ℝ} (hα : 1 / 2 < α) (hδ : 0 < δ)
    (hαγ : α ≤ 1 - δ) (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaBoxCutoffs q R Z (2 * (V : ℝ)) α δ T ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
              let D := 2 * ∑ e ∈ q.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2
              let L := ∑ k ∈ Finset.Icc 1 (R * V), (k : ℝ)⁻¹
              let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
              let W :=
                min
                      (16 * D ^ 2 * L +
                        2 *
                          ∑ k ∈ (Finset.Icc 1 (R * V)).filter Squarefree,
                            (k.totient : ℝ) * (jutilaTailCorrection q R V k) ^ 2)
                      (16 * D ^ 2 * L + 2 * ((∑ d ∈ Finset.Icc 1 V, (d : ℝ)⁻¹) ^ 4 * L ^ 9)) *
                    (((Z : ℝ) ^ (1 - 2 * α) / (2 * α - 1)) * Real.exp (-2 * ((Z : ℝ) / Y))) +
                  (jutilaGroupedMass S (fun k ↦ (k : ℚ)⁻¹) (R * V) V w) ^ 2 *
                    jutilaSmoothSq α Y (Z + 1)
              ∀ (H : DirichletCharacter ℂ q → Finset ℝ) (β : DirichletCharacter ℂ q → ℝ → ℝ),
                (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                  (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                  (∀ χ,
                    ∀ t ∈ H χ,
                      χ.IsPrimitive ∧
                        χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                  r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                    2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) *
                      (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
                      W := by
  intro S m
  have hα₀ : 0 < α := (by norm_num only : (0 : ℝ) < 1 / 2).trans hα
  obtain ⟨Y, U, hcut, hY, hU, hcount⟩ := jutila_box_count_le_graham hq hR hZ hZV hα₀ hδ hαγ hT hr
  refine ⟨Y, U, hcut, hY, hU, ?_⟩
  intro C D L w W H β hH hsep hz
  have hm :=
    jutila_graham_moment_explicit_le (Nat.zero_lt_one.trans hq) (Nat.zero_lt_one.trans_le hR)
      (Nat.zero_lt_one.trans_le hZ) hZV
  have hs :=
    jutila_smooth_sum_le (U := U) (Nat.zero_lt_one.trans_le hZ) hα (zero_lt_one.trans_le hY)
  dsimp only at hcount hm
  refine (hcount H β hH hsep hz).trans ?_
  dsimp only [W]
  apply mul_le_mul_of_nonneg_left _ (jutila_box_factor_nonneg (jutila_level_nonneg U q hT) _ _ _)
  apply add_le_add _ le_rfl
  have hN : 0 < R * V :=
    Nat.mul_pos (Nat.zero_lt_one.trans_le hR) (Nat.zero_lt_one.trans_le (hZ.trans hZV.le))
  have hh :=
    jutila_graham_moment_harmonic_le q R Z V (Nat.zero_lt_one.trans hq)
      (Nat.zero_lt_one.trans_le hR) (Nat.zero_lt_one.trans_le hZ) hZV
  have hmin := le_min (hm.trans (jutila_row_majorant_le q R V hN D)) hh
  exact
    mul_le_mul hmin hs (Finset.sum_nonneg fun n _ ↦ jutila_smooth_sq_nonneg α Y n)
      ((Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).trans hmin)

/-- Pass to normalized real Graham weights in the separated-zero count while
retaining the signed weighted rounding term in the finite quadratic form. -/
public theorem jutila_box_count_le_signed {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hZ : 1 ≤ Z) (hZV : Z < V) {α δ T r : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hαγ : α ≤ 1 - δ)
    (hT : 1 ≤ T) (hr : 0 < r) :
    let S := (Finset.range (R + 1)).filter (fun k ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k q)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaBoxCutoffs q R Z (2 * (V : ℝ)) α δ T ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              let C := 8 * Real.pi * (6 * U + 4 * (2 + q) * T)
              let D := Finset.Icc 1 (R * V)
              let c (k : ℕ) : ℚ := (k : ℚ)⁻¹
              let w (d : ℕ) := Arithmetic.grahamWeight Z V d / Real.log ((V : ℝ) / Z)
              let B := jutilaGroupedCoeff S c V w
              let W := jutilaSmoothSq α Y
              let E :=
                (∑ k ∈ D, (k.totient : ℝ) * (∑ d ∈ D with k ∣ d, B d / (d : ℝ)) ^ 2) *
                    (∑ n ∈ Finset.Ioc Z U, W n) +
                  ∑ v ∈ D, ∑ t ∈ D, B v * B t * jutilaMultipleError Z U W (v.lcm t)
              ∀ (H : DirichletCharacter ℂ q → Finset ℝ) (β : DirichletCharacter ℂ q → ℝ → ℝ),
                (∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) →
                  (∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) →
                  (∀ χ,
                    ∀ t ∈ H χ,
                      χ.IsPrimitive ∧
                        χ ≠ 1 ∧ χ.LFunction ⟨β χ t, t⟩ = 0 ∧ β χ t ∈ Set.Icc α (1 - δ)) →
                  r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤
                    2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) *
                      (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2) *
                      E := by
  intro S m
  obtain ⟨Y, U, hcut, hY, hU, hcount⟩ :=
    jutila_separated_count_of_mass hq hR (hZ.trans hZV.le) hZ
      (mul_nonneg zero_le_two (Nat.cast_nonneg V)) hα hδ hαγ hT hr
  refine ⟨Y, U, hcut, hY, hU, ?_⟩
  intro C D c w B W E H β hH hsep hz
  let C' := 2 * C * (1 + 2 * r ^ 2 * (Real.log U) ^ 2) * (1 + (1 - δ - α) ^ 2 * (Real.log U) ^ 2)
  let P (n : ℕ) := (jutilaWeightSum S c n : ℝ)
  let I (n : ℕ) := n.divisors ∩ Finset.Ioc 0 V
  let u (n : ℕ) := P n * ∑ d ∈ I n, w d
  let e (n : ℕ) := |P n| * ((I n).card : ℝ)
  let F (ε : ℝ) := C' * ∑ n ∈ Finset.Ioc Z U, (|u n| + ε * e n) ^ 2 * W n
  have hf : Continuous F := by
    dsimp only [F]; fun_prop
  have hC : 0 ≤ C := by exact jutila_level_nonneg _ _ hT
  have hC' : 0 ≤ C' := by exact jutila_box_factor_nonneg hC _ _ _
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim : r * (∑ χ, ((H χ).card : ℝ) * m ^ 2) ≤ F 0 := by
    apply ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Set.Ioi 0)) hf.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds zero_lt_one : ∀ᶠ ε in nhds (0 : ℝ), ε < 1)] with
      ε hε hε₁
    obtain ⟨ξ, hξ, hsmall, hclose, hmass⟩ := exists_rat_graham_weight hZ hZV (Set.mem_Ioi.mp hε)
    have hmass' : (∑ d ∈ Finset.Ioc 0 V, |(ξ d : ℝ)|) ≤ 2 * (V : ℝ) := by
      rw [mul_comm (2 : ℝ)]
      exact hmass.trans (mul_le_mul_of_nonneg_left (by linarith only [hε₁]) (Nat.cast_nonneg V))
    let v (n : ℕ) := P n * ∑ d ∈ I n, (ξ d : ℝ)
    let a (n : ℕ) : ℂ :=
      (jutilaWeightSum S c n : ℂ) * ((∑ d ∈ I n, ξ d : ℚ) : ℂ) *
        (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    have ha (n : ℕ) (hn : Z < n) : ‖realWeightedCoeff a α n‖ ^ 2 = (v n) ^ 2 * W n := by
      have hn₁ : 1 ≤ n := Nat.succ_le_iff.mpr ((Nat.zero_le Z).trans_lt hn)
      have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
      simp only [realWeightedCoeff, a, v, P, norm_mul, Complex.norm_ratCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), max_eq_right hn₁, W, jutilaSmoothSq]
      rw [mul_comm (-α), ← Real.rpow_def_of_pos hn₀]
      simp only [mul_pow, sq_abs]
      rw [← Real.exp_natCast_mul]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le, Nat.cast_ofNat]
      rw [show (2 : ℝ) * -((n : ℝ) / Y) = -2 * ((n : ℝ) / Y) by ring]
      simp only [Rat.cast_sum]
      ring_nf
    have hv (n : ℕ) : |v n| ≤ |u n| + ε * e n := by
      have ht := abs_add_le (u n) (v n - u n)
      rw [add_sub_cancel] at ht
      refine ht.trans (add_le_add le_rfl ?_)
      dsimp only [v, u, e]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, mul_left_comm ε]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ∑ d ∈ I n, |(ξ d : ℝ) - w d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ I n, ε := Finset.sum_le_sum fun d hd ↦ (hclose d (Finset.mem_inter.mp hd).2).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hs := jutila_sieve_energy_le (Z := Z) (U := U) (α := α) (γ := 1 - δ) (r := r) hC a
    have hc := hcount ξ hξ hsmall hmass' H β hH hsep hz
    dsimp only at hc hs
    refine (hc.trans hs).trans ?_
    change C' * _ ≤ C' * _
    apply mul_le_mul_of_nonneg_left _ hC'
    apply Finset.sum_le_sum
    intro n hn
    rw [ha n (Finset.mem_Ioc.mp hn).1, ← sq_abs (v n)]
    exact
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hv n) 2)
        (jutila_smooth_sq_nonneg α Y n)
  have hS : S ⊆ (Finset.Icc 1 R).filter Squarefree := by
    intro k hk
    obtain ⟨hupper, hpos, hsq, _⟩ := Finset.mem_filter.mp hk
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hupper)⟩, hsq⟩
  have hE : (∑ n ∈ Finset.Ioc Z U, (u n) ^ 2 * W n) = E :=
    jutila_detector_energy_signed_eq hS c V Z U w α Y
  change _ ≤ C' * E
  simpa only [F, zero_mul, add_zero, sq_abs, hE] using hlim

/-- Finite weighted Halász inequality in Gram form. Choose phases aligning the
detector values and apply Cauchy–Schwarz with the positive coefficient weights. -/
public theorem jutila_weighted_halasz {ι κ : Type*} (J : Finset ι) (N : Finset κ) (a : κ → ℂ)
    (f : ι → κ → ℂ) (b : κ → ℝ) (hb : ∀ n ∈ N, 0 < b n) :
    ∃ η : ι → ℂ,
      (∀ j, ‖η j‖ = 1) ∧
        (∑ j ∈ J, ‖∑ n ∈ N, a n * f j n‖) ^ 2 ≤
          (∑ n ∈ N, ‖a n‖ ^ 2 / b n) * ∑ n ∈ N, b n * ‖∑ j ∈ J, η j * f j n‖ ^ 2 := by
  let L (j : ι) := ∑ n ∈ N, a n * f j n
  let η (j : ι) : ℂ := if L j = 0 then 1 else (‖L j‖ : ℂ) / L j
  have hη (j : ι) : ‖η j‖ = 1 := by
    dsimp only [η]
    by_cases hj : L j = 0
    · rw [ite_eq_left hj, norm_one]
    · rw [ite_eq_right hj, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hj)]
  have hphase (j : ι) : η j * L j = (‖L j‖ : ℂ) := by
    dsimp only [η]
    by_cases hj : L j = 0
    · rw [ite_eq_left hj, hj, norm_zero, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right hj, div_mul_cancel₀ _ hj]
  refine ⟨η, hη, ?_⟩
  let u (n : κ) := ∑ j ∈ J, η j * f j n
  have he : ((∑ j ∈ J, ‖L j‖ : ℝ) : ℂ) = ∑ n ∈ N, a n * u n := by
    rw [Complex.ofReal_sum]
    simp_rw [← hphase]
    dsimp only [L, u]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (η j)]
  have hs : (∑ j ∈ J, ‖L j‖) ≤ ∑ n ∈ N, ‖a n‖ * ‖u n‖ := by
    have he' := congrArg (fun z : ℂ ↦ ‖z‖) he
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at he'
    rw [he']
    simpa only [norm_mul] using norm_sum_le N (fun n ↦ a n * u n)
  let x (n : κ) := ‖a n‖ / Real.sqrt (b n)
  let y (n : κ) := Real.sqrt (b n) * ‖u n‖
  have hxy : (∑ n ∈ N, ‖a n‖ * ‖u n‖) = ∑ n ∈ N, x n * y n := by
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [x, y]
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (hb n hn)).ne']
  have hx : (∑ n ∈ N, x n ^ 2) = ∑ n ∈ N, ‖a n‖ ^ 2 / b n := by
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [x]
    rw [div_pow, Real.sq_sqrt (hb n hn).le]
  have hy : (∑ n ∈ N, y n ^ 2) = ∑ n ∈ N, b n * ‖u n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [y]
    rw [mul_pow, Real.sq_sqrt (hb n hn).le]
  rw [hxy] at hs
  exact
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hs 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq N x y).trans_eq (by rw [hx, hy]))

/-- Extend the finite Halász bound to a summable Gram form on all coefficient
indices. The detector polynomial remains finite, but the Gram kernel uses a full series. -/
public theorem jutila_weighted_halasz_tsum {ι κ : Type*} (J : Finset ι) (N : Finset κ) (a : κ → ℂ)
    (f : ι → κ → ℂ) (b : κ → ℝ) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n ∈ N, 0 < b n)
    (hs : ∀ j ∈ J, ∀ k ∈ J, Summable (fun n ↦ (b n : ℂ) * f j n * (starRingEnd ℂ) (f k n))) :
    ∃ η : ι → ℂ,
      (∀ j, ‖η j‖ = 1) ∧
        (∑ j ∈ J, ‖∑ n ∈ N, a n * f j n‖) ^ 2 ≤
          (∑ n ∈ N, ‖a n‖ ^ 2 / b n) *
            (∑ j ∈ J,
                ∑ k ∈ J,
                  η j * (starRingEnd ℂ) (η k) *
                    ∑' n, (b n : ℂ) * f j n * (starRingEnd ℂ) (f k n)).re := by
  obtain ⟨η, hη, hfin⟩ := jutila_weighted_halasz J N a f b hp
  refine ⟨η, hη, hfin.trans ?_⟩
  let u (n : κ) := ∑ j ∈ J, η j * f j n
  let g (j k : ι) (n : κ) := (b n : ℂ) * f j n * (starRingEnd ℂ) (f k n)
  let z (j k : ι) := η j * (starRingEnd ℂ) (η k)
  have he (n : κ) : ((b n * ‖u n‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ J, ∑ k ∈ J, z j k * g j k n := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    dsimp only [u, z, g]
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    ring
  have hpair (j k : ι) (hj : j ∈ J) (hk : k ∈ J) : Summable (fun n ↦ z j k * g j k n) :=
    (hs j hj k hk).mul_left _
  have hsum : Summable (fun n ↦ b n * ‖u n‖ ^ 2) := by
    apply Complex.summable_ofReal.mp
    simp only [he]
    exact summable_sum (s := J) fun j hj ↦ summable_sum (s := J) fun k hk ↦ hpair j k hj hk
  have hinf : (∑' n, b n * ‖u n‖ ^ 2) = (∑ j ∈ J, ∑ k ∈ J, z j k * ∑' n, g j k n).re := by
    have hcast : ((∑' n, b n * ‖u n‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ J, ∑ k ∈ J, z j k * ∑' n, g j k n := by
      rw [Complex.ofReal_tsum]
      simp only [he]
      rw [Summable.tsum_finsetSum (fun j hj ↦ summable_sum (s := J) fun k hk ↦ hpair j k hj hk)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Summable.tsum_finsetSum (fun k hk ↦ hpair j k hj hk)]
      exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
    exact congrArg Complex.re hcast
  apply
    mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun n hn ↦ div_nonneg (sq_nonneg _) (hp n hn).le)
  rw [← hinf]
  exact hsum.sum_le_tsum N (fun n _ ↦ mul_nonneg (hb n) (sq_nonneg _))

/-- The two-scale weight used in the Halász inequality. The exponential
difference vanishes to first order at zero and decays at the upper scale. -/
@[expose]
public noncomputable def jutilaHalaszWeight (M N : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-(n : ℝ) / N) - Real.exp (-(n : ℝ) / M)) / (n : ℝ)

/-- The two-scale Halász weight is positive at each positive index when the
upper smoothing scale is strictly larger than the lower scale. -/
public theorem jutila_halasz_weight_pos {M N : ℝ} (hM : 0 < M) (hMN : M < N) {n : ℕ} (hn : 0 < n) :
    0 < jutilaHalaszWeight M N n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi : (n : ℝ) / N < (n : ℝ) / M := div_lt_div_of_pos_left hnR hM hMN
  exact
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by simpa only [neg_div] using neg_lt_neg hi))) hnR

/-- Apply the two-scale Halász weight to the joint pseudocharacter detector.
The common pseudocharacter factor enters the Gram form, while the coefficient
energy depends only on the cutoff coefficients. -/
public theorem jutila_halasz_detector {ι : Type*} {q : ℕ} [NeZero q] (J : Finset ι) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ : ι → DirichletCharacter ℂ q) (s : ι → ℂ) (a : ℕ → ℂ) (Z U : ℕ) {M N : ℝ}
    (hM : 0 < M) (hMN : M < N) :
    let I := Finset.Ioc Z U
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let f (j : ι) (n : ℕ) := P n * χ j n * (n : ℂ) ^ (-s j)
    let b := jutilaHalaszWeight M N
    ∃ η : ι → ℂ,
      (∀ j, ‖η j‖ = 1) ∧
        (∑ j ∈ J, ‖∑ n ∈ I, a n * f j n‖) ^ 2 ≤
          (∑ n ∈ I, ‖a n‖ ^ 2 / b n) * ∑ n ∈ I, b n * ‖∑ j ∈ J, η j * f j n‖ ^ 2 := by
  intro I P f b
  exact
    jutila_weighted_halasz J I a f b fun _ hn ↦
      jutila_halasz_weight_pos hM hMN ((Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1)

/-- The Gram terms for the Dirichlet detector are absolutely summable on the
closed right half-plane because the two-scale weight is bounded by a geometric sequence. -/
private theorem jutila_halasz_gram_summable {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) {s t : ℂ} (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) {M N : ℝ} (hM : 0 < M)
    (hMN : M < N) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    Summable
      (fun n ↦
        (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
          (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) := by
  intro P
  let C := ∑ r ∈ S, |(c r : ℝ)| * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
  have hP (n : ℕ) : ‖P n‖ ≤ C := by
    dsimp only [P, C]
    rw [jutilaWeightSum_eq_sum, Rat.cast_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [Rat.cast_mul, norm_mul, Complex.norm_ratCast]
    exact mul_le_mul_of_nonneg_left (norm_jutilaWeight_le r n) (abs_nonneg _)
  have hC : 0 ≤ C := (norm_nonneg (P 0)).trans (hP 0)
  have hab (n : ℕ) (hn : 0 < n) (ξ : DirichletCharacter ℂ q) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖P n * ξ n * (n : ℂ) ^ (-z)‖ ≤ C := by
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow : ‖(n : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (neg_nonpos.mpr hz)
    calc
      _ ≤ ‖P n * ξ n‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hpow
      _ ≤ _ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (ξ.norm_le_one _)).trans (hP n)
  let x := Real.exp (-1 / N)
  have hx : x < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num only) (hM.trans hMN))
  have hgeom : Summable (fun n : ℕ ↦ C ^ 2 * x ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hx).mul_left _
  apply Summable.of_norm_bounded hgeom
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [jutilaHalaszWeight, Nat.cast_zero, div_zero, Complex.ofReal_zero, zero_mul,
      norm_zero, pow_zero, mul_one, sq_nonneg]
  have hb := (jutila_halasz_weight_pos hM hMN hn).le
  have hb' : jutilaHalaszWeight M N n ≤ x ^ n := by
    dsimp only [jutilaHalaszWeight, x]
    rw [← Real.exp_natCast_mul, show (n : ℝ) * (-1 / N) = -(n : ℝ) / N by ring]
    have he : Real.exp (-(n : ℝ) / M) ≤ Real.exp (-(n : ℝ) / N) := by
      rw [neg_div, neg_div]
      exact
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hM hMN.le))
    exact
      (div_le_self (sub_nonneg.mpr he) (Nat.one_le_cast.mpr hn)).trans
        (sub_le_self _ (Real.exp_pos _).le)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
  calc
    _ ≤ x ^ n * C * C :=
      mul_le_mul
        (mul_le_mul hb' (hab n hn χ s hs) (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
        (hab n hn ψ t ht) (norm_nonneg _) (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hC)
    _ = _ := by ring

/-- Apply Halász to the finite detector with the full two-scale Dirichlet
Gram series. The right-half-plane condition guarantees convergence of every entry. -/
public theorem jutila_halasz_detector_tsum {ι : Type*} {q : ℕ} [NeZero q] (J : Finset ι)
    (S : Finset ℕ) (c : ℕ → ℚ) (χ : ι → DirichletCharacter ℂ q) (s : ι → ℂ)
    (hs : ∀ j ∈ J, 0 ≤ (s j).re) (a : ℕ → ℂ) (Z U : ℕ) {M N : ℝ} (hM : 0 < M) (hMN : M < N) :
    let I := Finset.Ioc Z U
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let f (j : ι) (n : ℕ) := P n * χ j n * (n : ℂ) ^ (-s j)
    let b := jutilaHalaszWeight M N
    ∃ η : ι → ℂ,
      (∀ j, ‖η j‖ = 1) ∧
        (∑ j ∈ J, ‖∑ n ∈ I, a n * f j n‖) ^ 2 ≤
          (∑ n ∈ I, ‖a n‖ ^ 2 / b n) *
            (∑ j ∈ J,
                ∑ k ∈ J,
                  η j * (starRingEnd ℂ) (η k) *
                    ∑' n, (b n : ℂ) * f j n * (starRingEnd ℂ) (f k n)).re := by
  intro I P f b
  have hpos : ∀ n ∈ I, 0 < b n := fun _ hn ↦
    jutila_halasz_weight_pos hM hMN ((Nat.zero_le Z).trans_lt (Finset.mem_Ioc.mp hn).1)
  have hb (n : ℕ) : 0 ≤ b n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · dsimp only [b, jutilaHalaszWeight]
      rw [Nat.cast_zero, div_zero]
    · exact (jutila_halasz_weight_pos hM hMN hn).le
  exact
    jutila_weighted_halasz_tsum J I a f b hb hpos fun j hj k hk ↦
      jutila_halasz_gram_summable S c (χ j) (χ k) (hs j hj) (hs k hk) hM hMN

/-- The finite correlation factor in the Dirichlet series for the squared
aggregate pseudocharacter. -/
@[expose]
public noncomputable def jutilaHalaszCorrelation {q : ℕ} (S : Finset ℕ) (c : ℕ → ℚ)
    (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑ r ∈ S,
    ∑ s ∈ S,
      ((c r * c s : ℚ) : ℂ) *
        ∑ U ∈ (r.primeFactors ∪ s.primeFactors).powerset,
          (jutilaCorrCoeff r s U : ℂ) * χ ((∏ p ∈ U, p : ℕ) : ZMod q) / ((∏ p ∈ U, p : ℕ) : ℂ) ^ z

/-- Expand the squared aggregate pseudocharacter into pairs and factor the
series on the right of absolute convergence. -/
public theorem jutila_halasz_correlation_hasSum {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * (jutilaWeightSum S c n : ℂ) ^ 2) z
      (jutilaHalaszCorrelation S c χ z * χ.LFunction z) := by
  let F (r s n : ℕ) : ℂ :=
    ((c r * c s : ℚ) : ℂ) * (χ n * ((jutilaWeight r n * jutilaWeight s n : ℚ) : ℂ))
  have h (r s : ℕ) := LSeriesHasSum.smul ((c r * c s : ℚ) : ℂ) (jutila_correlation_hasSum χ r s hz)
  have ht := LSeriesHasSum.sum (S := S) (fun r _ ↦ LSeriesHasSum.sum (S := S) (fun s _ ↦ h r s))
  simp only [← mul_assoc, ← Finset.sum_mul] at ht
  apply (LSeriesHasSum_congr z _ (f := ∑ r ∈ S, ∑ s ∈ S, F r s) ?_).mp ht
  intro n _
  simp only [F, Finset.sum_apply, jutilaWeightSum_eq_sum, Rat.cast_sum, pow_two, Finset.mul_sum,
    Rat.cast_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Right-line Mellin representation of the full two-scale correlation series.
The finite pseudocharacter factor remains inside the contour integral. -/
public theorem jutila_halasz_correlation_right_line {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : 0 ≤ z.re) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    let f (n : ℕ) := χ n * (jutilaWeightSum S c n : ℂ) ^ 2
    let K (u : ℂ) := jutilaHalaszCorrelation S c χ u * χ.LFunction u
    let F (Y : ℝ) :=
      Analysis.inverseMellin (fun u ↦ Complex.Gamma u * ((Y : ℂ) ^ u * K (1 + z + u))) 1 1
    (∑' n,
        LSeries.term f (1 + z) n *
          ((Real.exp (-(((max 1 n : ℕ) : ℝ) / N)) - Real.exp (-(((max 1 n : ℕ) : ℝ) / M))) : ℂ)) =
      F N - F M := by
  intro f K F
  have hz₁ : 1 < (1 + z + 1 : ℂ).re := by
    rw [Complex.add_re, Complex.add_re, Complex.one_re]
    linarith only [hz]
  have hs : LSeriesSummable f (1 + z + 1) := (jutila_halasz_correlation_hasSum S c χ hz₁).summable
  have hline (Y : ℝ) (hY : 0 < Y) :
    F Y = ∑' n, LSeries.term f (1 + z) n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ) := by
    rw [← cgl_gamma_right_line f (1 + z) hY zero_lt_one hs]
    unfold F Analysis.inverseMellin
    congr 1
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    let u : ℂ := 1 + Complex.I * t
    have hu : 1 < (1 + z + u).re := by
      dsimp only [u]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, add_zero]
      linarith only [hz]
    have he : LSeries f (1 + z + u) = K (1 + z + u) :=
      (jutila_halasz_correlation_hasSum S c χ hu).LSeries_eq
    change
      (Complex.Gamma u * ((Y : ℂ) ^ u * K (1 + z + u))) * _ =
        (Complex.Gamma u * ((Y : ℂ) ^ u * LSeries f (1 + z + u))) * _
    rw [he]
  rw [hline N hN, hline M hM, ←
    (jutila_smoothed_term_summable hN hs).tsum_sub (jutila_smoothed_term_summable hM hs)]
  exact tsum_congr fun n ↦ by rw [mul_sub]

/-- The Gram entry is the correlation series for the quotient character.
The spectral argument is the sum of the first point and the conjugate of the second. -/
public theorem jutila_halasz_gram_eq_series {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (M N : ℝ) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let f (n : ℕ) := (χ * ψ⁻¹) n * (P n) ^ 2
    (∑' n,
        (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
          (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) =
      ∑' n,
        LSeries.term f (1 + (s + (starRingEnd ℂ) t)) n *
          ((Real.exp (-(((max 1 n : ℕ) : ℝ) / N)) - Real.exp (-(((max 1 n : ℕ) : ℝ) / M))) :
            ℂ) := by
  intro P f
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp only [hn, jutilaHalaszWeight, Nat.cast_zero, div_zero, Complex.ofReal_zero, zero_mul,
      LSeries.term_zero]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hψ : (starRingEnd ℂ) (ψ n) = ψ⁻¹ n := by
    by_cases hu : IsUnit (n : ZMod q)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu, MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (ψ.unit_norm_eq_one u)]
    · rw [MulChar.map_nonunit ψ hu, MulChar.map_nonunit ψ⁻¹ hu, map_zero]
  have hP : (starRingEnd ℂ) (P n) = P n := by
    dsimp only [P]; rw [map_ratCast]
  have hbase : (starRingEnd ℂ) (n : ℂ) = (n : ℂ) := map_natCast _ _
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_pos.ne
  have hp : (starRingEnd ℂ) ((n : ℂ) ^ (-t)) = (n : ℂ) ^ (-(starRingEnd ℂ) t) := by
    have he := Complex.conj_cpow (n : ℂ) (-(starRingEnd ℂ) t) harg
    rw [hbase, map_neg, Complex.conj_conj] at he
    exact he.symm
  rw [map_mul, map_mul, hP, hψ, hp, LSeries.term_of_ne_zero hn]
  dsimp only [f, jutilaHalaszWeight]
  rw [MulChar.mul_apply, max_eq_right (Nat.one_le_iff_ne_zero.mpr hn)]
  rw [Complex.cpow_add 1 _ hnC, Complex.cpow_one, Complex.cpow_add s _ hnC, Complex.cpow_neg,
    Complex.cpow_neg]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

/-- The Gram entry admits a right-line Mellin formula for the quotient character.
This is the starting contour for shifting the off-diagonal entries. -/
public theorem jutila_halasz_gram_right_line {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) {M N : ℝ} (hM : 0 < M)
    (hN : 0 < N) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let ξ := χ * ψ⁻¹
    let z := s + (starRingEnd ℂ) t
    let K (u : ℂ) := jutilaHalaszCorrelation S c ξ u * ξ.LFunction u
    let F (Y : ℝ) :=
      Analysis.inverseMellin (fun u ↦ Complex.Gamma u * ((Y : ℂ) ^ u * K (1 + z + u))) 1 1
    (∑' n,
        (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
          (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) =
      F N - F M := by
  intro P ξ z K F
  have hz : 0 ≤ z.re := by
    dsimp only [z]
    rw [Complex.add_re, Complex.conj_re]
    exact add_nonneg hs ht
  rw [jutila_halasz_gram_eq_series]
  exact jutila_halasz_correlation_right_line S c ξ z hz hM hN

/-- Regularized gamma kernel for the difference of two smoothing scales.
The divided difference supplies the value at the origin. -/
@[expose]
public noncomputable def jutilaHalaszMellin (M N : ℝ) (u : ℂ) : ℂ :=
  Complex.Gamma (u + 1) * dslope (fun v : ℂ ↦ (N : ℂ) ^ v - (M : ℂ) ^ v) 0 u

/-- Away from the origin the regularized kernel agrees with the original
difference of the two gamma factors. -/
public theorem jutila_halasz_mellin_eq (M N : ℝ) {u : ℂ} (hu : u ≠ 0) :
    jutilaHalaszMellin M N u = Complex.Gamma u * ((N : ℂ) ^ u - (M : ℂ) ^ u) := by
  rw [jutilaHalaszMellin, dslope_of_ne _ hu, slope_def_field]
  simp only [Complex.cpow_zero, sub_self, sub_zero]
  rw [Complex.Gamma_add_one _ hu]
  calc
    _ = Complex.Gamma u * (u * (((N : ℂ) ^ u - (M : ℂ) ^ u) / u)) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ hu]

/-- For positive smoothing scales and a nonzero Mellin variable, the triangle
inequality separates scale decay from the Gamma factor on the shifted line. -/
public theorem norm_jutilaHalaszMellin_le {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {u : ℂ} (hu : u ≠ 0) :
    ‖jutilaHalaszMellin M N u‖ ≤ ‖Complex.Gamma u‖ * (N ^ u.re + M ^ u.re) := by
  rw [jutila_halasz_mellin_eq M N hu, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hN, Complex.norm_cpow_eq_rpow_re_of_pos hM]

/-- At the origin the regularized kernel is the logarithmic separation of the
two smoothing scales. This is the value used at a coincident principal pole. -/
public theorem jutila_halasz_mellin_zero {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    jutilaHalaszMellin M N 0 = (Real.log N - Real.log M : ℝ) := by
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  let : NeZero (M : ℂ) := ⟨hMc⟩
  let : NeZero (N : ℂ) := ⟨hNc⟩
  rw [jutilaHalaszMellin, zero_add, Complex.Gamma_one, one_mul, dslope_same]
  change deriv ((fun v : ℂ ↦ (N : ℂ) ^ v) - fun v : ℂ ↦ (M : ℂ) ^ v) 0 = _
  rw [deriv_sub (differentiable_const_cpow_of_neZero _).differentiableAt
      (differentiable_const_cpow_of_neZero _).differentiableAt,
    Complex.deriv_const_cpow_id, Complex.deriv_const_cpow_id]
  simp only [Complex.cpow_zero, mul_one, ← Complex.ofReal_log hM.le, ← Complex.ofReal_log hN.le,
    Complex.ofReal_sub]

/-- The removable gamma pole at the origin leaves an analytic kernel on the
half-plane to the right of the first negative integer. -/
public theorem jutila_halasz_mellin_analytic {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {u : ℂ}
    (hu : -1 < u.re) : AnalyticAt ℂ (jutilaHalaszMellin M N) u := by
  let : NeZero (M : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hM.ne'⟩
  let : NeZero (N : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hN.ne'⟩
  have hd : Differentiable ℂ (fun v : ℂ ↦ (N : ℂ) ^ v - (M : ℂ) ^ v) :=
    (differentiable_const_cpow_of_neZero _).sub (differentiable_const_cpow_of_neZero _)
  have hg : AnalyticAt ℂ (fun v : ℂ ↦ Complex.Gamma (v + 1)) u := by
    apply DifferentiableOn.analyticAt (s := {v : ℂ | -1 < v.re})
    · intro v hv
      have hne (n : ℕ) : v + 1 ≠ -(n : ℂ) := by
        intro hn
        have he := congrArg Complex.re hn
        simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at he
        have hv' : -1 < v.re := hv
        linarith only [he, hv', Nat.cast_nonneg (α := ℝ) n]
      exact
        ((Complex.differentiableAt_Gamma (v + 1) hne).comp v
            (differentiableAt_id.add_const (1 : ℂ))).differentiableWithinAt
    · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu
  exact hg.mul ((hd.analyticAt u).dslope 0)

/-- The finite correlation factor is entire, since each divisor in it is
a product of positive primes. -/
public theorem differentiable_jutilaHalaszCorrelation {q : ℕ} (S : Finset ℕ) (c : ℕ → ℚ)
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (jutilaHalaszCorrelation S c χ) := by
  unfold jutilaHalaszCorrelation
  apply Differentiable.fun_sum
  intro r _
  apply Differentiable.fun_sum
  intro s _
  apply (differentiable_const _).mul
  apply Differentiable.fun_sum
  intro U hU
  have hd : (0 : ℕ) < ∏ p ∈ U, p :=
    Finset.prod_pos fun p hp ↦
      ((Finset.mem_union.mp (Finset.mem_powerset.mp hU hp)).elim
          (@Nat.prime_of_mem_primeFactors r p) (@Nat.prime_of_mem_primeFactors s p)).pos
  have hdC : (((∏ p ∈ U, p : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let : NeZero (((∏ p ∈ U, p : ℕ) : ℂ)) := ⟨hdC⟩
  exact
    Differentiable.div (differentiable_const _) (differentiable_const_cpow_of_neZero _)
      (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hdC))

/-- There are no poles of the regularized nonprincipal Gram integrand to the
right of the first negative integer. The remaining task for a contour shift is decay. -/
public theorem jutila_halasz_offdiag_analytic {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (z : ℂ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {u : ℂ}
    (hu : -1 < u.re) :
    AnalyticAt ℂ
      (fun v ↦
        jutilaHalaszMellin M N v *
          (jutilaHalaszCorrelation S c χ (1 + z + v) * χ.LFunction (1 + z + v)))
      u := by
  have hK :
    Differentiable ℂ
      (fun v ↦ jutilaHalaszCorrelation S c χ (1 + z + v) * χ.LFunction (1 + z + v)) :=
    ((differentiable_jutilaHalaszCorrelation S c χ).comp
          ((differentiable_const _).add differentiable_id)).mul
      ((DirichletCharacter.differentiable_LFunction hne).comp
        ((differentiable_const _).add differentiable_id))
  exact (jutila_halasz_mellin_analytic hM hN hu).mul (hK.analyticAt u)

/-- Combine the two right-line integrals into the single regular kernel.
Integrability of the two scale terms justifies subtraction under the integral. -/
public theorem jutila_halasz_inverseMellin_sub (M N : ℝ) (K : ℂ → ℂ) {c : ℝ} (hc : 0 < c)
    (hM :
      MeasureTheory.Integrable
        (fun t : ℝ ↦
          let u : ℂ := (c : ℂ) + Complex.I * t
          Complex.Gamma u * ((M : ℂ) ^ u * K u)))
    (hN :
      MeasureTheory.Integrable
        (fun t : ℝ ↦
          let u : ℂ := (c : ℂ) + Complex.I * t
          Complex.Gamma u * ((N : ℂ) ^ u * K u))) :
    Analysis.inverseMellin (fun u ↦ Complex.Gamma u * ((N : ℂ) ^ u * K u)) c 1 -
        Analysis.inverseMellin (fun u ↦ Complex.Gamma u * ((M : ℂ) ^ u * K u)) c 1 =
      Analysis.inverseMellin (fun u ↦ jutilaHalaszMellin M N u * K u) c 1 := by
  unfold Analysis.inverseMellin
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
  rw [← mul_sub, ← MeasureTheory.integral_sub hN hM]
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let u : ℂ := (c : ℂ) + Complex.I * t
  have hu : u ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at he
    exact hc.ne' he
  change
    Complex.Gamma u * ((N : ℂ) ^ u * K u) - Complex.Gamma u * ((M : ℂ) ^ u * K u) =
      jutilaHalaszMellin M N u * K u
  rw [jutila_halasz_mellin_eq M N hu]
  ring

/-- Replace the difference of right-line Gram integrals by the regular
two-scale kernel, ready for contour displacement. -/
public theorem jutila_halasz_gram_regular_line {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) {M N : ℝ} (hM : 0 < M)
    (hN : 0 < N) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let ξ := χ * ψ⁻¹
    let z := s + (starRingEnd ℂ) t
    let K (u : ℂ) := jutilaHalaszCorrelation S c ξ (1 + z + u) * ξ.LFunction (1 + z + u)
    let g (Y : ℝ) (v : ℝ) :=
      let u : ℂ := 1 + Complex.I * v
      Complex.Gamma u * ((Y : ℂ) ^ u * K u)
    MeasureTheory.Integrable (g M) →
      MeasureTheory.Integrable (g N) →
      (∑' n,
          (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
            (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) =
        Analysis.inverseMellin (fun u ↦ jutilaHalaszMellin M N u * K u) 1 1 := by
  intro P ξ z K g hMi hNi
  exact
    (jutila_halasz_gram_right_line S c χ ψ s t hs ht hM hN).trans
      (jutila_halasz_inverseMellin_sub M N K zero_lt_one hMi hNi)

/-- On the closed right half-plane the finite correlation factor has a
height-independent bound given by the absolute mass of its divisor coefficients. -/
public theorem norm_jutilaHalaszCorrelation_le {q : ℕ} (S : Finset ℕ) (c : ℕ → ℚ)
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖jutilaHalaszCorrelation S c χ z‖ ≤
      ∑ r ∈ S,
        ∑ s ∈ S,
          ‖((c r * c s : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ s.primeFactors).powerset, ‖(jutilaCorrCoeff r s U : ℂ)‖ := by
  unfold jutilaHalaszCorrelation
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U hU ↦ ?_)
  let d := ∏ p ∈ U, p
  have hd : 0 < d :=
    Finset.prod_pos fun p hp ↦
      ((Finset.mem_union.mp (Finset.mem_powerset.mp hU hp)).elim
          (@Nat.prime_of_mem_primeFactors r p) (@Nat.prime_of_mem_primeFactors s p)).pos
  have hd₁ : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hpow : 1 ≤ ‖(d : ℂ) ^ z‖ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hd₁)]
    exact Real.one_le_rpow hd₁ hz
  change ‖(jutilaCorrCoeff r s U : ℂ) * χ d / (d : ℂ) ^ z‖ ≤ _
  rw [norm_div, norm_mul]
  exact
    (div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpow).trans
      (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _))

/-- The regular two-scale kernel decays to fourth order on any strip between
a line strictly to the right of minus one and the line at one. -/
public theorem jutila_halasz_mellin_strip_le {M N d : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) :
    ∃ C : ℝ,
      0 ≤ C ∧ ∀ u : ℂ, u.re ∈ Set.Icc d 1 → ‖jutilaHalaszMellin M N u‖ ≤ C / (1 + ‖u‖ ^ 2) ^ 2 := by
  let S := (Complex.re ⁻¹' Set.Icc d 1) ∩ Metric.closedBall (0 : ℂ) 2
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_left (isClosed_Icc.preimage Complex.continuous_re)
  have hc : ContinuousOn (jutilaHalaszMellin M N) S := fun u hu ↦
    (jutila_halasz_mellin_analytic (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hN)
        (hd.trans_le hu.1.1)).continuousAt.continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := hS.exists_bound_of_continuousOn hc
  have hG : ContinuousOn Real.Gamma (Set.Icc (d + 5) 6) := by
    intro x hx
    exact
      (Real.differentiableAt_Gamma (s := x)
          (fun n e ↦ by
            linarith only [hx.1, hd, e,
              Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  have hNM := add_nonneg (zero_le_one.trans hN) (zero_le_one.trans hM)
  have hG₀ := mul_nonneg (abs_nonneg G) hNM
  refine
    ⟨25 * (|C₀| + |G| * (N + M)), mul_nonneg (by norm_num only) (add_nonneg (abs_nonneg _) hG₀), ?_⟩
  intro u hu
  have hden₀ : 0 < (1 + ‖u‖ ^ 2) ^ 2 :=
    pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _
  have hre : |u.re| ≤ 1 := abs_le.mpr ⟨hd.le.trans hu.1, hu.2⟩
  have hnorm := (Complex.norm_le_abs_re_add_abs_im u).trans (add_le_add hre le_rfl)
  by_cases ht : 1 ≤ |u.im|
  · let t := |u.im|
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    have him : u.im ≠ 0 := abs_pos.mp ht₀
    have hu₀ : u ≠ 0 := fun h ↦ him (by rw [h, Complex.zero_im])
    have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
    have hnorm' : ‖u‖ ≤ 2 * t := hnorm.trans (by linarith only [ht])
    have hden : (1 + ‖u‖ ^ 2) ^ 2 ≤ 25 * t ^ 4 := by
      have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm' 2
      have hs' : 1 + ‖u‖ ^ 2 ≤ 5 * t ^ 2 := by nlinarith only [hs, ht₂]
      have hh := pow_le_pow_left₀ (add_nonneg zero_le_one (sq_nonneg _)) hs' 2
      exact hh.trans_eq (by ring)
    have hg : ‖Complex.Gamma (u + 1)‖ ≤ |G| / t ^ 4 := by
      have h :=
        Analysis.norm_Gamma_le_im_fourth (s := u + 1)
          (by
            rw [Complex.add_re, Complex.one_re]; linarith only [hd, hu.1])
          (by simpa only [Complex.add_im, Complex.one_im, add_zero] using him)
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
        add_assoc, show (1 + 4 : ℝ) = 5 by norm_num only] at h
      have hg : |Real.Gamma (u.re + 5)| ≤ G := by
        rw [← Real.norm_eq_abs]
        exact hG (u.re + 5) ⟨add_le_add hu.1 le_rfl, by linarith only [hu.2]⟩
      have hg' : Real.Gamma (u.re + 5) ≤ |G| := (le_abs_self _).trans (hg.trans (le_abs_self G))
      rw [show t ^ 4 = u.im ^ 4 by
          change |u.im| ^ 4 = u.im ^ 4
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]]
      exact h.trans (div_le_div_of_nonneg_right hg' (Even.pow_nonneg (by decide : Even 4) _))
    have hpow (Y : ℝ) (hY : 1 ≤ Y) : ‖(Y : ℂ) ^ u‖ ≤ Y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hY)]
      exact (Real.rpow_le_rpow_of_exponent_le hY hu.2).trans_eq (Real.rpow_one Y)
    have hdif : ‖dslope (fun v : ℂ ↦ (N : ℂ) ^ v - (M : ℂ) ^ v) 0 u‖ ≤ N + M := by
      rw [dslope_of_ne _ hu₀, slope_def_field]
      simp only [Complex.cpow_zero, sub_self, sub_zero, norm_div]
      exact
        (div_le_self (norm_nonneg _) (ht.trans (Complex.abs_im_le_norm _))).trans
          ((norm_sub_le _ _).trans (add_le_add (hpow N hN) (hpow M hM)))
    have hGt := div_nonneg (abs_nonneg G) (pow_nonneg ht₀.le 4)
    have hK : ‖jutilaHalaszMellin M N u‖ ≤ (|G| / t ^ 4) * (N + M) := by
      rw [jutilaHalaszMellin, norm_mul]
      exact mul_le_mul hg hdif (norm_nonneg _) hGt
    apply (le_div_iff₀ hden₀).mpr
    calc
      _ ≤ (|G| / t ^ 4 * (N + M)) * (25 * t ^ 4) := mul_le_mul hK hden hden₀.le (mul_nonneg hGt hNM)
      _ = 25 * (|G| * (N + M)) := by
        rw [div_eq_mul_inv]
        calc
          _ = (t ^ 4 * (t ^ 4)⁻¹) * (25 * (|G| * (N + M))) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_pos ht₀ _).ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg C₀)) (by norm_num only)
  · have hn : ‖u‖ ≤ 2 := hnorm.trans (by linarith only [le_of_not_ge ht])
    have hm : u ∈ S := ⟨hu, by simpa only [Metric.mem_closedBall, dist_zero_right] using hn⟩
    have hK := (hC₀ u hm).trans (le_abs_self C₀)
    have hden : (1 + ‖u‖ ^ 2) ^ 2 ≤ 25 := by
      have hs : 1 + ‖u‖ ^ 2 ≤ 1 + (2 : ℝ) ^ 2 :=
        add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      exact
        (pow_le_pow_left₀ (add_nonneg zero_le_one (sq_nonneg _)) hs 2).trans_eq (by norm_num only)
    apply (le_div_iff₀ hden₀).mpr
    calc
      _ ≤ |C₀| * 25 := mul_le_mul hK hden hden₀.le (abs_nonneg _)
      _ = 25 * |C₀| := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG₀) (by norm_num only)

/-- The correlation majorant is nonnegative for any finite support and rational weights.
Sum the products of norms before using the majorant in both vertical shifts. -/
private theorem jutila_corr_mass_nonneg (S : Finset ℕ) (c : ℕ → ℚ) :
    0 ≤
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖ := by
  exact
    Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- For a nonzero denominator, one factor of linear growth cancels one of
two decay factors. Reassociate the quotient in both Mellin strip estimates. -/
private theorem jutila_cancel_decay (C B : ℝ) {D : ℝ} (hD : D ≠ 0) :
    C / D ^ 2 * (B * D) = C * B / D := by
  rw [sq, ← div_div, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hD, div_mul_eq_mul_div]

/-- Shift the regularized nonprincipal Gram integral from the line at one to
a negative line strictly to the right of the first gamma pole. -/
public theorem jutila_halasz_offdiag_shift {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (z : ℂ) (hz : 0 ≤ z.re) {M N d : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) (hd₀ : d < 0) :
    let F (u : ℂ) :=
      jutilaHalaszMellin M N u *
        (jutilaHalaszCorrelation S c χ (1 + z + u) * χ.LFunction (1 + z + u))
    Analysis.inverseMellin F 1 1 = Analysis.inverseMellin F d 1 := by
  intro F
  let ρ : ℂ := 1 + z
  let A :=
    ∑ r ∈ S,
      ∑ s ∈ S,
        ‖((c r * c s : ℚ) : ℂ)‖ *
          ∑ U ∈ (r.primeFactors ∪ s.primeFactors).powerset, ‖(jutilaCorrCoeff r s U : ℂ)‖
  let B := (q : ℝ) + 4 * (q : ℝ) ^ 2 * (‖ρ‖ + 1) ^ 2
  obtain ⟨C, hC, hk⟩ := jutila_halasz_mellin_strip_le hM hN hd
  have hA : 0 ≤ A := by exact jutila_corr_mass_nonneg S c
  have hB : 0 ≤ B := by
    exact
      add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (sq_nonneg _))
  have hCAB := mul_nonneg (mul_nonneg hC hA) hB
  have hdiff (u : ℂ) (hu : u.re ∈ Set.Icc d 1) : DifferentiableAt ℂ F u :=
    (jutila_halasz_offdiag_analytic S c χ hne z (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hN)
        (hd.trans_le hu.1)).differentiableAt
  have hb (u : ℂ) (hu : u.re ∈ Set.Icc d 1) : ‖F u‖ ≤ (C * A * B) / (1 + ‖u‖ ^ 2) := by
    have hu₀ : 0 ≤ (ρ + u).re := by
      dsimp only [ρ]
      rw [Complex.add_re, Complex.add_re, Complex.one_re]
      linarith only [hd, hu.1, hz]
    let a := ‖ρ‖ + 1
    have ha : 0 ≤ a := add_nonneg (norm_nonneg _) zero_le_one
    have ha₁ : 1 ≤ a := le_add_of_nonneg_left (norm_nonneg _)
    have hn : ‖ρ + u‖ ≤ a + ‖u‖ :=
      (norm_add_le _ _).trans (add_le_add (le_add_of_nonneg_right zero_le_one) le_rfl)
    have hn₁ : ‖ρ + u + 1‖ ≤ a + ‖u‖ := by
      rw [add_right_comm]
      exact
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by rw [norm_one])) le_rfl)
    have hl : ‖χ.LFunction (ρ + u)‖ ≤ B * (1 + ‖u‖ ^ 2) := by
      have hprod := mul_le_mul hn hn₁ (norm_nonneg _) (add_nonneg ha (norm_nonneg _))
      have hsq : 1 ≤ a ^ 2 := one_le_pow₀ ha₁
      have hs : (a + ‖u‖) * (a + ‖u‖) ≤ 2 * a ^ 2 * (1 + ‖u‖ ^ 2) := by
        nlinarith only [sq_nonneg (a - ‖u‖), mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg ‖u‖)]
      have hq₀ : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      calc
        _ ≤ _ := DirichletL.norm_lFunction_le_second_abel hq hne hu₀
        _ ≤ (q : ℝ) * (1 + ‖u‖ ^ 2) + (2 * a ^ 2 * (1 + ‖u‖ ^ 2)) * (2 * (q : ℝ) ^ 2) :=
          add_le_add (le_mul_of_one_le_right hq₀ (le_add_of_nonneg_right (sq_nonneg _)))
            (mul_le_mul_of_nonneg_right (hprod.trans hs)
              (mul_nonneg (by norm_num only) (sq_nonneg _)))
        _ = _ := by
          dsimp only [B, a]; ring
    have hD : 0 < 1 + ‖u‖ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
    dsimp only [F]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (C / (1 + ‖u‖ ^ 2) ^ 2) * (A * (B * (1 + ‖u‖ ^ 2))) :=
        mul_le_mul (hk u hu)
          (mul_le_mul (norm_jutilaHalaszCorrelation_le S c χ hu₀) hl (norm_nonneg _) hA)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (div_nonneg hC (sq_nonneg _))
      _ = _ := by rw [← mul_assoc A B, jutila_cancel_decay _ _ hD.ne', mul_assoc C A]
  have hi (x : ℝ) (hx : x ∈ Set.Icc d 1) :
    MeasureTheory.Integrable (fun t : ℝ ↦ F ((x : ℂ) + t * Complex.I)) := by
    have hre (t : ℝ) : (((x : ℂ) + t * Complex.I)).re = x := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, add_zero]
    have hc : Continuous (fun t : ℝ ↦ F ((x : ℂ) + t * Complex.I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact
        ((hdiff _ ((hre t).symm ▸ hx)).continuousAt.comp
          ((Complex.continuous_ofReal.mul continuous_const).const_add _).continuousAt)
    refine
      (integrable_inv_one_add_sq.const_mul (C * A * B)).mono' hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
    let u : ℂ := (x : ℂ) + t * Complex.I
    have him : u.im = t := by
      simp only [u, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    have ht : t ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← him, ← sq_abs u.im]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    exact
      (hb u ((hre t).symm ▸ hx)).trans
        (by
          rw [← div_eq_mul_inv]
          exact
            div_le_div_of_nonneg_left hCAB (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
              (add_le_add le_rfl ht))
  have hshift :=
    Rectangles.vertical_integral_eq_of_closed_strip hdiff
      (Set.right_mem_Icc.mpr (hd₀.le.trans zero_le_one))
      (Set.left_mem_Icc.mpr (hd₀.le.trans zero_le_one)) hCAB hb hi
  rw [Complex.ofReal_one] at hshift
  unfold Analysis.inverseMellin
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, mul_comm Complex.I, hshift]

/-- The single-scale integrals on the initial line are absolutely integrable.
The right-line Dirichlet series has the same absolute majorant at every height. -/
private theorem jutila_halasz_right_integrable {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : 0 ≤ z.re) {Y : ℝ} (hY : 0 < Y) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        let u : ℂ := 1 + Complex.I * t
        Complex.Gamma u *
          ((Y : ℂ) ^ u *
            (jutilaHalaszCorrelation S c χ (1 + z + u) * χ.LFunction (1 + z + u)))) := by
  let u (t : ℝ) : ℂ := 1 + Complex.I * t
  let ρ : ℂ := 1 + z
  let f (n : ℕ) := χ n * (jutilaWeightSum S c n : ℂ) ^ 2
  let K (v : ℂ) := jutilaHalaszCorrelation S c χ (ρ + v) * χ.LFunction (ρ + v)
  let A := ∑' n, ‖LSeries.term f (ρ + 1) n‖
  have hu (t : ℝ) : (u t).re = 1 := by
    simp only [u, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
  have hρ : 1 < (ρ + 1).re := by
    dsimp only [ρ]
    rw [Complex.add_re, Complex.add_re, Complex.one_re]
    linarith only [hz]
  have hK (t : ℝ) : ‖K (u t)‖ ≤ A := by
    have hre : (ρ + u t).re = (ρ + 1).re := by simp only [Complex.add_re, hu, Complex.one_re]
    have h := jutila_halasz_correlation_hasSum S c χ (hre.symm ▸ hρ)
    change ‖jutilaHalaszCorrelation S c χ (ρ + u t) * χ.LFunction (ρ + u t)‖ ≤ A
    rw [← h.LSeries_eq]
    change ‖∑' n, LSeries.term f (ρ + u t) n‖ ≤ A
    refine (norm_tsum_le_tsum_norm (summable_norm_iff.mpr h.summable)).trans_eq ?_
    exact tsum_congr fun n ↦ by rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre]
  have hU : Continuous u := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hR : Continuous (fun t ↦ ρ + u t) := continuous_const.add hU
  have hL : Continuous (fun t ↦ χ.LFunction (ρ + u t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hre : (ρ + u t).re = (ρ + 1).re := by simp only [Complex.add_re, hu, Complex.one_re]
    have hne : ρ + u t ≠ 1 := fun he ↦ hρ.ne' (hre.symm.trans (he ▸ Complex.one_re))
    exact
      (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne)).continuousAt.comp (f :=
        fun t ↦ ρ + u t) hR.continuousAt
  have hg : Continuous (fun t ↦ Complex.Gamma (u t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn (n : ℕ) : u t ≠ -(n : ℂ) := by
      intro h
      have he := congrArg Complex.re h
      rw [hu, Complex.neg_re, Complex.natCast_re] at he
      linarith only [he, Nat.cast_nonneg (α := ℝ) n]
    exact (Complex.continuousAt_Gamma (u t) hn).comp hU.continuousAt
  let : NeZero (Y : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hY.ne'⟩
  have hcont : Continuous (fun t ↦ Complex.Gamma (u t) * ((Y : ℂ) ^ (u t) * K (u t))) :=
    hg.mul
      (((differentiable_const_cpow_of_neZero _).continuous.comp hU).mul
        (((differentiable_jutilaHalaszCorrelation S c χ).continuous.comp hR).mul hL))
  have hG : MeasureTheory.Integrable (fun t ↦ Complex.Gamma (u t)) := by
    simpa only [u, Complex.ofReal_one, mul_comm Complex.I] using
      Analysis.integrable_Gamma_vertical (zero_lt_one : (0 : ℝ) < 1)
  refine
    (hG.norm.mul_const (Y * A)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
  change ‖Complex.Gamma (u t) * ((Y : ℂ) ^ (u t) * K (u t))‖ ≤ ‖Complex.Gamma (u t)‖ * (Y * A)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hu, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK t) hY.le) (norm_nonneg _)

/-- For a nonprincipal quotient character, the two-scale Gram entry is the inverse Mellin
integral on any line between `-1` and `0`. Absolute convergence on the initial line
allows the two kernels to be combined before shifting the contour. -/
public theorem jutila_halasz_gram_shifted {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re)
    {M N d : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) (hd₀ : d < 0) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let ξ := χ * ψ⁻¹
    let z := s + (starRingEnd ℂ) t
    (∑' n,
        (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
          (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) =
      Analysis.inverseMellin
        (fun u ↦
          jutilaHalaszMellin M N u *
            (jutilaHalaszCorrelation S c ξ (1 + z + u) * ξ.LFunction (1 + z + u)))
        d 1 := by
  intro P ξ z
  have hz : 0 ≤ z.re := by
    dsimp only [z]
    rw [Complex.add_re, Complex.conj_re]
    exact add_nonneg hs ht
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  exact
    (jutila_halasz_gram_regular_line S c χ ψ s t hs ht hM₀ hN₀
          (jutila_halasz_right_integrable S c ξ z hz hM₀)
          (jutila_halasz_right_integrable S c ξ z hz hN₀)).trans
      (jutila_halasz_offdiag_shift hq S c ξ hne z hz hM hN hd hd₀)

/-- On a negative line, an integrable Gamma-weighted majorant for the remaining
factors bounds the two-scale integral with an explicit power of each scale. -/
public theorem norm_jutila_halasz_integral_le {M N d : ℝ} (hM : 0 < M) (hN : 0 < N) (hd : d < 0)
    (K : ℂ → ℂ) (g : ℝ → ℝ)
    (hg : MeasureTheory.Integrable (fun t : ℝ ↦ ‖Complex.Gamma ((d : ℂ) + Complex.I * t)‖ * g t))
    (hK : ∀ t : ℝ, ‖K ((d : ℂ) + Complex.I * t)‖ ≤ g t) :
    ‖Analysis.inverseMellin (fun u ↦ jutilaHalaszMellin M N u * K u) d 1‖ ≤
      (1 / (2 * Real.pi)) *
        ((N ^ d + M ^ d) * ∫ t : ℝ, ‖Complex.Gamma ((d : ℂ) + Complex.I * t)‖ * g t) := by
  have hp : 0 < 1 / (2 * Real.pi) := one_div_pos.mpr (mul_pos (by norm_num only) Real.pi_pos)
  unfold Analysis.inverseMellin
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.norm_integral_le_of_norm_le (hg.const_mul _) (Filter.Eventually.of_forall ?_)
  intro t
  let u : ℂ := (d : ℂ) + Complex.I * t
  have hre : u.re = d := by
    simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hu : u ≠ 0 := fun h ↦ hd.ne (hre.symm.trans (h ▸ Complex.zero_re))
  change ‖jutilaHalaszMellin M N u * K u‖ ≤ (N ^ d + M ^ d) * (‖Complex.Gamma u‖ * g t)
  rw [norm_mul]
  calc
    _ ≤ (‖Complex.Gamma u‖ * (N ^ u.re + M ^ u.re)) * g t :=
      mul_le_mul (norm_jutilaHalaszMellin_le hM hN hu) (hK t) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _)
          (add_nonneg (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hM.le _)))
    _ = _ := by rw [hre, mul_comm ‖Complex.Gamma u‖, mul_assoc]

/-- A Gamma-weighted integrable envelope for the shifted correlation times the
nonprincipal L-function bounds the original Gram entry with both scale powers. -/
public theorem norm_jutila_halasz_gram_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re)
    {M N d : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) (hd₀ : d < 0) (g : ℝ → ℝ)
    (hg : MeasureTheory.Integrable (fun y : ℝ ↦ ‖Complex.Gamma ((d : ℂ) + Complex.I * y)‖ * g y)) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let ξ := χ * ψ⁻¹
    let z := s + (starRingEnd ℂ) t
    let K (u : ℂ) := jutilaHalaszCorrelation S c ξ (1 + z + u) * ξ.LFunction (1 + z + u)
    (∀ y : ℝ, ‖K ((d : ℂ) + Complex.I * y)‖ ≤ g y) →
      ‖∑' n,
            (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
              (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
        (1 / (2 * Real.pi)) *
          ((N ^ d + M ^ d) * ∫ y : ℝ, ‖Complex.Gamma ((d : ℂ) + Complex.I * y)‖ * g y) := by
  intro P ξ z K hK
  rw [jutila_halasz_gram_shifted hq S c χ ψ s t hne hs ht hM hN hd hd₀]
  exact
    norm_jutila_halasz_integral_le (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hN) hd₀ K g hg hK

/-- The absolute coefficient mass and first Abel bound give an explicit
integrable majorant on the shifted line for a nonprincipal quotient character. -/
private theorem norm_jutila_halasz_gram_growth_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re)
    (ht : 0 ≤ t.re) {M N d B₀ : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) (hd₀ : d < 0)
    (hB₀ : 0 ≤ B₀) (hL₀ : ∀ {v : ℂ}, 0 < v.re → ‖(χ * ψ⁻¹).LFunction v‖ ≤ B₀ * ‖v‖ / v.re) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let ρ : ℂ := 1 + (s + (starRingEnd ℂ) t)
    let A :=
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
    ‖∑' n,
          (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
            (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
      (1 / (2 * Real.pi)) *
        ((N ^ d + M ^ d) *
          ((A * (B₀ / (1 + d))) *
            ∫ y : ℝ,
              ‖Complex.Gamma ((d : ℂ) + Complex.I * y)‖ * (‖ρ‖ + ‖(d : ℂ) + Complex.I * y‖))) := by
  intro P ρ A
  let u (y : ℝ) : ℂ := (d : ℂ) + Complex.I * y
  let B := A * (B₀ / (1 + d))
  let g (y : ℝ) := B * (‖ρ‖ + ‖u y‖)
  have hg : MeasureTheory.Integrable (fun y : ℝ ↦ ‖Complex.Gamma (u y)‖ * g y) := by
    simpa only [u, g, mul_comm Complex.I, mul_left_comm B] using
      (Analysis.integrable_Gamma_negative_mul_linear hd hd₀ (norm_nonneg ρ)).const_mul B
  have hK (y : ℝ) :
    ‖jutilaHalaszCorrelation S c (χ * ψ⁻¹) (ρ + u y) * (χ * ψ⁻¹).LFunction (ρ + u y)‖ ≤ g y := by
    have hδ : 0 < 1 + d := by linarith only [hd]
    have hre : 1 + d ≤ (ρ + u y).re := by
      simp only [ρ, u, Complex.add_re, Complex.one_re, Complex.conj_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
      linarith only [hs, ht]
    have hL := hL₀ (hδ.trans_le hre)
    have hA : 0 ≤ A := by exact jutila_corr_mass_nonneg S c
    rw [norm_mul]
    calc
      _ ≤ A * (B₀ * ‖ρ + u y‖ / (ρ + u y).re) :=
        mul_le_mul (norm_jutilaHalaszCorrelation_le S c _ (hδ.le.trans hre)) hL (norm_nonneg _) hA
      _ ≤ A * (B₀ * (‖ρ‖ + ‖u y‖) / (1 + d)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (mul_nonneg hB₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) hB₀) hδ hre)
          hA
      _ = g y := by
        dsimp only [g, B]; ring
  have h := norm_jutila_halasz_gram_le hq S c χ ψ s t hne hs ht hM hN hd hd₀ g hg hK
  have he :
    (∫ y : ℝ, ‖Complex.Gamma (u y)‖ * g y) =
      B * ∫ y : ℝ, ‖Complex.Gamma (u y)‖ * (‖ρ‖ + ‖u y‖) := by
    rw [← MeasureTheory.integral_const_mul]
    exact
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ (mul_left_comm ‖Complex.Gamma (u y)‖ B _))
  rw [he] at h
  exact h

/-- The norm of a nonprincipal Gram entry is bounded by the first Abel
estimate with the modulus as its character-prefix bound. -/
public theorem norm_jutila_halasz_gram_abel_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re)
    (ht : 0 ≤ t.re) {M N d : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) (hd₀ : d < 0) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let ρ : ℂ := 1 + (s + (starRingEnd ℂ) t)
    let A :=
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
    ‖∑' n,
          (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
            (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
      (1 / (2 * Real.pi)) *
        ((N ^ d + M ^ d) *
          ((A * ((q : ℝ) / (1 + d))) *
            ∫ y : ℝ,
              ‖Complex.Gamma ((d : ℂ) + Complex.I * y)‖ * (‖ρ‖ + ‖(d : ℂ) + Complex.I * y‖))) := by
  exact
    norm_jutila_halasz_gram_growth_le hq S c χ ψ s t hne hs ht hM hN hd hd₀ (Nat.cast_nonneg q)
      (DirichletL.norm_lFunction_le hq hne)

/-- With `w` measured from the shifted principal pole, multiplication by `w`
removes the pole. The residue is the product of the regularized Mellin kernel,
the correlation at one, and the principal Euler factor. -/
public theorem jutila_halasz_principal_residue {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {z : ℂ} (hz : z.re < 1) :
    Filter.Tendsto
      (fun w : ℂ ↦
        w *
          (jutilaHalaszMellin M N (w - z) *
            (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) (1 + w) *
              DirichletCharacter.LFunctionTrivChar q (1 + w))))
      (nhdsWithin (0 : ℂ) ({0}ᶜ))
      (nhds
        (jutilaHalaszMellin M N (-z) *
          (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
            ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)))) := by
  have hmove :
    Filter.Tendsto (fun w : ℂ ↦ 1 + w) (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhdsWithin (1 : ℂ) ({1}ᶜ)) := by
    simpa only [Filter.Tendsto, Homeomorph.coe_addLeft, add_zero] using
      ((Homeomorph.addLeft (1 : ℂ)).map_punctured_nhds_eq 0).le
  have hL := (DirichletCharacter.LFunctionTrivChar_residue_one (N := q)).comp hmove
  have hm : ContinuousAt (jutilaHalaszMellin M N) (-z) :=
    (jutila_halasz_mellin_analytic hM hN
        (by
          rw [Complex.neg_re]; linarith only [hz])).continuousAt
  have hc := (differentiable_jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q)).continuous
  have hkernel :
    Filter.Tendsto (fun w : ℂ ↦ jutilaHalaszMellin M N (w - z)) (nhdsWithin (0 : ℂ) ({0}ᶜ))
      (nhds (jutilaHalaszMellin M N (-z))) := by
    have hsub : ContinuousAt (fun w : ℂ ↦ w - z) 0 := continuousAt_id.sub continuousAt_const
    have hsub' : Filter.Tendsto (fun w : ℂ ↦ w - z) (nhds (0 : ℂ)) (nhds (-z)) := by
      simpa only [zero_sub] using hsub.tendsto
    exact (hm.tendsto.comp hsub').mono_left nhdsWithin_le_nhds
  have hcor := (hc.continuousAt (x := 1)).tendsto.comp (hmove.mono_right nhdsWithin_le_nhds)
  convert hkernel.mul (hcor.mul hL) using 1
  funext w
  simp only [Function.comp_apply, add_sub_cancel_left]
  ring

/-- At coincident Mellin and principal poles, the regularized scale difference
contributes the logarithm of the scale ratio to the residue. -/
public theorem jutila_halasz_diagonal_residue {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    Filter.Tendsto
      (fun w : ℂ ↦
        w *
          (jutilaHalaszMellin M N w *
            (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) (1 + w) *
              DirichletCharacter.LFunctionTrivChar q (1 + w))))
      (nhdsWithin (0 : ℂ) ({0}ᶜ))
      (nhds
        (((Real.log N : ℂ) - (Real.log M : ℂ)) *
          (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
            ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)))) := by
  simpa only [sub_zero, neg_zero, jutila_halasz_mellin_zero hM hN, Complex.ofReal_sub] using
    (jutila_halasz_principal_residue (q := q) S c hM hN (z := 0)
      (by norm_num only [Complex.zero_re]))

/-- The principal L-function after multiplying away its pole at one. The
finite Euler factors multiply the entire pole-removed Riemann zeta function. -/
private noncomputable def principalRegular (q : ℕ) (v : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-v))) * riemannZeta₁ v

/-- Each Euler factor is entire since its base is a nonzero prime. -/
private theorem differentiable_principalRegular (q : ℕ) :
    Differentiable ℂ (principalRegular q) := by
  unfold principalRegular
  refine
    Differentiable.mul (Differentiable.fun_finsetProd fun p hp ↦ ?_) differentiable_riemannZeta₁
  let : NeZero (p : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  exact
    (differentiable_const 1).sub ((differentiable_const_cpow_of_neZero _).comp differentiable_neg)

/-- Off its pole, the analytic regularization agrees with the principal
L-function times the distance to the pole. -/
private theorem principalRegular_eq {q : ℕ} [NeZero q] {v : ℂ} (hv : v ≠ 1) :
    (v - 1) * DirichletCharacter.LFunctionTrivChar q v = principalRegular q v := by
  rw [principalRegular, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hv,
    riemannZeta_eq_inv_sub_mul hv]
  calc
    _ = ((v - 1) * (v - 1)⁻¹) * ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-v))) * riemannZeta₁ v) :=
      by ring
    _ = _ := by rw [mul_inv_cancel₀ (sub_ne_zero.mpr hv), one_mul]

/-- A rectangle contained in `Re u > -1` and enclosing the shifted principal
pole has a boundary integral equal to the principal residue times `2πi`.
The regularized Mellin kernel contributes no other pole in this rectangle. -/
public theorem jutila_halasz_principal_rectangle {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {z a b : ℂ} (ha : -1 < a.re) (hre : a.re < b.re)
    (him : a.im < b.im) (hp : -z ∈ Rectangles.rectangleOpenBox a b) :
    Rectangles.rectangleBoundaryIntegral
        (fun u ↦
          jutilaHalaszMellin M N u *
            (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) (1 + z + u) *
              DirichletCharacter.LFunctionTrivChar q (1 + z + u)))
        a b =
      2 * Real.pi * Complex.I *
        (jutilaHalaszMellin M N (-z) *
          (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
            ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹))) := by
  let v (u : ℂ) := 1 + z + u
  let C := jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q)
  let H (u : ℂ) := jutilaHalaszMellin M N u * (C (v u) * principalRegular q (v u))
  have hv : Differentiable ℂ v := (differentiable_const _).add differentiable_id
  have hC := (differentiable_jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q)).comp hv
  have hvsub (u : ℂ) : v u - 1 = u - (-z) := by
    dsimp only [v]; ring
  have hvne (u : ℂ) (hu : u ≠ -z) : v u ≠ 1 := sub_ne_zero.mp (hvsub u ▸ sub_ne_zero.mpr hu)
  have hreg : AnalyticAt ℂ H (-z) :=
    (jutila_halasz_mellin_analytic hM hN (ha.trans ((min_eq_left hre.le) ▸ hp.1.1))).mul
      ((hC.mul ((differentiable_principalRegular q).comp hv)).analyticAt (-z))
  have hb :=
    Rectangles.boundaryIntegral_simple_pole hre him hp (f := fun u ↦
      jutilaHalaszMellin M N u * (C (v u) * DirichletCharacter.LFunctionTrivChar q (v u))) (h := H)
      (fun u hu hne ↦
        ((jutila_halasz_mellin_analytic hM hN
                (ha.trans_le ((min_eq_left hre.le) ▸ hu.1.1))).differentiableAt).mul
          ((hC u).mul
            ((DirichletCharacter.differentiableAt_LFunction _ _ (Or.inl (hvne u hne))).comp u
              (hv u))))
      hreg ?_
  · have hvp : v (-z) = 1 := by
      dsimp only [v]; ring
    simpa only [H, hvp, principalRegular, riemannZeta₁_one, mul_one, neg_one_mul,
      Complex.cpow_neg_one] using hb
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hne : u ≠ -z := hu
    dsimp only [H]
    rw [← principalRegular_eq (hvne u hne), hvsub]
    ring

/-- The principal contour shift picks up the pole at `-z` when it lies strictly
between the two vertical lines. The finite rectangle identity passes to the
limit along any sequence satisfying horizontal decay and vertical integrability. -/
public theorem jutila_halasz_principal_shift {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ) {M N : ℝ}
    (hM : 0 < M) (hN : 0 < N) {z : ℂ} {d : ℝ} (hd : -1 < d) (hl : d < (-z).re) (hr : (-z).re < 1)
    (T : ℕ → ℝ) (hT : Filter.Tendsto T Filter.atTop Filter.atTop) :
    let F (u : ℂ) :=
      jutilaHalaszMellin M N u *
        (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) (1 + z + u) *
          DirichletCharacter.LFunctionTrivChar q (1 + z + u))
    Filter.Tendsto (fun n ↦ ∫ x in d..1, F ((x : ℂ) - T n * Complex.I)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ ∫ x in d..1, F ((x : ℂ) + T n * Complex.I)) Filter.atTop (nhds 0) →
      MeasureTheory.Integrable (fun y : ℝ ↦ F ((d : ℂ) + y * Complex.I)) →
      MeasureTheory.Integrable (fun y : ℝ ↦ F (1 + y * Complex.I)) →
      Analysis.inverseMellin F 1 1 =
        Analysis.inverseMellin F d 1 +
          jutilaHalaszMellin M N (-z) *
            (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
              ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) := by
  intro F hbottom htop hleft hright
  let R :=
    jutilaHalaszMellin M N (-z) *
      (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹))
  have hrect :
    ∀ᶠ n in Filter.atTop,
      Rectangles.rectangleBoundaryIntegral F ((d : ℂ) - T n * Complex.I) (1 + T n * Complex.I) =
        2 * Real.pi * Complex.I * R := by
    filter_upwards [(Filter.tendsto_atTop.1 hT) (|(-z).im| + 1)] with n hn
    let a : ℂ := (d : ℂ) - T n * Complex.I
    let b : ℂ := 1 + T n * Complex.I
    have har : a.re = d := by
      simp only [a, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    have hbr : b.re = 1 := by
      simp only [b, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero]
    have hai : a.im = -T n := by
      simp only [a, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_sub]
    have hbi : b.im = T n := by
      simp only [b, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_one, zero_mul, add_zero, zero_add]
    have habr : a.re < b.re := har ▸ hbr ▸ hl.trans hr
    have habi : a.im < b.im := by
      rw [hai, hbi]
      linarith only [hn, abs_nonneg (-z).im]
    apply jutila_halasz_principal_rectangle S c hM hN (har ▸ hd) habr habi
    change
      (min a.re b.re < (-z).re ∧ (-z).re < max a.re b.re) ∧
        (min a.im b.im < (-z).im ∧ (-z).im < max a.im b.im)
    rw [min_eq_left habr.le, max_eq_right habr.le, min_eq_left habi.le, max_eq_right habi.le, har,
      hbr, hai, hbi]
    exact
      ⟨⟨hl, hr⟩, by linarith only [hn, neg_abs_le (-z).im], by
        linarith only [hn, le_abs_self (-z).im]⟩
  have hlim :=
    Rectangles.tendsto_boundaryIntegral T hT hbottom htop hleft
      (by simpa only [Complex.ofReal_one] using hright)
  rw [Complex.ofReal_one] at hlim
  have he := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hrect.mono fun _ h ↦ h.symm))
  have he' :
    (∫ y : ℝ, F (1 + y * Complex.I)) - (∫ y : ℝ, F ((d : ℂ) + y * Complex.I)) =
      (2 * Real.pi : ℂ) * R := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    exact he.trans (by ring)
  unfold Analysis.inverseMellin
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, mul_comm Complex.I]
  rw [sub_eq_iff_eq_add.mp he', mul_add]
  have hnorm : (((1 / (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, one_div,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num only) Real.pi_ne_zero), Complex.ofReal_one]
  rw [← mul_assoc, hnorm, one_mul, add_comm]

/-- On the closed right half-plane, away from the principal pole, the Euler
factors are bounded by two each and the sawtooth remainder is bounded at zero.
This quadratic growth estimate is used to discard the horizontal edges. -/
public theorem norm_jutila_principal_lFunction_le {q : ℕ} [NeZero q] {s : ℂ} (hs : 0 ≤ s.re)
    (hne : s ≠ 1) :
    ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤
      2 ^ q.primeFactors.card *
        (‖s‖ / ‖s - 1‖ + 1 / 2 + ‖s‖ * (‖s‖ + 1) * RiemannZeta.sawtoothRemainderBound 0) := by
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne, norm_mul, Complex.norm_prod]
  have hp : (∏ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖) ≤ (2 : ℝ) ^ q.primeFactors.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ ?_)
    have hp₁ : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp₁), Complex.neg_re]
    calc
      _ ≤ (1 : ℝ) + 1 :=
        add_le_add le_rfl (Real.rpow_le_one_of_one_le_of_nonpos hp₁ (neg_nonpos.mpr hs))
      _ = _ := by norm_num only
  refine
    mul_le_mul hp
      ((RiemannZeta.norm_zeta_le_of_reGt_neg_one_diff_one
            ⟨(by norm_num only : (-1 : ℝ) < 0).trans_le hs, hne⟩).trans
        ?_)
      (norm_nonneg _) (pow_nonneg zero_le_two _)
  apply add_le_add le_rfl
  exact
    mul_le_mul_of_nonneg_left
      (RiemannZeta.sawtoothRemainderBound_antitone (by norm_num only : (-1 : ℝ) < 0) hs)
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) zero_le_one))

/-- Outside a fixed neighborhood of the principal pole, the correlation times
the principal L-function grows at most quadratically on the strip. -/
private theorem jutila_halasz_principal_growth {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    {d ε : ℝ} (hd : -1 < d) (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.re) :
    let K (u : ℂ) :=
      jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) (1 + z + u) *
        DirichletCharacter.LFunctionTrivChar q (1 + z + u)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, u.re ∈ Set.Icc d 1 → ε ≤ ‖z + u‖ → ‖K u‖ ≤ C * (1 + ‖u‖ ^ 2) := by
  intro K
  let A :=
    ∑ r ∈ S,
      ∑ j ∈ S,
        ‖((c r * c j : ℚ) : ℂ)‖ *
          ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
  let a := ‖(1 : ℂ) + z‖ + 1
  let E := RiemannZeta.sawtoothRemainderBound 0
  let B := (2 : ℝ) ^ q.primeFactors.card * (2 * a ^ 2) * (ε⁻¹ + 1 / 2 + E)
  have hE : 0 ≤ E := RiemannZeta.sawtoothRemainderBound_nonneg _
  have hA : 0 ≤ A := by exact jutila_corr_mass_nonneg S c
  have htail : 0 ≤ ε⁻¹ + 1 / 2 + E :=
    add_nonneg (add_nonneg (inv_nonneg.mpr hε.le) (by norm_num only)) hE
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg zero_le_two (sq_nonneg _))) htail
  refine ⟨A * B, mul_nonneg hA hB, fun u hu hdist ↦ ?_⟩
  let v : ℂ := 1 + z + u
  have hv : 0 ≤ v.re := by
    dsimp only [v]
    rw [Complex.add_re, Complex.add_re, Complex.one_re]
    linarith only [hd, hu.1, hz]
  have hvdist : ε ≤ ‖v - 1‖ := by
    have he : v - 1 = z + u := by
      dsimp only [v]; ring
    rwa [he]
  have hvne : v ≠ 1 := sub_ne_zero.mp (norm_ne_zero_iff.mp (hε.trans_le hvdist).ne')
  have ha : 1 ≤ a := le_add_of_nonneg_left (norm_nonneg _)
  have hnv : ‖v‖ + 1 ≤ a + ‖u‖ := by
    dsimp only [a]
    rw [add_right_comm ‖(1 : ℂ) + z‖ 1]
    exact add_le_add (norm_add_le _ _) le_rfl
  have hquad : (‖v‖ + 1) ^ 2 ≤ 2 * a ^ 2 * (1 + ‖u‖ ^ 2) :=
    (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) zero_le_one) hnv 2).trans
      (by
        nlinarith only [sq_nonneg (a - ‖u‖),
          mul_nonneg (sub_nonneg.mpr (one_le_pow₀ ha : 1 ≤ a ^ 2)) (sq_nonneg ‖u‖)])
  have hn : ‖v‖ ≤ (‖v‖ + 1) ^ 2 := by nlinarith only [sq_nonneg ‖v‖, norm_nonneg v]
  have hprod : ‖v‖ * (‖v‖ + 1) ≤ (‖v‖ + 1) ^ 2 := by
    rw [pow_two]
    exact
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (add_nonneg (norm_nonneg _) zero_le_one)
  have hL : ‖DirichletCharacter.LFunctionTrivChar q v‖ ≤ B * (1 + ‖u‖ ^ 2) := by
    refine (norm_jutila_principal_lFunction_le hv hvne).trans ?_
    calc
      _ ≤ (2 : ℝ) ^ q.primeFactors.card * ((‖v‖ + 1) ^ 2 * (ε⁻¹ + 1 / 2 + E)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg zero_le_two _)
        rw [mul_add ((‖v‖ + 1) ^ 2), mul_add ((‖v‖ + 1) ^ 2), ← div_eq_mul_inv]
        have hhalf : (1 / 2 : ℝ) ≤ (‖v‖ + 1) ^ 2 * (1 / 2) :=
          le_mul_of_one_le_left (by norm_num only)
            (one_le_pow₀ (le_add_of_nonneg_left (norm_nonneg v)))
        exact
          add_le_add (add_le_add (div_le_div₀ (sq_nonneg _) hn hε hvdist) hhalf)
            (mul_le_mul_of_nonneg_right hprod hE)
      _ ≤ _ := by
        dsimp only [B]
        rw [show
            (2 : ℝ) ^ q.primeFactors.card * (2 * a ^ 2) * (ε⁻¹ + 1 / 2 + E) * (1 + ‖u‖ ^ 2) =
              (2 : ℝ) ^ q.primeFactors.card * ((2 * a ^ 2 * (1 + ‖u‖ ^ 2)) * (ε⁻¹ + 1 / 2 + E))
            by ring]
        exact
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hquad htail)
            (pow_nonneg zero_le_two _)
  dsimp only [K]
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_jutilaHalaszCorrelation_le S c _ hv) hL (norm_nonneg _) hA

/-- Away from a fixed neighborhood of the principal pole, the principal
integrand has uniform inverse-quadratic decay throughout the shift strip. -/
private theorem jutila_halasz_principal_decay {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    {M N d ε : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.re) :
    let F (u : ℂ) :=
      jutilaHalaszMellin M N u *
        (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) (1 + z + u) *
          DirichletCharacter.LFunctionTrivChar q (1 + z + u))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, u.re ∈ Set.Icc d 1 → ε ≤ ‖z + u‖ → ‖F u‖ ≤ C / (1 + ‖u‖ ^ 2) := by
  intro F
  obtain ⟨C, hC, hk⟩ := jutila_halasz_mellin_strip_le hM hN hd
  obtain ⟨B, hB, hg⟩ := jutila_halasz_principal_growth (q := q) S c hd hε hz
  refine ⟨C * B, mul_nonneg hC hB, fun u hu hdist ↦ ?_⟩
  have hD : 0 < 1 + ‖u‖ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  dsimp only [F]
  rw [norm_mul]
  calc
    _ ≤ (C / (1 + ‖u‖ ^ 2) ^ 2) * (B * (1 + ‖u‖ ^ 2)) :=
      mul_le_mul (hk u hu) (hg u hu hdist) (norm_nonneg _) (div_nonneg hC (sq_nonneg _))
    _ = _ := jutila_cancel_decay _ _ hD.ne'

/-- If the principal pole is strictly between the two lines, the inverse
Mellin contour shifts across it. The kernel's inverse fourth-power decay
absorbs principal L-function growth on both vertical lines and horizontal edges. -/
public theorem jutila_halasz_principal_shift_of_scales {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {z : ℂ} (hz : 0 ≤ z.re) {d : ℝ} (hd : -1 < d)
    (hl : d < (-z).re) :
    let F (u : ℂ) :=
      jutilaHalaszMellin M N u *
        (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) (1 + z + u) *
          DirichletCharacter.LFunctionTrivChar q (1 + z + u))
    Analysis.inverseMellin F 1 1 =
      Analysis.inverseMellin F d 1 +
        jutilaHalaszMellin M N (-z) *
          (jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
            ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) := by
  intro F
  have hr : (-z).re < 1 := by
    rw [Complex.neg_re]; linarith only [hz]
  have hd₁ := hl.trans hr
  let ε := min ((-z).re - d) (1 - (-z).re)
  have hε : 0 < ε := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  obtain ⟨C, hC, hb⟩ := jutila_halasz_principal_decay (q := q) S c hM hN hd hε hz
  let u (x y : ℝ) : ℂ := (x : ℂ) + y * Complex.I
  have hu (x y : ℝ) : (u x y).re = x ∧ (u x y).im = y := by
    simp only [u, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      zero_add, mul_one, and_self]
  have hpow (x y : ℝ) : y ^ 2 ≤ ‖u x y‖ ^ 2 := by
    calc
      y ^ 2 = |(u x y).im| ^ 2 := by rw [(hu x y).2, sq_abs]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hvertical (x : ℝ) (hx : x ∈ Set.Icc d 1) (hsep : ε ≤ |z.re + x|) :
    MeasureTheory.Integrable (fun y : ℝ ↦ F (u x y)) := by
    have hdist (y : ℝ) : ε ≤ ‖z + u x y‖ := by
      exact
        hsep.trans
          (by simpa only [Complex.add_re, (hu x y).1] using Complex.abs_re_le_norm (z + u x y))
    have hc : Continuous (fun y : ℝ ↦ F (u x y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hline : ContinuousAt (u x) y :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hv : (1 + z + u x y : ℂ) ≠ 1 := by
        intro he
        have he' : z + u x y = 0 := by linear_combination he
        exact hε.not_ge ((hdist y).trans_eq (by rw [he', norm_zero]))
      have hL :=
        DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) _ (Or.inl hv)
      have hk :=
        jutila_halasz_mellin_analytic (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hN)
          (hd.trans_le (((hu x y).1).symm ▸ hx.1))
      have harg : ContinuousAt (fun y ↦ (1 : ℂ) + z + u x y) y := continuousAt_const.add hline
      exact
        (hk.continuousAt.comp hline).mul
          (((differentiable_jutilaHalaszCorrelation S c
                    (1 : DirichletCharacter ℂ q)).continuous |>.continuousAt.comp
                harg).mul
            (hL.continuousAt.comp (f := fun y ↦ 1 + z + u x y) harg))
    refine
      (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
    exact
      (hb (u x y) ((hu x y).1.symm ▸ hx) (hdist y)).trans
        (by
          rw [← div_eq_mul_inv]
          exact
            div_le_div_of_nonneg_left hC (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
              (add_le_add le_rfl (hpow x y)))
  have hhor (e : ℝ) (he : |e| = 1) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ x in d..1, F (u x (e * n))) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ ↦ C / (n + 1) * |1 - d|)
    · filter_upwards [(Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop) (ε + |z.im|)] with n hn
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hx' := Set.mem_Ioc.mp ((Set.uIoc_of_le hd₁.le) ▸ hx)
      have habs : |e * (n : ℝ)| = n := by
        rw [abs_mul, he, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have hp : ε ≤ ‖z + u x (e * n)‖ := by
        have hsum := abs_sub (z.im + e * n) z.im
        rw [add_sub_cancel_left, habs] at hsum
        have hnorm := Complex.abs_im_le_norm (z + u x (e * n))
        rw [Complex.add_im, (hu x (e * n)).2] at hnorm
        linarith only [hn, hsum, hnorm]
      have hsq : (n : ℝ) ≤ ‖u x (e * n)‖ ^ 2 := by
        have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [pow_two]
          exact_mod_cast Nat.le_mul_self n
        have hh := hpow x (e * (n : ℝ))
        rw [← sq_abs (e * (n : ℝ)), habs] at hh
        exact hnn.trans hh
      exact
        (hb _ ((hu x _).1.symm ▸ ⟨hx'.1.le, hx'.2⟩) hp).trans
          (div_le_div_of_nonneg_left hC (Nat.cast_add_one_pos n) (by linarith only [hsq]))
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa only [div_eq_mul_inv, one_mul, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      simpa only [zero_mul] using hlim.mul_const |1 - d|
  apply
    jutila_halasz_principal_shift S c (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hN) hd hl hr
      (fun n ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
  · simpa only [u, neg_one_mul, one_mul, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
      hhor (-1) (by rw [abs_neg, abs_one])
  · simpa only [u, one_mul] using hhor 1 abs_one
  · apply hvertical d ⟨le_rfl, hd₁.le⟩
    have he : |z.re + d| = (-z).re - d := by
      rw [Complex.neg_re] at hl ⊢
      rw [abs_of_neg (by linarith only [hl])]
      ring
    exact he ▸ min_le_left _ _
  · simpa only [u, Complex.ofReal_one] using
      hvertical 1 ⟨hd₁.le, le_rfl⟩
        (by
          rw [abs_of_nonneg (add_nonneg hz zero_le_one), add_comm, ← sub_neg_eq_add, ←
            Complex.neg_re]
          exact min_le_right _ _)

/-- For a principal quotient character, the two-scale Gram series equals the
shifted integral plus the residue when the selected line crosses the pole. -/
public theorem jutila_halasz_gram_principal {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (heq : χ * ψ⁻¹ = 1) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re)
    {M N d : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hd : -1 < d) (hl : d < (-(s + (starRingEnd ℂ) t)).re) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let z := s + (starRingEnd ℂ) t
    let ξ : DirichletCharacter ℂ q := 1
    let F (u : ℂ) :=
      jutilaHalaszMellin M N u *
        (jutilaHalaszCorrelation S c ξ (1 + z + u) * ξ.LFunction (1 + z + u))
    (∑' n,
        (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
          (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) =
      Analysis.inverseMellin F d 1 +
        jutilaHalaszMellin M N (-z) *
          (jutilaHalaszCorrelation S c ξ 1 * ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) := by
  intro P z ξ F
  have hz : 0 ≤ z.re := by
    dsimp only [z]
    rw [Complex.add_re, Complex.conj_re]
    exact add_nonneg hs ht
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  have h :=
    jutila_halasz_gram_regular_line S c χ ψ s t hs ht hM₀ hN₀
      (jutila_halasz_right_integrable S c (χ * ψ⁻¹) z hz hM₀)
      (jutila_halasz_right_integrable S c (χ * ψ⁻¹) z hz hN₀)
  exact
    (by simpa only [heq] using h : _ = Analysis.inverseMellin F 1 1).trans
      (jutila_halasz_principal_shift_of_scales S c hM hN hz hd hl)

/-- The reciprocal of twice pi is nonnegative since pi is positive.
Use this sign for the normalization of the principal and averaged integrals. -/
private theorem jutila_normalization_nonneg : 0 ≤ 1 / (2 * Real.pi) := by
  exact one_div_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)

/-- The principal Gram entry differs from its residue by an error of order
`N ^ d + M ^ d`. The constant depends on the line, points, character modulus,
and coefficient data, and is uniform in both positive smoothing scales. -/
public theorem norm_jutila_halasz_principal_error_le {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (heq : χ * ψ⁻¹ = 1) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re)
    {d : ℝ} (hd : -1 < d) (hl : d < (-(s + (starRingEnd ℂ) t)).re) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let z := s + (starRingEnd ℂ) t
    let ξ : DirichletCharacter ℂ q := 1
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {M N : ℝ},
          1 ≤ M →
            1 ≤ N →
            ‖(∑' n,
                    (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
                      (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) -
                  jutilaHalaszMellin M N (-z) *
                    (jutilaHalaszCorrelation S c ξ 1 * ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹))‖ ≤
              C * (N ^ d + M ^ d) := by
  intro P z ξ
  have hz : 0 ≤ z.re := by
    dsimp only [z]
    rw [Complex.add_re, Complex.conj_re]
    exact add_nonneg hs ht
  have hd₀ : d < 0 :=
    hl.trans_le
      (by
        rw [Complex.neg_re]; exact neg_nonpos.mpr hz)
  let ε := (-z).re - d
  obtain ⟨B, hB, hbound⟩ := jutila_halasz_principal_growth (q := q) S c hd (sub_pos.mpr hl) hz
  let u (y : ℝ) : ℂ := (d : ℂ) + Complex.I * y
  let g (y : ℝ) : ℝ := B * (1 + ‖u y‖ ^ 2)
  let K (v : ℂ) := jutilaHalaszCorrelation S c ξ (1 + z + v) * ξ.LFunction (1 + z + v)
  have hg : MeasureTheory.Integrable (fun y : ℝ ↦ ‖Complex.Gamma (u y)‖ * g y) := by
    simpa only [u, g, mul_comm Complex.I, mul_left_comm B] using
      (Analysis.integrable_Gamma_negative_mul_sq hd hd₀).const_mul B
  have hK (y : ℝ) : ‖K (u y)‖ ≤ g y := by
    have hre : (u y).re = d := by
      simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hdist : ε ≤ ‖z + u y‖ := by
      have hnorm := Complex.abs_re_le_norm (z + u y)
      have hneg : z.re + d < 0 := by
        rw [Complex.neg_re] at hl
        linarith only [hl]
      rw [Complex.add_re, hre, abs_of_neg hneg] at hnorm
      dsimp only [ε]
      rw [Complex.neg_re]
      linarith only [hnorm]
    exact hbound _ (hre.symm ▸ ⟨le_rfl, hd₀.le.trans zero_le_one⟩) hdist
  let I := ∫ y : ℝ, ‖Complex.Gamma (u y)‖ * g y
  have hI : 0 ≤ I :=
    MeasureTheory.integral_nonneg
      (fun _ ↦ mul_nonneg (norm_nonneg _) (mul_nonneg hB (add_nonneg zero_le_one (sq_nonneg _))))
  refine ⟨(1 / (2 * Real.pi)) * I, mul_nonneg jutila_normalization_nonneg hI, ?_⟩
  intro M N hM hN
  rw [jutila_halasz_gram_principal S c χ ψ s t heq hs ht hM hN hd hl, add_sub_cancel_right]
  have h :=
    norm_jutila_halasz_integral_le (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hN) hd₀ K g hg hK
  exact
    h.trans_eq
      (by
        change _ * (_ * I) = _; ring)

/-- The regularized scale difference is the integral of the complex
exponential between the logarithms of the two positive scales. The identity
also holds at the origin, where the integral is the logarithmic separation. -/
public theorem jutila_halasz_mellin_log_integral {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (u : ℂ) :
    jutilaHalaszMellin M N u =
      Complex.Gamma (u + 1) * ∫ x in Real.log M..Real.log N, Complex.exp ((x : ℂ) * u) := by
  by_cases hu : u = 0
  · subst u
    simp only [jutila_halasz_mellin_zero hM hN, zero_add, Complex.Gamma_one, one_mul, mul_zero,
      Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one,
      Complex.ofReal_sub]
  have hder (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * u) / u) (Complex.exp ((x : ℂ) * u)) x := by
    have h := (((hasDerivAt_id (x : ℂ)).mul_const u).cexp).comp_ofReal.div_const u
    simpa only [id_eq, one_mul, mul_div_cancel_right₀ _ hu] using h
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * u)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
      (hcont.intervalIntegrable _ _),
    jutila_halasz_mellin_eq M N hu, Complex.Gamma_add_one _ hu]
  have hpow {Y : ℝ} (hY : 0 < Y) : (Y : ℂ) ^ u = Complex.exp ((Real.log Y : ℂ) * u) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'), ← Complex.ofReal_log hY.le]
  rw [hpow hM, hpow hN, ← sub_div, mul_assoc, mul_left_comm u, mul_div_cancel₀ _ hu]

/-- In the closed left half-plane, the logarithmic-scale integral gives a
uniform bound even if the pole approaches the origin. -/
public theorem norm_jutila_halasz_mellin_log_le {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) {u : ℂ}
    (hu : u.re ≤ 0) :
    ‖jutilaHalaszMellin M N u‖ ≤ ‖Complex.Gamma (u + 1)‖ * (Real.log N - Real.log M) := by
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := hM₀.trans_le hMN
  have hlog := Real.log_le_log hM₀ hMN
  rw [jutila_halasz_mellin_log_integral hM₀ hN₀, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.log M) (b := Real.log N) (C := 1)
      (f := fun x : ℝ ↦ Complex.exp ((x : ℂ) * u))
      (fun x hx ↦ by
        have hx' := Set.mem_Ioc.mp ((Set.uIoc_of_le hlog) ▸ hx)
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        exact
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos ((Real.log_nonneg hM).trans hx'.1.le) hu))
  simpa only [one_mul, abs_of_nonneg (sub_nonneg.mpr hlog)] using h

/-- At every Mellin variable, the derivative with respect to the logarithm
of the upper smoothing scale is a single exponential times Gamma. -/
public theorem hasDerivAt_jutila_halasz_log_scale {M : ℝ} (hM : 0 < M) (u : ℂ) (b : ℝ) :
    HasDerivAt (fun x : ℝ ↦ jutilaHalaszMellin M (Real.exp x) u)
      (Complex.Gamma (u + 1) * Complex.exp ((b : ℂ) * u)) b := by
  have hc : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * u)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have h :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (Real.log M) b)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert h.const_mul (Complex.Gamma (u + 1)) using 1
  funext x
  rw [jutila_halasz_mellin_log_integral hM (Real.exp_pos x), Real.log_exp]

/-- Integrating the exponential in a real logarithmic coordinate introduces
one factor of the inverse Mellin variable. -/
private theorem jutila_log_exp_integral {u : ℂ} (hu : u ≠ 0) (a b : ℝ) :
    (∫ x in a..b, Complex.exp ((x : ℂ) * u)) =
      (Complex.exp ((b : ℂ) * u) - Complex.exp ((a : ℂ) * u)) / u := by
  have hder (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * u) / u) (Complex.exp ((x : ℂ) * u)) x := by
    have h := (((hasDerivAt_id (x : ℂ)).mul_const u).cexp).comp_ofReal.div_const u
    simpa only [id_eq, one_mul, mul_div_cancel_right₀ _ hu] using h
  have hc : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * u)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x) (hc.intervalIntegrable _ _),
    sub_div]

/-- Exponentiating a real log-scale gives a positive base whose complex power
uses the original real log-scale. -/
private theorem jutila_log_scale_cpow (x : ℝ) (u : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ u = Complex.exp ((x : ℂ) * u) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'), ←
    Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]

/-- Integrating the Mellin kernel over the logarithm of its upper scale
produces a second divided exponential difference and the fixed lower endpoint. -/
public theorem jutila_halasz_log_scale_integral (M : ℝ) {u : ℂ} (hu : u ≠ 0) (a b : ℝ) :
    (∫ x in a..b, jutilaHalaszMellin M (Real.exp x) u) =
      Complex.Gamma u *
        ((Complex.exp ((b : ℂ) * u) - Complex.exp ((a : ℂ) * u)) / u -
          ((b - a : ℝ) : ℂ) * (M : ℂ) ^ u) := by
  have hc : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * u)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  simp only [jutila_halasz_mellin_eq M (Real.exp _) hu, jutila_log_scale_cpow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    jutila_log_exp_integral hu, intervalIntegral.integral_const, Complex.real_smul]

/-- Averaging the principal residue over the upper logarithmic scale introduces
an extra division by the nonzero pole position in the endpoint contribution. -/
public theorem jutila_halasz_principal_residue_average {q : ℕ} (S : Finset ℕ) (c : ℕ → ℚ) (M : ℝ)
    {z : ℂ} (hz : z ≠ 0) (a b : ℝ) :
    let R :=
      jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
    (∫ x in a..b, jutilaHalaszMellin M (Real.exp x) (-z) * R) =
      Complex.Gamma (-z) *
        ((Complex.exp ((b : ℂ) * (-z)) - Complex.exp ((a : ℂ) * (-z))) / (-z) -
          ((b - a : ℝ) : ℂ) * (M : ℂ) ^ (-z)) *
        R := by
  intro R
  rw [intervalIntegral.integral_mul_const, jutila_halasz_log_scale_integral M (neg_ne_zero.mpr hz)]

/-- At the coincident pole the average uses the midpoint of the logarithmic
scale interval. This gives the diagonal contribution without dividing by zero. -/
public theorem jutila_halasz_diagonal_residue_average {q : ℕ} (S : Finset ℕ) (c : ℕ → ℚ) {M : ℝ}
    (hM : 0 < M) (a b : ℝ) :
    let R :=
      jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
    (∫ x in a..b, jutilaHalaszMellin M (Real.exp x) 0 * R) =
      (((b - a) * ((a + b) / 2 - Real.log M) : ℝ) : ℂ) * R := by
  intro R
  simp only [intervalIntegral.integral_mul_const, jutila_halasz_mellin_zero hM (Real.exp_pos _),
    Real.log_exp]
  congr 1
  have hder (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((x ^ 2 / 2 - x * Real.log M : ℝ) : ℂ)) ((x - Real.log M : ℝ) : ℂ)
      x := by
    convert
      ((((hasDerivAt_id x).pow 2).div_const 2).sub
          ((hasDerivAt_id x).mul_const (Real.log M))).ofReal_comp using
      1
    · rfl
    · norm_num only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, one_mul]
      push_cast
      ring
  have hc : Continuous (fun x : ℝ ↦ ((x - Real.log M : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x) (hc.intervalIntegrable _ _)]
  push_cast
  ring

/-- Integrating the Mellin kernel over both logarithmic scales gives a
divided endpoint difference for each interval. The constant `R` may be the
principal correlation times its Euler factor. -/
public theorem jutila_halasz_two_scale_integral {u : ℂ} (hu : u ≠ 0) (R : ℂ) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, jutilaHalaszMellin (Real.exp x) (Real.exp y) u * R) =
      Complex.Gamma u *
        (((b - a : ℝ) : ℂ) * (Complex.exp ((d : ℂ) * u) - Complex.exp ((c : ℂ) * u)) / u -
          ((d - c : ℝ) : ℂ) * (Complex.exp ((b : ℂ) * u) - Complex.exp ((a : ℂ) * u)) / u) *
        R := by
  have hc : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * u)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  simp only [intervalIntegral.integral_mul_const (r := R), jutila_halasz_log_scale_integral _ hu,
    jutila_log_scale_cpow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((hc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const, Complex.real_smul, intervalIntegral.integral_const_mul,
    jutila_log_exp_integral hu]
  ring

/-- At the origin the two logarithmic intervals contribute their widths
times the difference of their midpoints, with the fixed residue factor `R`. -/
public theorem jutila_halasz_two_scale_zero_integral (R : ℂ) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, jutilaHalaszMellin (Real.exp x) (Real.exp y) 0 * R) =
      (((b - a) * (d - c) * ((c + d) / 2 - (a + b) / 2) : ℝ) : ℂ) * R := by
  have hlin (x : ℝ) (e f : ℝ) :
    (∫ y in e..f, ((y - x : ℝ) : ℂ)) = (((f - e) * ((e + f) / 2 - x) : ℝ) : ℂ) := by
    have hder (y : ℝ) :
      HasDerivAt (fun y : ℝ ↦ ((y ^ 2 / 2 - y * x : ℝ) : ℂ)) ((y - x : ℝ) : ℂ) y := by
      convert
        ((((hasDerivAt_id y).pow 2).div_const 2).sub
            ((hasDerivAt_id y).mul_const x)).ofReal_comp using
        1
      · rfl
      · norm_num only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, one_mul]
        push_cast
        ring
    have hc : Continuous (fun y : ℝ ↦ ((y - x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hder y)
        (hc.intervalIntegrable _ _)]
    push_cast
    ring
  simp only [jutila_halasz_mellin_zero (Real.exp_pos _) (Real.exp_pos _), Real.log_exp,
    intervalIntegral.integral_mul_const (r := R), hlin]
  congr 1
  push_cast
  rw [intervalIntegral.integral_const_mul]
  have hflip (x : ℝ) : ((c : ℂ) + (d : ℂ)) / 2 - (x : ℂ) = -((x - (c + d) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  simp only [hflip, intervalIntegral.integral_neg, hlin]
  push_cast
  ring

/-- For nonnegative logarithmic intervals and a nonzero pole in the closed
left half-plane, the two-scale residue integral has inverse-square decay in
the pole position, in addition to the shifted Gamma factor. -/
public theorem norm_jutila_halasz_two_scale_integral_le {u : ℂ} (hu : u ≠ 0) (hre : u.re ≤ 0)
    (R : ℂ) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    ‖∫ x in a..b, ∫ y in c..d, jutilaHalaszMellin (Real.exp x) (Real.exp y) u * R‖ ≤
      ‖Complex.Gamma (u + 1)‖ / ‖u‖ ^ 2 * (2 * ((b - a) + (d - c))) * ‖R‖ := by
  have he {x : ℝ} (hx : 0 ≤ x) : ‖Complex.exp ((x : ℂ) * u)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx hre)
  have hdiff {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ‖Complex.exp ((v : ℂ) * u) - Complex.exp ((w : ℂ) * u)‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (he hv) (he hw)).trans_eq (by norm_num only))
  let E :=
    ((b - a : ℝ) : ℂ) * (Complex.exp ((d : ℂ) * u) - Complex.exp ((c : ℂ) * u)) -
      ((d - c : ℝ) : ℂ) * (Complex.exp ((b : ℂ) * u) - Complex.exp ((a : ℂ) * u))
  have hE : ‖E‖ ≤ 2 * ((b - a) + (d - c)) := by
    dsimp only [E]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
    exact
      (add_le_add (mul_le_mul_of_nonneg_left (hdiff (hc.trans hcd) hc) (sub_nonneg.mpr hab))
            (mul_le_mul_of_nonneg_left (hdiff (ha.trans hab) ha) (sub_nonneg.mpr hcd))).trans_eq
        (by ring)
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [jutila_halasz_two_scale_integral hu, ← sub_div, norm_mul, norm_mul, norm_div]
  change ‖Complex.Gamma u‖ * (‖E‖ / ‖u‖) * ‖R‖ ≤ _
  rw [Complex.Gamma_add_one _ hu, norm_mul]
  have hnorm : ‖u‖ * ‖Complex.Gamma u‖ / ‖u‖ ^ 2 = ‖Complex.Gamma u‖ / ‖u‖ := by
    rw [sq, mul_div_mul_left _ _ hun]
  rw [hnorm, ← mul_div_assoc, mul_div_right_comm ‖Complex.Gamma u‖]
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (div_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)

/-- A measurable function bounded on a logarithmic rectangle has integrable
sections and an integrable inner integral. This justifies subtracting the
principal residue inside the double average. -/
private theorem intervalIntegrable_scale_sections {f : ℝ × ℝ → ℂ} (hf : Measurable f)
    {a b c d C : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hbound : ∀ x ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, ‖f (x, y)‖ ≤ C) :
    (∀ x ∈ Set.Ioc a b, IntervalIntegrable (fun y ↦ f (x, y)) MeasureTheory.volume c d) ∧
      IntervalIntegrable (fun x ↦ ∫ y in c..d, f (x, y)) MeasureTheory.volume a b := by
  have hsection (x : ℝ) (hx : x ∈ Set.Ioc a b) :
    IntervalIntegrable (fun y ↦ f (x, y)) MeasureTheory.volume c d := by
    refine
      (intervalIntegrable_const (c := C)).mono_fun'
        (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with y hy
    exact hbound x hx y ((Set.uIoc_of_le hcd) ▸ hy)
  refine ⟨hsection, (intervalIntegrable_const (c := C * |d - c|)).mono_fun' ?_ ?_⟩
  · simp only [intervalIntegral.integral_of_le hcd]
    exact hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
    exact
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun y hy ↦ hbound x ((Set.uIoc_of_le hab) ▸ hx) y ((Set.uIoc_of_le hcd) ▸ hy))

/-- The difference of rectangular integrals of bounded measurable functions
is controlled by the pointwise discrepancy times the area of the rectangle. -/
private theorem norm_scale_integral_sub_le {f g : ℝ × ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    {a b c d C B : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hB : ∀ x ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, ‖g (x, y)‖ ≤ B)
    (hC : ∀ x ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, ‖f (x, y) - g (x, y)‖ ≤ C) :
    ‖(∫ x in a..b, ∫ y in c..d, f (x, y)) - ∫ x in a..b, ∫ y in c..d, g (x, y)‖ ≤
      C * (d - c) * (b - a) := by
  have hF (x : ℝ) (hx : x ∈ Set.Ioc a b) (y : ℝ) (hy : y ∈ Set.Ioc c d) : ‖f (x, y)‖ ≤ C + B := by
    rw [← sub_add_cancel (f (x, y)) (g (x, y))]
    exact (norm_add_le _ _).trans (add_le_add (hC x hx y hy) (hB x hx y hy))
  obtain ⟨hfsec, hfouter⟩ := intervalIntegrable_scale_sections hf hab hcd hF
  obtain ⟨hgsec, hgouter⟩ := intervalIntegrable_scale_sections hg hab hcd hB
  rw [← intervalIntegral.integral_sub hfouter hgouter]
  rw [← abs_of_nonneg (sub_nonneg.mpr hab), ← abs_of_nonneg (sub_nonneg.mpr hcd)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ Set.Ioc a b := (Set.uIoc_of_le hab) ▸ hx
  rw [← intervalIntegral.integral_sub (hfsec x hx') (hgsec x hx')]
  exact
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y hy ↦ hC x hx' y ((Set.uIoc_of_le hcd) ▸ hy))

/-- The Gram series is jointly measurable in its two real log-scales. Use
the absolutely convergent smoothed correlation series to take a pointwise limit. -/
private theorem measurable_jutila_halasz_log_gram {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    Measurable
      (fun xy : ℝ × ℝ ↦
        ∑' n,
          (jutilaHalaszWeight (Real.exp xy.1) (Real.exp xy.2) n : ℂ) *
            (P n * χ n * (n : ℂ) ^ (-s)) *
            (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) := by
  intro P
  let z := 1 + (s + (starRingEnd ℂ) t)
  let f (n : ℕ) := (χ * ψ⁻¹) n * (P n) ^ 2
  have hz : 1 < (z + 1).re := by
    dsimp only [z]
    simp only [Complex.add_re, Complex.one_re, Complex.conj_re]
    linarith only [hs, ht]
  have hsum : LSeriesSummable f (z + 1) :=
    (jutila_halasz_correlation_hasSum S c (χ * ψ⁻¹) hz).summable
  let F (n : ℕ) (xy : ℝ × ℝ) :=
    LSeries.term f z n *
      ((Real.exp (-(((max 1 n : ℕ) : ℝ) / Real.exp xy.2)) -
          Real.exp (-(((max 1 n : ℕ) : ℝ) / Real.exp xy.1))) :
        ℂ)
  have hF (n : ℕ) : Continuous (F n) := by
    have hconst : Continuous (fun _ : ℝ × ℝ ↦ ((max 1 n : ℕ) : ℝ)) := continuous_const
    have hx :=
      (hconst.div (Real.continuous_exp.comp continuous_fst)
          (fun x : ℝ × ℝ ↦ (Real.exp_pos x.1).ne')).neg
    have hy :=
      (hconst.div (Real.continuous_exp.comp continuous_snd)
          (fun x : ℝ × ℝ ↦ (Real.exp_pos x.2).ne')).neg
    exact
      continuous_const.mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp hy)).sub
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hx)))
  refine
    measurable_of_tendsto_metrizable (f := fun k xy ↦ ∑ n ∈ Finset.range k, F n xy)
      (fun _ ↦ (continuous_finsetSum _ fun n _ ↦ hF n).measurable) (tendsto_pi_nhds.mpr ?_)
  intro xy
  rw [jutila_halasz_gram_eq_series S c χ ψ s t]
  have hconv : Summable (fun n ↦ F n xy) := by
    simpa only [F, Complex.ofReal_sub, mul_sub] using
      (jutila_smoothed_term_summable (Real.exp_pos xy.2) hsum).sub
        (jutila_smoothed_term_summable (Real.exp_pos xy.1) hsum)
  exact hconv.hasSum.tendsto_sum_nat

/-- The scale-integrated principal Gram entry equals the scale-integrated
residue up to a decaying error. The constant is independent of both intervals. -/
public theorem jutila_halasz_principal_avg_error {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (heq : χ * ψ⁻¹ = 1) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re)
    {δ : ℝ} (hd : -1 < δ) (hl : δ < (-(s + (starRingEnd ℂ) t)).re) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let z := s + (starRingEnd ℂ) t
    let R :=
      jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {a b e f : ℝ},
          0 ≤ a →
            a ≤ b →
            b ≤ e →
            e ≤ f →
            ‖(∫ x in a..b,
                    ∫ y in e..f,
                      ∑' n,
                        (jutilaHalaszWeight (Real.exp x) (Real.exp y) n : ℂ) *
                          (P n * χ n * (n : ℂ) ^ (-s)) *
                          (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))) -
                  ∫ x in a..b, ∫ y in e..f, jutilaHalaszMellin (Real.exp x) (Real.exp y) (-z) * R‖ ≤
              C * ((Real.exp a) ^ δ + (Real.exp e) ^ δ) * (f - e) * (b - a) := by
  intro P z R
  obtain ⟨C, hC, herr⟩ := norm_jutila_halasz_principal_error_le S c χ ψ s t heq hs ht hd hl
  refine ⟨C, hC, ?_⟩
  intro a b e f ha hab hbe hef
  have hz : 0 ≤ z.re := by
    simp only [z, Complex.add_re, Complex.conj_re]
    exact add_nonneg hs ht
  have hδ : δ ≤ 0 :=
    hl.le.trans
      (by
        rw [Complex.neg_re]; exact neg_nonpos.mpr hz)
  let g (xy : ℝ × ℝ) := jutilaHalaszMellin (Real.exp xy.1) (Real.exp xy.2) (-z) * R
  have hg : Continuous g := by
    by_cases hzero : z = 0
    · simp only [g, hzero, neg_zero, jutila_halasz_mellin_zero (Real.exp_pos _) (Real.exp_pos _),
        Real.log_exp]
      exact
        (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_fst)).mul continuous_const
    · simp only [g, jutila_halasz_mellin_eq _ _ (neg_ne_zero.mpr hzero), jutila_log_scale_cpow]
      exact
        (continuous_const.mul
              ((Complex.continuous_exp.comp
                    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).sub
                (Complex.continuous_exp.comp
                  ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))).mul
          continuous_const
  apply
    norm_scale_integral_sub_le (measurable_jutila_halasz_log_gram S c χ ψ s t hs ht) hg.measurable
      hab hef (B := ‖Complex.Gamma (-z + 1)‖ * (f - a) * ‖R‖)
  · intro x hx y hy
    have hxy : x ≤ y := hx.2.trans (hbe.trans hy.1.le)
    have hh :=
      norm_jutila_halasz_mellin_log_le (Real.one_le_exp_iff.mpr (ha.trans hx.1.le))
        (Real.exp_le_exp.mpr hxy) (u := -z)
        (by
          rw [Complex.neg_re]; exact neg_nonpos.mpr hz)
    dsimp only [g]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact
      hh.trans
        (by
          rw [Real.log_exp, Real.log_exp]
          exact mul_le_mul_of_nonneg_left (sub_le_sub hy.2 hx.1.le) (norm_nonneg _))
  · intro x hx y hy
    have h :=
      herr (M := Real.exp x) (N := Real.exp y) (Real.one_le_exp_iff.mpr (ha.trans hx.1.le))
        (Real.one_le_exp_iff.mpr (ha.trans (hab.trans (hbe.trans hy.1.le))))
    exact
      h.trans
        (mul_le_mul_of_nonneg_left
          (add_le_add
              (Real.rpow_le_rpow_of_nonpos (Real.exp_pos e) (Real.exp_le_exp.mpr hy.1.le) hδ)
              (Real.rpow_le_rpow_of_nonpos (Real.exp_pos a) (Real.exp_le_exp.mpr hx.1.le)
                hδ) |>.trans_eq
            (add_comm _ _))
          hC)

/-- For a principal quotient the integrated Gram entry is bounded by the
averaged residue and the uniform contour error. The residue uses midpoint
separation at the origin and inverse-square decay at every nonzero pole. -/
public theorem norm_jutila_halasz_principal_average_le {q : ℕ} [NeZero q] (S : Finset ℕ) (c : ℕ → ℚ)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (heq : χ * ψ⁻¹ = 1) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re)
    {δ : ℝ} (hd : -1 < δ) (hl : δ < (-(s + (starRingEnd ℂ) t)).re) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let z := s + (starRingEnd ℂ) t
    let R :=
      jutilaHalaszCorrelation S c (1 : DirichletCharacter ℂ q) 1 *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {a b e f : ℝ},
          0 ≤ a →
            a ≤ b →
            b ≤ e →
            e ≤ f →
            ‖∫ x in a..b,
                  ∫ y in e..f,
                    ∑' n,
                      (jutilaHalaszWeight (Real.exp x) (Real.exp y) n : ℂ) *
                        (P n * χ n * (n : ℂ) ^ (-s)) *
                        (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
              C * ((Real.exp a) ^ δ + (Real.exp e) ^ δ) * (f - e) * (b - a) +
                (if z = 0 then (b - a) * (f - e) * ((e + f) / 2 - (a + b) / 2)
                  else ‖Complex.Gamma (1 - z)‖ / ‖z‖ ^ 2 * (2 * ((b - a) + (f - e)))) *
                  ‖R‖ := by
  intro P z R
  obtain ⟨C, hC, herr⟩ := jutila_halasz_principal_avg_error S c χ ψ s t heq hs ht hd hl
  refine ⟨C, hC, ?_⟩
  intro a b e f ha hab hbe hef
  let G :=
    ∫ x in a..b,
      ∫ y in e..f,
        ∑' n,
          (jutilaHalaszWeight (Real.exp x) (Real.exp y) n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
            (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))
  let I := ∫ x in a..b, ∫ y in e..f, jutilaHalaszMellin (Real.exp x) (Real.exp y) (-z) * R
  change ‖G‖ ≤ _
  calc
    ‖G‖ ≤ ‖G - I‖ + ‖I‖ := by simpa only [sub_add_cancel] using norm_add_le (G - I) I
    _ ≤ _ :=
      add_le_add (herr ha hab hbe hef)
        (by
          by_cases hz : z = 0
          · have hm : 0 ≤ (e + f) / 2 - (a + b) / 2 := by linarith only [hab, hbe, hef]
            simp only [I, hz, neg_zero, ite_true, jutila_halasz_two_scale_zero_integral, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab),
              abs_of_nonneg (sub_nonneg.mpr hef), abs_of_nonneg hm, le_refl]
          · have hre : (-z).re ≤ 0 := by
              simp only [z, Complex.neg_re, Complex.add_re, Complex.conj_re]
              exact neg_nonpos.mpr (add_nonneg hs ht)
            simpa only [I, ite_eq_right hz, norm_neg, sub_eq_add_neg, add_comm (-z) 1] using
              norm_jutila_halasz_two_scale_integral_le (neg_ne_zero.mpr hz) hre R ha hab
                (ha.trans (hab.trans hbe)) hef)

/-- For a fixed height, the sum of averaged principal residues at separated
neighboring heights is bounded independently of their number. The residue
factor is shared by the row, and `A` bounds the shifted Gamma factor. -/
public theorem jutila_halasz_residue_row_le (H : Finset ℝ) (t : ℝ) (u : ℝ → ℂ) {η A : ℝ}
    (hη : 0 < η) (hsep : ∀ v ∈ H, ∀ w ∈ H, v ≠ w → η ≤ |v - w|) (hgap : ∀ v ∈ H, η ≤ |v - t|)
    (him : ∀ v ∈ H, (u v).im = v - t) (hre : ∀ v ∈ H, (u v).re ≤ 0) (hA : 0 ≤ A)
    (hΓ : ∀ v ∈ H, ‖Complex.Gamma (u v + 1)‖ ≤ A) (R : ℂ) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (hcd : c ≤ d) :
    (∑ v ∈ H, ‖∫ x in a..b, ∫ y in c..d, jutilaHalaszMellin (Real.exp x) (Real.exp y) (u v) * R‖) ≤
      (A * (2 * ((b - a) + (d - c))) * ‖R‖) * (4 / η ^ 2) := by
  let E : ℝ ↪ ℝ :=
    ⟨fun x ↦ x - t, fun _ _ h ↦ by simpa only [sub_add_cancel] using congrArg (fun v ↦ v + t) h⟩
  have hrow : ∑ v ∈ H, ((v - t) ^ 2)⁻¹ ≤ 4 / η ^ 2 := by
    have h :=
      sum_inv_sq_of_abs_sep (S := H.map E) hη
        (by
          intro x hx y hy hxy
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
          change η ≤ |v - t - (w - t)|
          rw [show v - t - (w - t) = v - w by ring]
          exact hsep v hv w hw (fun h ↦ hxy (congrArg E h)))
        (by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
          exact hgap v hv)
    rw [Finset.sum_map] at h
    exact h
  let B := A * (2 * ((b - a) + (d - c))) * ‖R‖
  have hwidth := mul_nonneg zero_le_two (add_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))
  have hpoint (v : ℝ) (hv : v ∈ H) :
    ‖∫ x in a..b, ∫ y in c..d, jutilaHalaszMellin (Real.exp x) (Real.exp y) (u v) * R‖ ≤
      B * ((v - t) ^ 2)⁻¹ := by
    have hdist := Complex.abs_im_le_norm (u v)
    rw [him v hv] at hdist
    have hpos := hη.trans_le (hgap v hv)
    have hne : u v ≠ 0 := norm_ne_zero_iff.mp ((hpos.trans_le hdist).ne')
    have hsq := pow_le_pow_left₀ (abs_nonneg (v - t)) hdist 2
    rw [sq_abs] at hsq
    have hsq₀ : 0 < (v - t) ^ 2 := by
      rw [← sq_abs (v - t)]
      exact pow_pos hpos _
    refine (norm_jutila_halasz_two_scale_integral_le hne (hre v hv) R ha hab hc hcd).trans ?_
    calc
      _ ≤ (A / (v - t) ^ 2) * (2 * ((b - a) + (d - c))) * ‖R‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div₀ hA (hΓ v hv) hsq₀ hsq) hwidth) (norm_nonneg _)
      _ = _ := by
        dsimp only [B]; ring
  calc
    _ ≤ ∑ v ∈ H, B * ((v - t) ^ 2)⁻¹ := Finset.sum_le_sum hpoint
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hrow (mul_nonneg (mul_nonneg hA hwidth) (norm_nonneg _))

/-- The averaged nonprincipal Gram entry inherits scale decay and an explicit
Abel majorant. A common bound `H` on the shifted spectral arguments makes the
constant uniform over all nonprincipal pairs in a bounded-height family. -/
private theorem norm_jutila_halasz_average_growth_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re)
    (ht : 0 ≤ t.re) {δ H B₀ : ℝ} (hd : -1 < δ) (hd₀ : δ < 0)
    (hH : ‖1 + (s + (starRingEnd ℂ) t)‖ ≤ H) (hB₀ : 0 ≤ B₀)
    (hL₀ : ∀ {v : ℂ}, 0 < v.re → ‖(χ * ψ⁻¹).LFunction v‖ ≤ B₀ * ‖v‖ / v.re) {a b e f : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 ≤ e) (hef : e ≤ f) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let D :=
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
    let I := ∫ y : ℝ, ‖Complex.Gamma ((δ : ℂ) + Complex.I * y)‖ * (H + ‖(δ : ℂ) + Complex.I * y‖)
    ‖∫ x in a..b,
          ∫ y in e..f,
            ∑' n,
              (jutilaHalaszWeight (Real.exp x) (Real.exp y) n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
                (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
      ((1 / (2 * Real.pi)) * ((D * (B₀ / (1 + δ))) * I)) * ((Real.exp a) ^ δ + (Real.exp e) ^ δ) *
        (f - e) *
        (b - a) := by
  intro P D I
  let ρ : ℂ := 1 + (s + (starRingEnd ℂ) t)
  let u (y : ℝ) : ℂ := (δ : ℂ) + Complex.I * y
  let J (A : ℝ) := ∫ y : ℝ, ‖Complex.Gamma (u y)‖ * (A + ‖u y‖)
  have hH₀ : 0 ≤ H := (norm_nonneg ρ).trans hH
  have hI : 0 ≤ I :=
    MeasureTheory.integral_nonneg
      (fun _ ↦ mul_nonneg (norm_nonneg _) (add_nonneg hH₀ (norm_nonneg _)))
  have hJ : J ‖ρ‖ ≤ I := by
    have hi {A : ℝ} (hA : 0 ≤ A) :
      MeasureTheory.Integrable (fun y : ℝ ↦ ‖Complex.Gamma (u y)‖ * (A + ‖u y‖)) := by
      simpa only [u, mul_comm Complex.I] using
        Analysis.integrable_Gamma_negative_mul_linear hd hd₀ hA
    exact
      MeasureTheory.integral_mono (hi (norm_nonneg _)) (hi hH₀)
        (fun y ↦ mul_le_mul_of_nonneg_left (add_le_add hH le_rfl) (norm_nonneg _))
  let K := (1 / (2 * Real.pi)) * ((D * (B₀ / (1 + δ))) * I)
  have hD : 0 ≤ D := by exact jutila_corr_mass_nonneg S c
  have hden : 0 < 1 + δ := by linarith only [hd]
  have hDB := mul_nonneg hD (div_nonneg hB₀ hden.le)
  have hK : 0 ≤ K := mul_nonneg jutila_normalization_nonneg (mul_nonneg hDB hI)
  change _ ≤ K * _ * _ * _
  rw [← abs_of_nonneg (sub_nonneg.mpr hab), ← abs_of_nonneg (sub_nonneg.mpr hef)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hx' := Set.mem_Ioc.mp ((Set.uIoc_of_le hab) ▸ hx)
  have hy' := Set.mem_Ioc.mp ((Set.uIoc_of_le hef) ▸ hy)
  have hp :=
    norm_jutila_halasz_gram_growth_le hq S c χ ψ s t hne hs ht
      (Real.one_le_exp_iff.mpr (ha.trans hx'.1.le)) (Real.one_le_exp_iff.mpr (he.trans hy'.1.le)) hd
      hd₀ hB₀ hL₀
  calc
    _ ≤ _ := hp
    _ =
        ((1 / (2 * Real.pi)) * ((D * (B₀ / (1 + δ))) * J ‖ρ‖)) *
          ((Real.exp y) ^ δ + (Real.exp x) ^ δ) :=
      by
      dsimp only [u, J, D, ρ]; ring
    _ ≤ K * ((Real.exp y) ^ δ + (Real.exp x) ^ δ) := by
      exact
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hDB) jutila_normalization_nonneg)
          (add_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
            (Real.rpow_nonneg (Real.exp_pos _).le _))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [add_comm ((Real.exp a) ^ δ)]
      exact
        add_le_add
          (Real.rpow_le_rpow_of_nonpos (Real.exp_pos e) (Real.exp_le_exp.mpr hy'.1.le) hd₀.le)
          (Real.rpow_le_rpow_of_nonpos (Real.exp_pos a) (Real.exp_le_exp.mpr hx'.1.le) hd₀.le)

/-- The modulus bound for character prefixes gives a uniform upper bound for
the two-scale nonprincipal Gram average. -/
public theorem norm_jutila_halasz_nonprincipal_avg_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re)
    (ht : 0 ≤ t.re) {δ H : ℝ} (hd : -1 < δ) (hd₀ : δ < 0) (hH : ‖1 + (s + (starRingEnd ℂ) t)‖ ≤ H)
    {a b e f : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 ≤ e) (hef : e ≤ f) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let D :=
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
    let I := ∫ y : ℝ, ‖Complex.Gamma ((δ : ℂ) + Complex.I * y)‖ * (H + ‖(δ : ℂ) + Complex.I * y‖)
    ‖∫ x in a..b,
          ∫ y in e..f,
            ∑' n,
              (jutilaHalaszWeight (Real.exp x) (Real.exp y) n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
                (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
      ((1 / (2 * Real.pi)) * ((D * ((q : ℝ) / (1 + δ))) * I)) *
        ((Real.exp a) ^ δ + (Real.exp e) ^ δ) *
        (f - e) *
        (b - a) := by
  exact
    norm_jutila_halasz_average_growth_le hq S c χ ψ s t hne hs ht hd hd₀ hH (Nat.cast_nonneg q)
      (DirichletL.norm_lFunction_le hq hne) ha hab he hef

/-- When the pole position is near zero, bound its two-scale integral by the
logarithmic separation instead of dividing by the pole position. This applies
to diagonal pairs even if their real parts are positive. -/
public theorem norm_jutila_halasz_two_scale_near_le {u : ℂ} (hu : u.re ≤ 0) (R : ℂ) {a b e f : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbe : b ≤ e) (hef : e ≤ f) :
    ‖∫ x in a..b, ∫ y in e..f, jutilaHalaszMellin (Real.exp x) (Real.exp y) u * R‖ ≤
      (‖Complex.Gamma (u + 1)‖ * (f - a) * ‖R‖) * (f - e) * (b - a) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hab), ← abs_of_nonneg (sub_nonneg.mpr hef)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hx' := Set.mem_Ioc.mp ((Set.uIoc_of_le hab) ▸ hx)
  have hy' := Set.mem_Ioc.mp ((Set.uIoc_of_le hef) ▸ hy)
  have hxy := hx'.2.trans (hbe.trans hy'.1.le)
  have hm :=
    norm_jutila_halasz_mellin_log_le (Real.one_le_exp_iff.mpr (ha.trans hx'.1.le))
      (Real.exp_le_exp.mpr hxy) hu
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine hm.trans ?_
  rw [Real.log_exp, Real.log_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hy'.2 hx'.1.le) (norm_nonneg _)

/-- A bound for one-period character prefixes replaces the modulus in the
positive-half-plane Abel growth estimate. Complete character periods cancel. -/
public theorem norm_lFunction_le_prefix {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) {B : ℝ} (hB : ∀ n < q, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ B) :
    ‖χ.LFunction s‖ ≤ B * ‖s‖ / s.re := by
  rw [DirichletL.L_eq_mul_abelIntegral_of_re_pos hq hχ hs, norm_mul]
  have h := integral_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith only [hs]) zero_lt_one
  rw [show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq, Real.one_rpow] at h
  have hI :
    ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ ≤
      B * (1 / s.re) := by
    rw [← h, ← MeasureTheory.integral_const_mul]
    apply
      MeasureTheory.norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt (by linarith only [hs]) zero_lt_one).const_mul B)
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀, Complex.sub_re, Complex.neg_re,
      Complex.one_re, show -s.re - 1 = -(s.re + 1) by ring]
    rw [mul_comm B]
    exact
      mul_le_mul_of_nonneg_left (character_prefix_period_bound hχ hB _) (Real.rpow_nonneg ht₀.le _)
  exact (mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (by ring)

/-- For a primitive character, Pólya–Vinogradov gives the square-root modulus
and logarithm in the Abel growth estimate on the positive half-plane. -/
public theorem norm_primitive_lFunction_le_pv {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ (Real.sqrt q * (1 + Real.log q)) * ‖s‖ / s.re := by
  have hne : χ ≠ 1 := by
    rintro rfl
    exact
      hq.ne
        (DirichletCharacter.conductor_one.symm.trans ((DirichletCharacter.isPrimitive_def _).mp hp))
  apply norm_lFunction_le_prefix hq hne hs
  intro n hn
  exact
    (Finset.le_sup' (s := Finset.range q) (fun j ↦ ‖∑ k ∈ Finset.Icc 1 j, χ k‖)
          (Finset.mem_range.mpr hn)).trans
      (primitive_prefix_log_le hq χ hp)

/-- A nonprincipal character inherits the primitive square-root conductor
bound, with a factor of at most two for each prime in the level Euler product. -/
public theorem norm_lFunction_le_conductor_pv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤
      ((2 : ℝ) ^ q.primeFactors.card * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))) * ‖s‖ /
        s.re := by
  have hc₀ : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)
  let : NeZero χ.conductor := ⟨hc₀.ne'⟩
  have hc₁ : 1 < χ.conductor :=
    lt_of_le_of_ne hc₀ (fun h ↦ hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h.symm))
  have hp :=
    norm_primitive_lFunction_le_pv hc₁ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hs
  exact
    (DirichletL.norm_lFunction_le_primitive_mul χ hχ hs.le).trans
      ((mul_le_mul_of_nonneg_left hp (pow_nonneg zero_le_two _)).trans_eq (by ring))

/-- The nonprincipal Gram average retains the square-root conductor of the
quotient character, multiplied by the level Euler factor bound. -/
public theorem norm_jutila_halasz_average_pv_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re)
    (ht : 0 ≤ t.re) {δ H : ℝ} (hd : -1 < δ) (hd₀ : δ < 0) (hH : ‖1 + (s + (starRingEnd ℂ) t)‖ ≤ H)
    {a b e f : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 ≤ e) (hef : e ≤ f) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let D :=
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
    let I := ∫ y : ℝ, ‖Complex.Gamma ((δ : ℂ) + Complex.I * y)‖ * (H + ‖(δ : ℂ) + Complex.I * y‖)
    let m := (χ * ψ⁻¹).conductor
    let B := (2 : ℝ) ^ q.primeFactors.card * (Real.sqrt m * (1 + Real.log m))
    ‖∫ x in a..b,
          ∫ y in e..f,
            ∑' n,
              (jutilaHalaszWeight (Real.exp x) (Real.exp y) n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
                (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
      ((1 / (2 * Real.pi)) * ((D * (B / (1 + δ))) * I)) * ((Real.exp a) ^ δ + (Real.exp e) ^ δ) *
        (f - e) *
        (b - a) := by
  intro P D I m B
  have hm : (1 : ℝ) ≤ m :=
    Nat.one_le_cast.mpr (Nat.pos_of_dvd_of_pos (χ * ψ⁻¹).conductor_dvd_level (NeZero.pos q))
  have hl : 0 ≤ Real.log m := Real.log_nonneg hm
  have hB : 0 ≤ B := by
    exact
      mul_nonneg (pow_nonneg zero_le_two _)
        (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one hl))
  exact
    norm_jutila_halasz_average_growth_le hq S c χ ψ s t hne hs ht hd hd₀ hH hB
      (norm_lFunction_le_conductor_pv _ hne) ha hab he hef

/-- For a positive strip loss and natural modulus and conductor, the conductor
factor is nonnegative. Combine the inverse loss and the real power of five times
the conductor for use in the Gram and averaged bounds. -/
private theorem jutila_strip_factor_nonneg (q m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (2 : ℝ) ^ q.primeFactors.card * (2 * (2 + ε⁻¹) * (5 * m) ^ (1 / 2 + ε)) := by
  exact
    mul_nonneg (pow_nonneg zero_le_two _)
      (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_two (inv_nonneg.mpr hε.le)))
        (Real.rpow_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) _))

/-- On a shifted line inside the unit strip, the nonprincipal Gram entry
retains the square-root powers of conductor and height up to `ε`. Only a
linear Gamma moment is needed when `ε ≤ 1/2`. -/
public theorem norm_jutila_halasz_gram_strip_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re)
    (ht : 0 ≤ t.re) {δ ε H M N : ℝ} (hd : -1 < δ) (hd₀ : δ < 0)
    (hstrip : (s + (starRingEnd ℂ) t).re ≤ -δ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hH : ‖2 + (s + (starRingEnd ℂ) t)‖ ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let D :=
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
    let m := (χ * ψ⁻¹).conductor
    let B := (2 : ℝ) ^ q.primeFactors.card * (2 * (2 + ε⁻¹) * (5 * (m : ℝ)) ^ (1 / 2 + ε))
    let I := ∫ y : ℝ, ‖Complex.Gamma ((δ : ℂ) + Complex.I * y)‖ * (1 + ‖(δ : ℂ) + Complex.I * y‖)
    ‖∑' n,
          (jutilaHalaszWeight M N n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
            (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
      ((1 / (2 * Real.pi)) * (D * B * H ^ (1 / 2 + ε) * I)) * (N ^ δ + M ^ δ) := by
  intro P D m B I
  let ξ := χ * ψ⁻¹
  let z := s + (starRingEnd ℂ) t
  let u (y : ℝ) : ℂ := (δ : ℂ) + Complex.I * y
  let k : ℝ := 1 / 2 + ε
  let C := D * B * H ^ k
  let g (y : ℝ) := C * (1 + ‖u y‖)
  have hk : 0 ≤ k := by exact add_nonneg (by norm_num only) hε.le
  have hk₁ : k ≤ 1 := by
    dsimp only [k]; linarith only [hε₁]
  have hz : 0 ≤ z.re := by
    simp only [z, Complex.add_re, Complex.conj_re]
    exact add_nonneg hs ht
  have hH₁ : 1 ≤ H := by
    have h := Complex.abs_re_le_norm (2 + z)
    rw [Complex.add_re, show (2 : ℂ).re = 2 from rfl,
      abs_of_nonneg (add_nonneg zero_le_two hz)] at h
    exact (by linarith only [hz] : 1 ≤ 2 + z.re).trans (h.trans hH)
  have hH₀ := zero_le_one.trans hH₁
  have hD : 0 ≤ D := by exact jutila_corr_mass_nonneg S c
  have hB : 0 ≤ B := by exact jutila_strip_factor_nonneg q m hε
  have hg : MeasureTheory.Integrable (fun y : ℝ ↦ ‖Complex.Gamma (u y)‖ * g y) := by
    simpa only [u, g, mul_comm Complex.I, mul_left_comm C] using
      (Analysis.integrable_Gamma_negative_mul_linear hd hd₀ zero_le_one).const_mul C
  have hK (y : ℝ) :
    ‖jutilaHalaszCorrelation S c ξ (1 + z + u y) * ξ.LFunction (1 + z + u y)‖ ≤ g y := by
    let v := 1 + z + u y
    have hv : v.re = 1 + z.re + δ := by
      simp only [v, u, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hv₀ : 0 ≤ v.re := by
      rw [hv]; linarith only [hd, hz]
    have hv₁ : v.re ≤ 1 := by
      rw [hv]; linarith only [hstrip]
    have hvn : ‖v + 1‖ ≤ H * (1 + ‖u y‖) := by
      have he : v + 1 = (2 + z) + u y := by
        dsimp only [v]; ring
      rw [he]
      refine (norm_add_le _ _).trans ((add_le_add hH le_rfl).trans ?_)
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) hH₁)
    have hpow : ‖v + 1‖ ^ k ≤ H ^ k * (1 + ‖u y‖) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hvn hk).trans ?_
      rw [Real.mul_rpow hH₀ (add_nonneg zero_le_one (norm_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hH₀ _)
      exact
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) hk₁).trans_eq
          (Real.rpow_one _)
    have hL : ‖ξ.LFunction v‖ ≤ B * (H ^ k * (1 + ‖u y‖)) :=
      (DirichletL.norm_lFunction_unit_strip_le ξ hne hv₀ hv₁ hε).trans
        (mul_le_mul_of_nonneg_left hpow hB)
    rw [norm_mul]
    exact
      (mul_le_mul (norm_jutilaHalaszCorrelation_le S c ξ hv₀) hL (norm_nonneg _) hD).trans_eq
        (by
          dsimp only [g, C]; ring)
  have h := norm_jutila_halasz_gram_le hq S c χ ψ s t hne hs ht hM hN hd hd₀ g hg hK
  have he : (∫ y : ℝ, ‖Complex.Gamma (u y)‖ * g y) = C * I := by
    dsimp only [I]
    rw [← MeasureTheory.integral_const_mul]
    exact
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ mul_left_comm ‖Complex.Gamma (u y)‖ C _)
  rw [he] at h
  exact
    h.trans_eq
      (by
        dsimp only [C, k]; ring)

/-- The two-scale nonprincipal Gram average retains the unit-strip conductor
and height powers and the decay of each lower scale endpoint. -/
public theorem norm_jutila_halasz_average_strip_le {q : ℕ} [NeZero q] (hq : 1 < q) (S : Finset ℕ)
    (c : ℕ → ℚ) (χ ψ : DirichletCharacter ℂ q) (s t : ℂ) (hne : χ * ψ⁻¹ ≠ 1) (hs : 0 ≤ s.re)
    (ht : 0 ≤ t.re) {δ ε H : ℝ} (hd : -1 < δ) (hd₀ : δ < 0)
    (hstrip : (s + (starRingEnd ℂ) t).re ≤ -δ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hH : ‖2 + (s + (starRingEnd ℂ) t)‖ ≤ H) {a b e f : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 ≤ e)
    (hef : e ≤ f) :
    let P (n : ℕ) : ℂ := jutilaWeightSum S c n
    let D :=
      ∑ r ∈ S,
        ∑ j ∈ S,
          ‖((c r * c j : ℚ) : ℂ)‖ *
            ∑ U ∈ (r.primeFactors ∪ j.primeFactors).powerset, ‖(jutilaCorrCoeff r j U : ℂ)‖
    let m := (χ * ψ⁻¹).conductor
    let B := (2 : ℝ) ^ q.primeFactors.card * (2 * (2 + ε⁻¹) * (5 * (m : ℝ)) ^ (1 / 2 + ε))
    let I := ∫ y : ℝ, ‖Complex.Gamma ((δ : ℂ) + Complex.I * y)‖ * (1 + ‖(δ : ℂ) + Complex.I * y‖)
    ‖∫ x in a..b,
          ∫ y in e..f,
            ∑' n,
              (jutilaHalaszWeight (Real.exp x) (Real.exp y) n : ℂ) * (P n * χ n * (n : ℂ) ^ (-s)) *
                (starRingEnd ℂ) (P n * ψ n * (n : ℂ) ^ (-t))‖ ≤
      ((1 / (2 * Real.pi)) * (D * B * H ^ (1 / 2 + ε) * I)) *
        ((Real.exp a) ^ δ + (Real.exp e) ^ δ) *
        (f - e) *
        (b - a) := by
  intro P D m B I
  let K := (1 / (2 * Real.pi)) * (D * B * H ^ (1 / 2 + ε) * I)
  have hK : 0 ≤ K := by
    have hH₀ : 0 ≤ H := (norm_nonneg _).trans hH
    have hI : 0 ≤ I :=
      MeasureTheory.integral_nonneg
        (fun _ ↦ mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one (norm_nonneg _)))
    exact
      mul_nonneg jutila_normalization_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (jutila_corr_mass_nonneg S c) (jutila_strip_factor_nonneg q m hε))
            (Real.rpow_nonneg hH₀ _))
          hI)
  change _ ≤ K * _ * _ * _
  rw [← abs_of_nonneg (sub_nonneg.mpr hab), ← abs_of_nonneg (sub_nonneg.mpr hef)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hx' := Set.mem_Ioc.mp ((Set.uIoc_of_le hab) ▸ hx)
  have hy' := Set.mem_Ioc.mp ((Set.uIoc_of_le hef) ▸ hy)
  refine
    (norm_jutila_halasz_gram_strip_le hq S c χ ψ s t hne hs ht hd hd₀ hstrip hε hε₁ hH
          (Real.one_le_exp_iff.mpr (ha.trans hx'.1.le))
          (Real.one_le_exp_iff.mpr (he.trans hy'.1.le))).trans
      ?_
  change K * _ ≤ K * _
  apply mul_le_mul_of_nonneg_left _ hK
  rw [add_comm ((Real.exp a) ^ δ)]
  exact
    add_le_add (Real.rpow_le_rpow_of_nonpos (Real.exp_pos e) (Real.exp_le_exp.mpr hy'.1.le) hd₀.le)
      (Real.rpow_le_rpow_of_nonpos (Real.exp_pos a) (Real.exp_le_exp.mpr hx'.1.le) hd₀.le)

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
