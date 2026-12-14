/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/
module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Meromorphic.LogDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PseudoPrime.AnalyticNumberTheory.DirichletL.RightHalfPlane
public import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorVerticalGrowth
public import PseudoPrime.AnalyticNumberTheory.DirichletL.CenteredHadamard
public import PseudoPrime.AnalyticNumberTheory.DirichletL.HadamardLimit
public import PseudoPrime.AnalyticNumberTheory.DirichletL.ShiftedPoissonEulerBounds
public import PseudoPrime.AnalyticNumberTheory.DirichletL.PrimitiveFunctionalEquation
public import PseudoPrime.AnalyticNumberTheory.DirichletL.PrimitiveZeroTransfer
public import PseudoPrime.AnalyticNumberTheory.DirichletL.ZeroCounting
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.PowerSumInterpolation

/-! # Local analytic estimates for zero counting -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/--
Inputs: a complex zero `ρ` with real part in `[1-η, 1]`, a height `t`, and a nonnegative width
`η` such that `|t - ρ.im| ≤ η`.
Claim: the distance from `ρ` to `1 + η + it` is at most `3η`.
Proof: bound the real-part difference by `2η`, the imaginary-part difference by `η`, and apply
the triangle inequality for the complex norm.
Role: places every zero in a height window inside the radius-`3η` disk used by local power sums.
-/
theorem heightWindow_dist_le {η t : ℝ} {ρ : ℂ} (hη : 0 ≤ η) (hρlower : 1 - η ≤ ρ.re)
    (hρupper : ρ.re ≤ 1) (ht : |t - ρ.im| ≤ η) :
    ‖((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I - ρ‖ ≤ 3 * η := by
  have hdecomp :
    ((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I - ρ =
      ((1 + η - ρ.re : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_add]
      ring
  have hrealLower : 0 ≤ 1 + η - ρ.re := by linarith only [hρupper, hη]
  have hrealUpper : 1 + η - ρ.re ≤ 2 * η := by linarith only [hρlower]
  calc
    ‖((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I - ρ‖ =
        ‖((1 + η - ρ.re : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I‖ :=
      congrArg norm hdecomp
    _ ≤ ‖((1 + η - ρ.re : ℝ) : ℂ)‖ + ‖((t - ρ.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |1 + η - ρ.re| + |t - ρ.im| := by
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I]
      ring
    _ ≤ 2 * η + η :=
      add_le_add
        (by
          rw [abs_of_nonneg hrealLower]; exact hrealUpper)
        ht
    _ = 3 * η := by ring

/--
Inputs: a finite weighted family of zeros, a positive width `η`, and a height `t`; every zero has
real part in `[1-η, 1]`, imaginary part within `η` of `t`, and differs from `1+η+it`.
Claim: one of the next `s.card` weighted reciprocal-distance power sums has a positive lower
bound determined by the norm of the total weight.
Proof: place all zeros in the radius-`3η` disk and apply the finite weighted reciprocal Turán
estimate.
Role: preserves zero multiplicities as weights when local height-window zeros are sent to power
sums.
-/
theorem exists_heightPowerSum (s : Finset ℂ) (a : ℂ → ℂ) (M : ℕ) (hs : 0 < s.card) {η t : ℝ}
    (hη : 0 < η) (hrealLower : ∀ ρ ∈ s, 1 - η ≤ ρ.re) (hrealUpper : ∀ ρ ∈ s, ρ.re ≤ 1)
    (himag : ∀ ρ ∈ s, |t - ρ.im| ≤ η) (hne : ∀ ρ ∈ s, ((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ ρ)
    (hmass : 0 < ‖∑ ρ ∈ s, a ρ‖) :
    ∃ l ∈ Finset.range s.card,
      0 < ‖∑ ρ ∈ s, a ρ‖ / (2 ^ (M + 2 * s.card) * (3 * η) ^ (M + 1 + l)) ∧
        ‖∑ ρ ∈ s, a ρ‖ / (2 ^ (M + 2 * s.card) * (3 * η) ^ (M + 1 + l)) ≤
          ‖∑ ρ ∈ s, a ρ * (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I - ρ)⁻¹ ^ (M + 1 + l)‖ := by
  have hzeros :
    ∀ ρ ∈ s,
      0 < ‖((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I - ρ‖ ∧
        ‖((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I - ρ‖ ≤ 3 * η := by
    intro ρ hρ
    constructor
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr (hne ρ hρ))
    · exact heightWindow_dist_le hη.le (hrealLower ρ hρ) (hrealUpper ρ hρ) (himag ρ hρ)
  have hr : 0 < 3 * η := mul_pos (by norm_num only) hη
  obtain ⟨l, hl, hpower⟩ :=
    weightedInvSum_finset s (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) a M hs (3 * η) hr hzeros
  have hden : 0 < 2 ^ (M + 2 * s.card) * (3 * η) ^ (M + 1 + l) :=
    mul_pos (pow_pos (by norm_num only) _) (pow_pos hr _)
  exact ⟨l, hl, div_pos hmass hden, hpower⟩

/--
Inputs: a globally analytic function, a nonzero value at the height-window center, and a
divisor support meeting the stated real and imaginary window.
Claim: the divisor multiplicities produce a positive weighted reciprocal power-sum lower bound.
Proof: restrict the divisor to its finite support, use nonnegative integer multiplicities to show
that their sum has norm at least one, and apply the finite height-window estimate.
Role: connects analytic zeros with multiplicity weights to the local zero-detection power sums.
-/
theorem exists_divisorWindow {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) {η t : ℝ} (hη : 0 < η)
    (hcenter : F (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hzeros :
      ∃ ρ,
        ρ ∈
            (MeromorphicOn.divisor F
                (Metric.ball (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) (3 * η))).support ∧
          1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |t - ρ.im| ≤ η)
    (M : ℕ) :
    ∃ s : Finset ℂ,
      ∃ l ∈ Finset.range s.card,
        0 <
            ‖∑ ρ ∈ s,
                  ((MeromorphicOn.divisor F
                        (Metric.ball (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) (3 * η)) ρ :
                      ℤ) :
                    ℂ)‖ /
              (2 ^ (M + 2 * s.card) * (3 * η) ^ (M + 1 + l)) ∧
          ‖∑ ρ ∈ s,
                  ((MeromorphicOn.divisor F
                        (Metric.ball (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) (3 * η)) ρ :
                      ℤ) :
                    ℂ)‖ /
              (2 ^ (M + 2 * s.card) * (3 * η) ^ (M + 1 + l)) ≤
            ‖∑ ρ ∈ s,
                ((MeromorphicOn.divisor F
                        (Metric.ball (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) (3 * η)) ρ :
                      ℤ) :
                    ℂ) *
                  (((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I - ρ)⁻¹ ^ (M + 1 + l)‖ := by
  classical
  let c : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let U : Set ℂ := Metric.ball c (3 * η)
  let d : ℂ → ℤ := MeromorphicOn.divisor F U
  have hclosed : AnalyticOnNhd ℂ F (Metric.closedBall c (3 * η)) := by
    intro z _
    exact hF z trivial
  have hfinite : d.support.Finite := by exact hclosed.meromorphicOn.divisor_ball_support_finite
  let s := hfinite.toFinset.filter fun ρ => 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |t - ρ.im| ≤ η
  have hspos : 0 < s.card := by
    apply Finset.card_pos.mpr
    rcases hzeros with ⟨ρ, hρ, hrealLower, hrealUpper, himag⟩
    refine
      ⟨ρ,
        Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset hfinite).mpr hρ, hrealLower, hrealUpper, himag⟩⟩
  have hpos (ρ : ℂ) (hρ : ρ ∈ s) : 0 < d ρ := by
    have hn := MeromorphicOn.AnalyticOnNhd.divisor_nonneg (fun z _ ↦ hF z trivial) ρ (U := U)
    exact
      lt_of_le_of_ne hn (Ne.symm ((Set.Finite.mem_toFinset hfinite).mp (Finset.mem_filter.mp hρ).1))
  have hmass : 0 < ‖∑ ρ ∈ s, (d ρ : ℂ)‖ := by
    rw [← Int.cast_sum, norm_pos_iff, Int.cast_ne_zero]
    exact (Finset.sum_pos hpos (Finset.card_pos.mp hspos)).ne'
  have hcenterNe : ∀ ρ ∈ s, c ≠ ρ := by
    intro ρ hρ heq
    subst ρ
    apply (hpos c hρ).ne'
    change MeromorphicOn.divisor F U c = 0
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ ↦ hF z trivial)
        (Metric.mem_ball_self (mul_pos (by norm_num only : (0 : ℝ) < 3) hη)),
      analyticOrderAt_eq_zero.mpr (Or.inr hcenter)]
    rfl
  exact
    ⟨s,
      exists_heightPowerSum s (fun ρ ↦ (d ρ : ℂ)) M hspos hη
        (fun _ h ↦ (Finset.mem_filter.mp h).2.1) (fun _ h ↦ (Finset.mem_filter.mp h).2.2.1)
        (fun _ h ↦ (Finset.mem_filter.mp h).2.2.2) hcenterNe hmass⟩

/--
Inputs: a Dirichlet character `χ` and any height `y`.
Claim: On the line with real part `2`, `‖L(2 + iy, χ)‖ ≥ 1/2` uniformly.
Proof: specialize the uniform lower bound to real part two.
Role: supplies a denominator independent of the center value in the local Jensen estimate.
-/
theorem LFunction_two_norm_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (2 + Complex.I * y)‖ := by
  have hr : (2 + Complex.I * y).re = 2 := by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
  have h := DirichletL.LFunction_norm_lower χ ((by norm_num only : (1 : ℝ) < 2).trans_eq hr.symm)
  rw [hr, show (2 : ℝ) - 1 = 1 by norm_num only] at h
  exact h

/--
Inputs: a meromorphic function on a circle, a real bound `M ≥ 1` for its norm there, and the
corresponding pointwise norm estimate.

Claim: the circle average of the logarithm of the norm is at most `log M`.

Proof: meromorphicity gives integrability of the logarithm of the norm. Bound the integrand on the
circle, handling zeros separately because `Real.log 0` is defined as zero in Lean.

Role: supplies the boundary maximum estimate used with Jensen's formula in local zero counts.
-/
theorem circle_logAverage_le {c : ℂ} {R M : ℝ} {f : ℂ → ℂ} (hM : 1 ≤ M)
    (hmero : MeromorphicOn f (Metric.sphere c |R|))
    (hbound : ∀ z ∈ Metric.sphere c |R|, ‖f z‖ ≤ M) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
  have hInt : CircleIntegrable (fun z => Real.log ‖f z‖) c R := hmero.circleIntegrable_log_norm
  have hpoint : ∀ z ∈ Metric.sphere c |R|, Real.log ‖f z‖ ≤ Real.log M := by
    intro z hz
    by_cases hf : f z = 0
    · rw [hf, norm_zero, Real.log_zero]
      exact Real.log_nonneg hM
    · exact Real.log_le_log (norm_pos_iff.mpr hf) (hbound z hz)
  exact Real.circleAverage_mono_on_of_le_circle hInt hpoint

/--
Inputs: a nontrivial Dirichlet character, nested disks centered at `c`, a nonzero value at the
center, and a norm bound on the larger boundary circle.

Claim: the total divisor multiplicity of the completed Dirichlet `L`-function in the smaller disk
is bounded by Jensen's logarithmic ratio.

Proof: the completed `L`-function is analytic on the larger disk; apply Mathlib's Jensen
inequality
for analytic functions.

Role: converts a future uniform boundary estimate for completed `L`-functions into the local zero
counts required by log-free density.
-/
theorem completedLocal_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {c : ℂ}
    {r R M : ℝ} (hr : 0 < |r|) (hrR : |r| < |R|) (hM : 1 ≤ M)
    (hc : DirichletCharacter.completedLFunction χ c ≠ 0)
    (hbound : ∀ z ∈ Metric.sphere c |R|, ‖DirichletCharacter.completedLFunction χ z‖ ≤ M) :
    (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
              (Metric.closedBall c |r|) u) :
        ℝ) ≤
      Real.log (M / ‖DirichletCharacter.completedLFunction χ c‖) / Real.log (R / r) := by
  have hanalytic :
    AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) (Metric.closedBall c |R|) :=
    fun z _ => (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  exact hanalytic.sum_divisor_le hr hrR hM hc hbound

/--
Inputs: a primitive nontrivial character whose inverse is also nontrivial, a nonzero center
value, and inner and outer radii.
Claim: Bound the number of zeros, counted with analytic multiplicity, of the completed `L`
function in a small disk around `c` by an explicit growth envelope centered at the origin.
Proof: Enclose the outer circle in the closed disk centered at the origin with radius `|c|+|R|`,
then apply the uniform completed-function bound in Jensen's estimate.
Role: makes the abstract local zero-count bound explicit in terms of the conductor and disk
location and size.
-/
theorem completedBall_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q)
    (hprimitive : χ.IsPrimitive) (hχ : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {c : ℂ} {r R : ℝ} (hr : 0 < |r|)
    (hrR : |r| < |R|) (hc : DirichletCharacter.completedLFunction χ c ≠ 0) :
    (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
              (Metric.closedBall c |r|) u) :
        ℝ) ≤
      Real.log
          (max (1 : ℝ) (DirichletL.completedLFunctionBallBound q (‖c‖ + |R|)) /
            ‖DirichletCharacter.completedLFunction χ c‖) /
        Real.log (R / r) := by
  let F : ℂ → ℂ := DirichletCharacter.completedLFunction χ
  let B : ℝ := DirichletL.completedLFunctionBallBound q (‖c‖ + |R|)
  have hboundary : ∀ z ∈ Metric.sphere c |R|, ‖F z‖ ≤ max (1 : ℝ) B := by
    intro z hz
    have hzdist : dist z c = |R| := Metric.mem_sphere.mp hz
    have hznorm : ‖z‖ ≤ ‖c‖ + |R| := by
      rw [dist_eq_norm] at hzdist
      calc
        ‖z‖ = ‖(z - c) + c‖ := by
          congr 1; abel
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = ‖c‖ + |R| := by
          rw [← hzdist]; ring
    have hq1 : 1 < q := hq
    have hball :=
      DirichletL.norm_completed_le_completedBallBound hq1 hprimitive hχ hinv
        (add_nonneg (norm_nonneg c) (abs_nonneg R)) (z := z) (R := ‖c‖ + |R|) hznorm
    exact hball.trans (le_max_right (1 : ℝ) B)
  have hcount :=
    completedLocal_le χ hχ hr hrR (M := max (1 : ℝ) B) (le_max_left 1 B) hc
      (by
        intro z hz
        exact hboundary z hz)
  simpa only [F, B] using hcount

/--
Inputs: a nontrivial character, a nonzero central value of the `L` function, and real part at
least `1/2` on the outer circle.
Claim: Bound the zeros of the `L` function in the inner disk, counted with analytic
multiplicity, by polynomial growth in the conductor, center, and radius.
Proof: Evaluate the bound `|L(s,χ)| ≤ 2q|s|` from Abel summation on the outer circle and apply
Jensen's zero-count inequality.
Role: gives a logarithmic local zero-count estimate in the right half of the critical strip
without an exponential-type envelope for the completed function.
-/
theorem LFunctionLocal_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hχ : χ ≠ 1)
    {c : ℂ} {r R : ℝ} (hr : 0 < |r|) (hrR : |r| < |R|) (hc : DirichletCharacter.LFunction χ c ≠ 0)
    (hcircle : ∀ z ∈ Metric.sphere c |R|, 1 / 2 ≤ z.re) :
    (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.LFunction χ) (Metric.closedBall c |r|) u) :
        ℝ) ≤
      Real.log (max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + |R|)) / ‖DirichletCharacter.LFunction χ c‖) /
        Real.log (R / r) := by
  let F : ℂ → ℂ := DirichletCharacter.LFunction χ
  let B : ℝ := 2 * (q : ℝ) * (‖c‖ + |R|)
  have hboundary : ∀ z ∈ Metric.sphere c |R|, ‖F z‖ ≤ max (1 : ℝ) B := by
    intro z hz
    have hzdist : dist z c = |R| := Metric.mem_sphere.mp hz
    have hznorm : ‖z‖ ≤ ‖c‖ + |R| := by
      rw [dist_eq_norm] at hzdist
      calc
        ‖z‖ = ‖(z - c) + c‖ := by
          congr 1; abel
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = ‖c‖ + |R| := by
          rw [← hzdist]; ring
    have hbound := DirichletL.norm_lFunction_le_two_mul hq hχ (hcircle z hz)
    have hbound' : ‖F z‖ ≤ B := by
      change ‖DirichletCharacter.LFunction χ z‖ ≤ B
      calc
        _ ≤ 2 * (q : ℝ) * ‖z‖ := hbound
        _ ≤ B :=
          mul_le_mul_of_nonneg_left hznorm (mul_nonneg (by norm_num only) (Nat.cast_nonneg q))
    exact hbound'.trans (le_max_right (1 : ℝ) B)
  have hdiff : AnalyticOnNhd ℂ F (Metric.closedBall c |R|) := by
    intro z hz
    exact (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hcount :=
    hdiff.sum_divisor_le hr hrR (M := max (1 : ℝ) B) (le_max_left (1 : ℝ) B) hc
      (by
        intro z hz
        exact hboundary z hz)
  simpa only [F, B] using hcount

/--
Inputs: a nontrivial character, a nonzero central value of the `L` function, and real part at
least `1/2` on the outer circle.
Claim: Bound the number of zeros of the completed `L` function in the inner disk by a
logarithmic estimate based on polynomial growth of the ordinary `L` function.
Proof: Use the outer-circle real-part condition to show that the inner disk lies in the positive
half-plane, and use equality of the analytic orders of the two functions.
Role: connects a local zero-count estimate in the right half-plane to the completed-function
zero-count interface.
-/
theorem completedPoly_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hχ : χ ≠ 1)
    {c : ℂ} {r R : ℝ} (hr : 0 < |r|) (hrR : |r| < |R|) (hc : DirichletCharacter.LFunction χ c ≠ 0)
    (hcircle : ∀ z ∈ Metric.sphere c |R|, 1 / 2 ≤ z.re) :
    (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
              (Metric.closedBall c |r|) u) :
        ℝ) ≤
      Real.log (max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + |R|)) / ‖DirichletCharacter.LFunction χ c‖) /
        Real.log (R / r) := by
  let U := Metric.closedBall c |r|
  let Fc : ℂ → ℂ := DirichletCharacter.completedLFunction χ
  let Fl : ℂ → ℂ := DirichletCharacter.LFunction χ
  have hFc : AnalyticOnNhd ℂ Fc U := by
    intro z hz
    exact (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have hFl : AnalyticOnNhd ℂ Fl U := by
    intro z hz
    exact (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hinner : ∀ u ∈ U, 0 < u.re := by
    intro u hu
    have hleft : 1 / 2 + |R| ≤ c.re := by
      have hv : c - ((|R| : ℝ) : ℂ) ∈ Metric.sphere c |R| := by
        rw [Metric.mem_sphere, dist_eq_norm]
        simp only [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_abs]
      have h := hcircle (c - ((|R| : ℝ) : ℂ)) hv
      rw [Complex.sub_re, Complex.ofReal_re] at h
      linarith only [h]
    have hunorm : ‖u - c‖ ≤ |r| := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      exact hu
    have hReLower : c.re - ‖u - c‖ ≤ u.re := by
      have h := Complex.abs_re_le_norm (u - c)
      rw [Complex.sub_re, abs_le] at h
      linarith only [h.1]
    have hhalf : 1 / 2 ≤ c.re - ‖u - c‖ := by linarith only [hleft, hunorm, hrR.le]
    exact lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 1 / 2) (le_trans hhalf hReLower)
  have hdiv (u : ℂ) : MeromorphicOn.divisor Fc U u = MeromorphicOn.divisor Fl U u := by
    by_cases hu : u ∈ U
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hFc hu,
        MeromorphicOn.AnalyticOnNhd.divisor_apply hFl hu]
      exact
        congrArg (fun v : ℕ∞ => (ENat.map (Nat.cast : ℕ → ℤ) v).untop₀)
          (DirichletL.completed_order_eq_L_of_re_pos χ hχ (hinner u hu))
    · rw [(MeromorphicOn.divisor Fc U).apply_eq_zero_of_notMem hu,
        (MeromorphicOn.divisor Fl U).apply_eq_zero_of_notMem hu]
  have hsum :
    (∑ᶠ u : ℂ, MeromorphicOn.divisor Fc U u) = ∑ᶠ u : ℂ, MeromorphicOn.divisor Fl U u := by
    apply finsum_congr
    intro u
    exact hdiv u
  have hcount := LFunctionLocal_le hq hχ hr hrR hc hcircle
  change (Int.cast (∑ᶠ u : ℂ, MeromorphicOn.divisor Fc U u) : ℝ) ≤ _
  rw [hsum]
  exact hcount

/--
Inputs: a nontrivial Dirichlet character, a lower bound on its modulus, and any height `y`.
Claim: Bound the sum of zero multiplicities of the completed `L` function in the unit disk
centered at `2+iy` by logarithms of the conductor and height.
Proof: Substitute the uniform central-value lower bound and the circle real-part bound into the
local Jensen estimate.
Role: provides a local zero-count bound independent of the central value.
-/
theorem completed_twoLine_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 1 < q)
    (hχ : χ ≠ 1) (y : ℝ) :
    (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
              (Metric.closedBall (2 + Complex.I * y) 1) u) :
        ℝ) ≤
      Real.log (2 * max (1 : ℝ) (2 * (q : ℝ) * (‖(2 + Complex.I * y : ℂ)‖ + 3 / 2))) /
        Real.log (3 / 2) := by
  let c : ℂ := 2 + Complex.I * y
  have hcenter := LFunction_two_norm_ge χ y
  have hcenter' : (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ c‖ := by
    simpa only [c] using hcenter
  have hc : DirichletCharacter.LFunction χ c ≠ 0 :=
    norm_pos_iff.mp ((by norm_num only : (0 : ℝ) < 1 / 2).trans_le hcenter')
  have hcre : c.re = 2 := by
    simp only [c, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, zero_mul, mul_zero, sub_zero, add_zero]
  have hcircle : ∀ z ∈ Metric.sphere c |(3 / 2 : ℝ)|, 1 / 2 ≤ z.re := by
    intro z hz
    have hdist : dist z c = (3 / 2 : ℝ) := by
      have h := Metric.mem_sphere.mp hz
      simpa only [abs_of_pos (by norm_num only : (0 : ℝ) < (3 / 2 : ℝ))] using h
    have hnorm : ‖z - c‖ = 3 / 2 := by
      rw [← dist_eq_norm]
      exact hdist
    have hreal : |z.re - c.re| ≤ 3 / 2 := by
      rw [← Complex.sub_re]
      calc
        |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm (z - c)
        _ = 3 / 2 := hnorm
    have hlow := (abs_le.mp hreal).1
    linarith only [hlow, hcre]
  have hcount :=
    completedPoly_le hq hχ (r := 1) (R := 3 / 2) (by norm_num only) (by norm_num only) hc hcircle
  have hcount' :
    (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.closedBall c 1)
              u) :
        ℝ) ≤
      Real.log (max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + 3 / 2)) / ‖DirichletCharacter.LFunction χ c‖) /
        Real.log (3 / 2) := by
    rw [abs_of_pos (by norm_num only : (0 : ℝ) < 1)] at hcount
    simpa only [abs_of_pos (by norm_num only : (0 : ℝ) < (3 / 2 : ℝ)), div_one] using hcount
  have hMpos : 0 < max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + 3 / 2)) :=
    lt_of_lt_of_le (by norm_num only) (le_max_left _ _)
  have hLpos : 0 < ‖DirichletCharacter.LFunction χ c‖ := lt_of_lt_of_le (by norm_num only) hcenter'
  have hratio :
    max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + 3 / 2)) / ‖DirichletCharacter.LFunction χ c‖ ≤
      2 * max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + 3 / 2)) := by
    calc
      _ ≤ max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + 3 / 2)) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hMpos) (by norm_num only) hcenter'
      _ = _ := by ring
  have hlog := Real.log_le_log (div_pos hMpos hLpos) hratio
  have hlogDen : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num only)
  calc
    _ ≤ _ := hcount'
    _ ≤ _ := div_le_div_of_nonneg_right hlog hlogDen.le

/--
Inputs: a nontrivial completed Dirichlet `L`-function, a closed rectangle, and a closed disk that
contains the rectangle.
Claim: the multiplicity-weighted rectangle count is bounded by the divisor sum on the disk.
Proof: identify each analytic order with the disk divisor and enlarge the finite zero ledger to
the finite support of that divisor.
Role: connects the public rectangle counting convention to the local Jensen estimates.
-/
theorem rectMass_le_ball {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (z w c : ℂ)
    (R : ℝ) (hbox : ∀ ρ ∈ DirichletL.completedRectangleBox z w, ρ ∈ Metric.closedBall c R) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.closedBall c R)
              u) :
        ℝ) := by
  classical
  let F : ℂ → ℂ := DirichletCharacter.completedLFunction χ
  let U : Set ℂ := Metric.closedBall c R
  let D := MeromorphicOn.divisor F U
  let S := DirichletL.completedZerosInRectangle χ hχ z w
  have hf : D.support.Finite := by
    exact (MeromorphicOn.divisor F U).finiteSupport (isCompact_closedBall (x := c) (r := R))
  have ha : AnalyticOnNhd ℂ F U := fun u _ => by
    exact (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt u
  have hn (u : ℂ) : (D u : ℝ) ≥ 0 := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha u
  have hsub : Function.support (fun u : ℂ => (D u : ℝ)) ⊆ (hf.toFinset : Set ℂ) := by
    intro u hu
    change (D u : ℝ) ≠ 0 at hu
    apply hf.mem_toFinset.mpr
    intro hzero
    apply hu
    rw [hzero]
    simp only [Int.cast_zero]
  change (∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ)) ≤ (Int.castRingHom ℝ) (∑ᶠ u : ℂ, D u)
  rw [map_finsum (Int.castRingHom ℝ) hf]
  change (∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ)) ≤ ∑ᶠ u : ℂ, (D u : ℝ)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hpoint : ∀ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) ≤ (D ρ : ℝ) := by
    intro ρ hρ
    have hρbox := (DirichletL.mem_completedZerosInRectangle_iff.mp hρ).1
    have hρU : ρ ∈ U := hbox ρ hρbox
    have hdiv : D ρ = (analyticOrderNatAt F ρ : ℤ) := by
      rw [show D = MeromorphicOn.divisor F U from rfl,
        MeromorphicOn.AnalyticOnNhd.divisor_apply ha hρU]
      change
        ((analyticOrderAt F ρ).map (fun k : ℕ => (k : ℤ))).untop₀ =
          ((analyticOrderAt F ρ).toNat : ℤ)
      induction analyticOrderAt F ρ using ENat.recTopCoe
      · rfl
      · rfl
    rw [hdiv]
    exact_mod_cast le_rfl
  have hfirst : (∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ)) ≤ ∑ ρ ∈ S, (D ρ : ℝ) := by
    apply Finset.sum_le_sum
    intro ρ hρ
    exact hpoint ρ hρ
  have hle : (∑ ρ ∈ S, (D ρ : ℝ)) ≤ ∑ ρ ∈ S ∪ hf.toFinset, (D ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (by
        intro ρ hρ hρ'; exact hn ρ)
  have he : (∑ ρ ∈ S ∪ hf.toFinset, (D ρ : ℝ)) = ∑ ρ ∈ hf.toFinset, (D ρ : ℝ) := by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro ρ _ hρ
    have hzero : D ρ = 0 := by
      by_contra hne
      exact hρ (hf.mem_toFinset.mpr hne)
    rw [hzero, Int.cast_zero]
  exact hfirst.trans (hle.trans_eq he)

/--
Inputs: a nontrivial completed Dirichlet `L`-function, a closed rectangle, and coordinate bounds
placing every point of the rectangle inside a closed disk.
Claim: its multiplicity-weighted zero count is bounded by the disk divisor sum.
Proof: convert the coordinate inequality to closed-ball membership, then apply the finite-ledger
comparison theorem.
Role: gives a real-coordinate interface for covering rectangular zero regions by Jensen disks.
-/
theorem rectMass_ball_coords {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (z w c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hcoord :
      ∀ x ∈ Set.uIcc z.re w.re, ∀ y ∈ Set.uIcc z.im w.im, (x - c.re) ^ 2 + (y - c.im) ^ 2 ≤ R ^ 2) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.closedBall c R)
              u) :
        ℝ) := by
  apply rectMass_le_ball χ hχ z w c R
  intro ρ hρ
  change ρ.re ∈ Set.uIcc z.re w.re ∧ ρ.im ∈ Set.uIcc z.im w.im at hρ
  rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re,
    Complex.sub_im]
  exact Real.sqrt_le_iff.mpr ⟨hR, hcoord ρ.re hρ.1 ρ.im hρ.2⟩

/--
Inputs: a nontrivial Dirichlet character, a rectangle inside an inner disk, and a nonvanishing
center value with a half-plane bound on the outer circle.
Claim: the completed zero count in the rectangle is at most the explicit Jensen logarithmic bound.
Proof: compare the rectangle count with the inner-disk divisor sum, then apply the polynomial
growth Jensen estimate for the ordinary Dirichlet `L`-function.
Role: combines geometric coverage and local analytic growth in the interface used for height
slabs.
-/
theorem rectMass_jensen_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hχ : χ ≠ 1)
    (z w c : ℂ) {r R : ℝ} (hr : 0 < |r|) (hrR : |r| < |R|)
    (hc : DirichletCharacter.LFunction χ c ≠ 0) (hcircle : ∀ z ∈ Metric.sphere c |R|, 1 / 2 ≤ z.re)
    (hcoord :
      ∀ x ∈ Set.uIcc z.re w.re,
        ∀ y ∈ Set.uIcc z.im w.im, (x - c.re) ^ 2 + (y - c.im) ^ 2 ≤ |r| ^ 2) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      Real.log (max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + |R|)) / ‖DirichletCharacter.LFunction χ c‖) /
        Real.log (R / r) := by
  calc
    _ ≤
        (Int.cast
            (∑ᶠ u : ℂ,
              MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
                (Metric.closedBall c |r|) u) :
          ℝ) :=
      rectMass_ball_coords χ hχ z w c |r| (abs_nonneg r) hcoord
    _ ≤ _ := completedPoly_le hq hχ hr hrR hc hcircle

/--
Inputs: a nontrivial Dirichlet character, a height slab with nonnegative half-width, an inner
radius large enough to contain that slab, and the usual Jensen hypotheses at center `2 + I * y`.
Claim: the completed zero count in the slab is bounded by the polynomial-growth Jensen expression.
Proof: bound the squared coordinate distance from the center by the inner radius squared, then use
the rectangle-to-disk Jensen interface.
Role: supplies a uniform local estimate for each short height interval in a zero-density covering.
-/
theorem twoLineSlab_jensen_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (sigma y v : ℝ) (hσ : sigma ≤ 1) (hv : 0 ≤ v) {r R : ℝ} (hr : 0 < |r|)
    (hrR : |r| < |R|) (hc : DirichletCharacter.LFunction χ (⟨2, y⟩ : ℂ) ≠ 0)
    (hcircle : ∀ z ∈ Metric.sphere (⟨2, y⟩ : ℂ) |R|, 1 / 2 ≤ z.re)
    (hgeom : (2 - sigma) ^ 2 + v ^ 2 ≤ |r| ^ 2) :
    DirichletL.completedMultiplicityCount χ hχ (⟨sigma, y - v⟩ : ℂ) (⟨1, y + v⟩ : ℂ) ≤
      Real.log
          (max (1 : ℝ) (2 * (q : ℝ) * (‖(⟨2, y⟩ : ℂ)‖ + |R|)) /
            ‖DirichletCharacter.LFunction χ (⟨2, y⟩ : ℂ)‖) /
        Real.log (R / r) := by
  apply rectMass_jensen_le hq hχ _ _ (⟨2, y⟩ : ℂ) hr hrR hc hcircle
  intro x hx t ht
  have hx' : sigma ≤ x ∧ x ≤ 1 := by simpa only [Set.uIcc_of_le hσ, Set.mem_Icc] using hx
  have horder : y - v ≤ y + v := by linarith only [hv]
  have ht' : y - v ≤ t ∧ t ≤ y + v := by simpa only [Set.uIcc_of_le horder, Set.mem_Icc] using ht
  change (x - 2) ^ 2 + (t - y) ^ 2 ≤ |r| ^ 2
  nlinarith only [hσ, hv, hgeom, hx'.1, hx'.2, ht'.1, ht'.2]

/--
Inputs: a nontrivial Dirichlet character and a closed disk centered at an arbitrary complex
point.

Claim: the divisor support of its completed L-function in the open disk is finite.

Proof: the completed L-function is analytic on the corresponding closed disk; compactness of that
disk and finiteness of analytic divisors give the result.

Role: makes the zeros with their analytic multiplicities into finite data for local power-sum
arguments.
-/
theorem completedSupport_fin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (c : ℂ)
    (R : ℝ) :
    (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
        (Metric.ball c |R|)).support.Finite := by
  have hanalytic :
    AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) (Metric.closedBall c |R|) :=
    fun z _ => (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  exact hanalytic.meromorphicOn.divisor_ball_support_finite

/--
Inputs: a complex zero location `u` and a derivative order `n`.
Claim: the `n`th derivative of the reciprocal affine factor is `(-1)^n n! (z-u)^(-1-n)`.
Proof: translate the global reciprocal derivative formula on an open set to the point `u`.
Role: gives the explicit higher inverse-distance powers contributed by each local zero factor.
-/
theorem iteratedDeriv_sub_inv (u : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (z - u)⁻¹) =
      (fun z => (-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - u) ^ (-1 - n : ℤ)) := by
  rw [iteratedDeriv_comp_sub_const]
  have h := iteratedDerivWithin_one_div (𝕜 := ℂ) (s := Set.univ) n isOpen_univ
  funext z
  simpa only [Set.mem_univ, iteratedDerivWithin_univ, one_div] using h (Set.mem_univ (z - u))

/--
Inputs: complex numbers `z,u` and an iterated derivative order `n`.
Claim: The integer power in the iterated derivative of a zero factor equals the corresponding
natural power of its reciprocal.
Proof: Rewrite the exponent `-1-n` as `Int.negSucc n` and convert to a reciprocal power.
Role: matches the central logarithmic-derivative formula with Turán's weighted power sum.
-/
theorem zpow_neg_succ_inv_pow (z u : ℂ) (n : ℕ) :
    (z - u) ^ (-1 - (n : ℤ) : ℤ) = (z - u)⁻¹ ^ (n + 1) := by
  rw [show (-1 - (n : ℤ)) = Int.negSucc n by
      simp only [sub_eq_add_neg, Int.negSucc_eq, neg_add, add_comm]]
  simp only [zpow_negSucc, inv_pow]

/--
Inputs: complex numbers `z,u` and natural numbers `M,l`.
Claim: Turán's exponent `M+1+l` is the reciprocal-power exponent corresponding to derivative
order `M+l`.
Proof: Use the exponent conversion for iterated derivatives and reassociate natural-number
addition.
Role: applies Turán's finite power-sum estimate to iterated logarithmic derivatives at the center.
-/
theorem zpow_neg_add_inv_pow (z u : ℂ) (M l : ℕ) :
    (z - u) ^ (-1 - ((M + l : ℕ) : ℤ)) = (z - u)⁻¹ ^ (M + 1 + l) := by
  rw [zpow_neg_succ_inv_pow]
  congr 1
  calc
    M + l + 1 = M + (l + 1) := Nat.add_assoc M l 1
    _ = M + (1 + l) := congrArg (fun k : ℕ => M + k) (Nat.add_comm l 1)
    _ = M + 1 + l := (Nat.add_assoc M 1 l).symm

/--
Inputs: a finite set of complex points and an ambient open set.
Claim: away from a discrete subset of the open set, the variable differs from every point in the
finite set.
Proof: the exceptional set is finite and therefore locally finite in the open set.
Role: supplies regular points for differentiating finite sums of reciprocal factors.
-/
theorem eventually_forall_ne (s : Finset ℂ) (U : Set ℂ) :
    ∀ᶠ z in Filter.codiscreteWithin U, ∀ u ∈ s, z ≠ u := by
  apply codiscreteWithin_iff_locallyFiniteComplementWithin.2
  intro z hz
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  apply s.finite_toSet.subset
  intro w hw
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ] at hw
  by_contra hws
  apply hw.2.2
  intro u hu hwu
  apply hws
  exact hwu.symm ▸ hu

/--
Inputs: a finite set `s`, complex weights `m`, a set `U`, a derivative order `n`, and the
filter statement that points in `U` avoid `s` generically.
Claim: the `n`th derivative of the finite reciprocal sum is the weighted sum of inverse powers.
Proof: differentiate the finite sum at points outside `s` and use the affine reciprocal derivative
formula term by term.
Role: converts finite local zero contributions into the power sums used by Turan estimates.
-/
theorem reciprocal_sum_iter (s : Finset ℂ) (m : ℂ → ℂ) (n : ℕ) (U : Set ℂ)
    (havoid : ∀ᶠ z in Filter.codiscreteWithin U, ∀ u ∈ s, z ≠ u) :
    iteratedDeriv n (fun z : ℂ => ∑ u ∈ s, m u * (z - u)⁻¹) =ᶠ[Filter.codiscreteWithin U]
      (fun z => ∑ u ∈ s, m u * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - u) ^ (-1 - n : ℤ))) := by
  have hsum : (fun z : ℂ => ∑ u ∈ s, m u * (z - u)⁻¹) = ∑ u ∈ s, fun w : ℂ => m u * (w - u)⁻¹ := by
    funext z
    exact (Finset.sum_apply z s (fun u w => m u * (w - u)⁻¹)).symm
  filter_upwards [havoid] with z hz
  rw [hsum]
  have hcont (u : ℂ) (hu : u ∈ s) : ContDiffAt ℂ n (fun w : ℂ => m u * (w - u)⁻¹) z := by
    have hzu : z - u ≠ 0 := sub_ne_zero.mpr (hz u hu)
    have hanalytic : AnalyticAt ℂ (fun w : ℂ => (w - u)⁻¹) z :=
      (analyticAt_id.sub analyticAt_const).inv hzu
    exact (analyticAt_const.mul hanalytic).contDiffAt
  rw [iteratedDeriv_sum (fun u hu => hcont u hu)]
  apply Finset.sum_congr rfl
  intro u hu
  have hzu : z - u ≠ 0 := sub_ne_zero.mpr (hz u hu)
  have hanalytic : AnalyticAt ℂ (fun w : ℂ => (w - u)⁻¹) z :=
    (analyticAt_id.sub analyticAt_const).inv hzu
  have hcontInv : ContDiffAt ℂ n (fun w : ℂ => (w - u)⁻¹) z := hanalytic.contDiffAt
  rw [iteratedDeriv_const_mul (m u) hcontInv, iteratedDeriv_sub_inv]

/--
Inputs: a complex coefficient function with finite support, an open set `U`, and a derivative
order `n`.
Claim: the `n`th derivative of its finite reciprocal sum, written as a `finsum`, equals the
corresponding weighted inverse-power `finsum` away from a discrete subset of `U`.
Proof: reduce both `finsum`s to the finite support and apply the finite-sum derivative formula.
Role: provides the higher-order zero contribution in the local completed-L-function decomposition.
-/
theorem reciprocalFinsum_iter (m : ℂ → ℂ) (hfinite : m.support.Finite) (n : ℕ) (U : Set ℂ) :
    iteratedDeriv n (fun z : ℂ => ∑ᶠ u, m u * (z - u)⁻¹) =ᶠ[Filter.codiscreteWithin U]
      (fun z => ∑ᶠ u, m u * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - u) ^ (-1 - n : ℤ))) := by
  let s := hfinite.toFinset
  have hsum (z : ℂ) : (∑ᶠ u, m u * (z - u)⁻¹) = ∑ u ∈ s, m u * (z - u)⁻¹ := by
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    intro u hu
    simp only [Function.mem_support] at hu
    have hmu : m u ≠ 0 := by
      intro hm
      apply hu
      simp only [hm, zero_mul]
    exact (Set.Finite.mem_toFinset hfinite).mpr (by simpa only [Function.mem_support] using hmu)
  have hsumFun : (fun z : ℂ => ∑ᶠ u, m u * (z - u)⁻¹) = ∑ u ∈ s, fun w : ℂ => m u * (w - u)⁻¹ := by
    funext z
    simpa only [Finset.sum_apply] using hsum z
  have hpower (z : ℂ) :
    (∑ᶠ u, m u * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - u) ^ (-1 - n : ℤ))) =
      ∑ u ∈ s, m u * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - u) ^ (-1 - n : ℤ)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    intro u hu
    simp only [Function.mem_support] at hu
    have hmu : m u ≠ 0 := by
      intro hm
      apply hu
      simp only [hm, zero_mul]
    exact (Set.Finite.mem_toFinset hfinite).mpr (by simpa only [Function.mem_support] using hmu)
  have hlocal := reciprocal_sum_iter s m n U (eventually_forall_ne s U)
  filter_upwards [hlocal] with z hz
  calc
    iteratedDeriv n (fun w : ℂ => ∑ᶠ u, m u * (w - u)⁻¹) z =
        iteratedDeriv n (fun w : ℂ => ∑ u ∈ s, m u * (w - u)⁻¹) z :=
      by exact congrArg (fun f : ℂ → ℂ => iteratedDeriv n f z) (funext hsum)
    _ = ∑ u ∈ s, m u * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - u) ^ (-1 - n : ℤ)) := hz
    _ = ∑ᶠ u, m u * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - u) ^ (-1 - n : ℤ)) := (hpower z).symm

/--
Inputs: a function analytic on the whole complex plane and a disk center where its value is
nonzero.
Claim: Extract the divisor in the disk as a finite product and obtain a local factorization with
a zero-free analytic factor.
Proof: The nonzero value at the specified point gives finite analytic order; use connectedness
and the local factorization theorem.
Role: provides the local Turán factorization beyond the completed `L` function.
-/
theorem exists_localFactor {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) (z₀ : ℂ) (hz₀ : F z₀ ≠ 0)
    (c : ℂ) (R : ℝ) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball c |R|) ∧
        (∀ u : Metric.ball c |R|, g u ≠ 0) ∧
        F =ᶠ[Filter.codiscreteWithin (Metric.ball c |R|)]
          (∏ᶠ u, (· - u) ^ MeromorphicOn.divisor F (Metric.ball c |R|) u) • g := by
  have hz₀Order : analyticOrderAt F z₀ ≠ ⊤ := by
    rw [(hF z₀ trivial).analyticOrderAt_eq_zero.mpr hz₀]
    exact ENat.natCast_ne_top 0
  have hcOrder : analyticOrderAt F c ≠ ⊤ :=
    hF.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial hz₀Order
  have horder (z : ℂ) : analyticOrderAt F z ≠ ⊤ :=
    hF.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial hcOrder
  have hnotTop (u : Metric.ball c |R|) : meromorphicOrderAt F u ≠ ⊤ := by
    rw [(hF u.val trivial).meromorphicOrderAt_eq]
    intro hu
    exact horder u.val (ENat.map_eq_top_iff.mp hu)
  have hball : AnalyticOnNhd ℂ F (Metric.closedBall c |R|) := by
    intro z _
    exact hF z trivial
  have hopen : AnalyticOnNhd ℂ F (Metric.ball c |R|) := by
    intro z hz
    exact hball z (Metric.ball_subset_closedBall hz)
  have hfinite : (MeromorphicOn.divisor F (Metric.ball c |R|)).support.Finite :=
    hball.meromorphicOn.divisor_ball_support_finite
  exact hopen.meromorphicOn.extract_zeros_poles hnotTop hfinite

/--
Inputs: a nontrivial Dirichlet character and a disk in the complex plane.

Claim: on that disk the completed L-function factors, up to equality away from a discrete set, as
its divisor factors times an analytic function that never vanishes.

Proof: its value at one is nonzero, so connectedness makes its analytic order finite everywhere;
the local meromorphic factorization theorem then extracts the finite divisor in the disk.

Role: isolates the local zero contribution before estimating the remaining analytic logarithmic
derivative.
-/
theorem exists_completedLocal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (c : ℂ)
    (R : ℝ) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball c |R|) ∧
        (∀ u : Metric.ball c |R|, g u ≠ 0) ∧
        DirichletCharacter.completedLFunction χ =ᶠ[Filter.codiscreteWithin (Metric.ball c |R|)]
          (∏ᶠ u,
              (· - u) ^
                MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.ball c |R|)
                  u) •
            g := by
  let F := DirichletCharacter.completedLFunction χ
  have hF : AnalyticOnNhd ℂ F Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have h1nz : F 1 ≠ 0 := DirichletL.completed_one_ne_zero_of_ne_one hχ
  obtain ⟨g, hg, hgn, hfactor⟩ := exists_localFactor hF 1 h1nz c R
  refine ⟨g, hg, hgn, ?_⟩
  simpa only [F] using hfactor

/--
Inputs: a nontrivial character, a completed `L` zero, and a ball containing that zero.
Claim: the zero belongs to the support of the completed function's divisor on the ball.
Content: analyticity and finite meromorphic order identify the zero set with the divisor support.
Proof: rewrite membership through `MeromorphicNFOn.zero_set_eq_divisor_support`.
Role: supplies the local support witness required by Turán's zero-detection estimate.
-/
theorem zero_mem_localSupport {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {c : ℂ}
    {R : ℝ} {u : ℂ} (hu : u ∈ Metric.ball c |R|)
    (hzero : DirichletCharacter.completedLFunction χ u = 0) :
    u ∈
      (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
          (Metric.ball c |R|)).support := by
  let F := DirichletCharacter.completedLFunction χ
  let U := Metric.ball c |R|
  have hFanalytic : AnalyticOnNhd ℂ F U := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have hnormal : MeromorphicNFOn F U := hFanalytic.meromorphicNFOn
  have hmem : u ∈ U ∩ F ⁻¹' {0} := ⟨hu, hzero⟩
  rw [hnormal.zero_set_eq_divisor_support fun v =>
      DirichletL.meromorphicOrderAt_completed_ne_top χ hχ v] at hmem
  change u ∈ (MeromorphicOn.divisor F U).support
  exact hmem

/--
Inputs: a nontrivial character and a zero of its completed `L` function.
Claim: there is a ball of radius at most one containing the zero whose center is not a zero.
Content: finite analytic order rules out local vanishing identically; isolated zeros then provide
a nonzero center within distance one half, and a ball of twice that distance contains the zero.
Proof: apply the analytic isolated-zero theorem and the identity principle at the point two.
Role: produces the geometric local input for the completed `L` Turán derivative bound.
-/
theorem exists_nonzeroCenter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {ρ : ℂ}
    (hzero : DirichletCharacter.completedLFunction χ ρ = 0) :
    ∃ c : ℂ,
      ∃ R : ℝ,
        0 < R ∧ R ≤ 1 ∧ DirichletCharacter.completedLFunction χ c ≠ 0 ∧ ρ ∈ Metric.ball c R := by
  let F := DirichletCharacter.completedLFunction χ
  have hF : AnalyticOnNhd ℂ F Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have htwo_ne : F 2 ≠ 0 := DirichletL.completed_two_ne_zero χ hχ
  have htwo_ord : analyticOrderAt F (2 : ℂ) = 0 :=
    (hF 2 trivial).analyticOrderAt_eq_zero.mpr htwo_ne
  have htwo_notTop : analyticOrderAt F (2 : ℂ) ≠ ⊤ := by
    rw [htwo_ord]
    exact ENat.natCast_ne_top 0
  have horder : analyticOrderAt F ρ ≠ ⊤ :=
    hF.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial htwo_notTop
  have hlocal : ¬∀ᶠ z in nhds ρ, F z = 0 := by
    intro hevent
    exact horder (analyticOrderAt_eq_top.mpr hevent)
  have hanalyticAt : AnalyticAt ℂ F ρ :=
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt ρ
  have hnonzero : ∀ᶠ z in nhdsWithin ρ ({ρ}ᶜ), F z ≠ 0 :=
    hanalyticAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left hlocal
  have hradius : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num only
  have hnearBase : ∀ᶠ z in nhds ρ, z ∈ Metric.ball ρ (1 / 2 : ℝ) := Metric.ball_mem_nhds ρ hradius
  have hnearBall : ∀ᶠ z in nhdsWithin ρ ({ρ}ᶜ), z ∈ Metric.ball ρ (1 / 2 : ℝ) :=
    hnearBase.filter_mono nhdsWithin_le_nhds
  have hnear : ∀ᶠ z in nhdsWithin ρ ({ρ}ᶜ), dist z ρ < (1 / 2 : ℝ) := by
    simpa only [Metric.mem_ball] using hnearBall
  obtain ⟨c, hc⟩ := hnonzero.and hnear |>.exists
  have hne : c ≠ ρ := by
    intro heq
    apply hc.1
    rw [heq]
    exact hzero
  have hdist : 0 < dist c ρ := dist_pos.mpr hne
  let R : ℝ := 2 * dist c ρ
  have hRpos : 0 < R := mul_pos (by norm_num only) hdist
  have hRle : R ≤ 1 := by
    dsimp only [R]
    linarith only [hc.2]
  have hρ : ρ ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_comm]
    exact (lt_two_mul_self hdist)
  exact ⟨c, R, hRpos, hRle, hc.1, hρ⟩

/--
Inputs: a nontrivial character, a completed `L` zero `ρ`, and a real number `σ` with
`3/4 ≤ σ ≤ re ρ`.
Claim: the zero lies in an explicit ball of radius at most one centered at
`2 - σ + im(ρ) I`, and the completed `L` function is nonzero at that center.
Content: the center has real part `2 - σ > 1`, where completed `L` nonvanishing applies;
the zero's real part bounds its distance from the center by `2(1 - σ)`.
Proof: compute both coordinates, use the zero-free half-plane, then compare the distance with
the chosen radius.
Role: replaces an arbitrary nearby center and radius with parameters determined by the zero
region, for later uniform local zero estimates.
-/
theorem exists_explicitCenter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {σ : ℝ}
    {ρ : ℂ} (hσ : (3 / 4 : ℝ) ≤ σ) (hρ : σ ≤ ρ.re)
    (hzero : DirichletCharacter.completedLFunction χ ρ = 0) :
    ∃ c : ℂ,
      ∃ R : ℝ,
        R = 4 * (1 - σ) ∧
          0 < R ∧
          R ≤ 1 ∧
          c.re = 2 - σ ∧
          c.im = ρ.im ∧ DirichletCharacter.completedLFunction χ c ≠ 0 ∧ ρ ∈ Metric.ball c R := by
  let c : ℂ := (2 - σ : ℝ) + ρ.im * Complex.I
  let R : ℝ := 4 * (1 - σ)
  have hρlt : ρ.re < 1 := DirichletL.completedLFunction_zero_re_lt_one hχ hzero
  have hσlt : σ < 1 := lt_of_le_of_lt hρ hρlt
  have hRpos : 0 < R := by
    dsimp only [R]
    nlinarith only [hσlt]
  have hRle : R ≤ 1 := by
    dsimp only [R]
    nlinarith only [hσ]
  have hcre : c.re = 2 - σ := by
    change (((2 - σ : ℝ) : ℂ) + ρ.im * Complex.I).re = 2 - σ
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    norm_num only [mul_zero, zero_mul, one_mul, sub_self, add_zero]
  have hcim : c.im = ρ.im := by
    change (((2 - σ : ℝ) : ℂ) + ρ.im * Complex.I).im = ρ.im
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    norm_num only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
  have hc : DirichletCharacter.completedLFunction χ c ≠ 0 := by
    apply DirichletL.completed_ne_zero_of_one_le_re hχ
    rw [hcre]
    linarith only [hσlt]
  have hsubre : (c - ρ).re = 2 - σ - ρ.re := by rw [Complex.sub_re, hcre]
  have hsubim : (c - ρ).im = 0 := by
    calc
      (c - ρ).im = c.im - ρ.im := Complex.sub_im _ _
      _ = 0 := by rw [hcim, sub_self]
  have hsub : c - ρ = ((2 - σ - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hsubre
    · simpa only [Complex.ofReal_im] using hsubim
  have hreal : 0 ≤ 2 - σ - ρ.re := by linarith only [hρ, hρlt]
  have hdist : dist ρ c = 2 - σ - ρ.re := by
    rw [dist_comm, dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hreal]
  refine ⟨c, R, rfl, hRpos, hRle, hcre, hcim, hc, ?_⟩
  rw [Metric.mem_ball]
  dsimp only [R]
  nlinarith only [hdist, hρ, hσlt]

/--
Inputs: a center with `re c = 2 - σ`, a threshold `13/14 ≤ σ < 1`, and a point on the
circle of radius `8(1 - σ)` around `c`.
Claim: the point has real part at least `1/2`.
Content: the circle extends at most `8(1 - σ)` to the left of a center whose real part is
`2 - σ`; the threshold `13/14` makes this left edge at least `1/2`.
Proof: bound the real-coordinate difference by the complex distance and apply the threshold.
Role: verifies the outer-circle hypothesis needed to apply the polynomial-growth Jensen estimate
to the explicit local ball.
-/
theorem outerCircle_re_ge {σ : ℝ} {c z : ℂ} (hcre : c.re = 2 - σ) (hσ : (13 / 14 : ℝ) ≤ σ)
    (hσlt : σ < 1) (hz : z ∈ Metric.sphere c (8 * (1 - σ))) : (1 / 2 : ℝ) ≤ z.re := by
  have hR : 0 < 8 * (1 - σ) := by nlinarith only [hσlt]
  have hdist : dist z c = 8 * (1 - σ) := by simpa only [Metric.mem_sphere, abs_of_pos hR] using hz
  have hnorm : ‖z - c‖ = 8 * (1 - σ) := by rwa [← dist_eq_norm]
  have hcoord : |z.re - c.re| ≤ 8 * (1 - σ) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm (z - c)).trans_eq hnorm
  have hleft := (abs_le.mp hcoord).1
  nlinarith only [hcre, hσ, hleft]

/-- The outer-circle half-plane bound for the radius `16(1 - σ)` at `σ ≥ 29/30`. -/
theorem outerCircle16_re_ge {σ : ℝ} {c z : ℂ} (hcre : c.re = 2 - σ) (hσ : (29 / 30 : ℝ) ≤ σ)
    (hσlt : σ < 1) (hz : z ∈ Metric.sphere c (16 * (1 - σ))) : (1 / 2 : ℝ) ≤ z.re := by
  have hR : 0 < 16 * (1 - σ) := by nlinarith only [hσlt]
  have hdist : dist z c = 16 * (1 - σ) := by simpa only [Metric.mem_sphere, abs_of_pos hR] using hz
  have hnorm : ‖z - c‖ = 16 * (1 - σ) := by rwa [← dist_eq_norm]
  have hcoord : |z.re - c.re| ≤ 16 * (1 - σ) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm (z - c)).trans_eq hnorm
  have hleft := (abs_le.mp hcoord).1
  nlinarith only [hcre, hσ, hleft]

/--
Inputs: a nontrivial character of modulus greater than one, a center with `re c = 2 - σ`,
`13/14 ≤ σ < 1`, a nonzero ordinary `L`-value at the center, and a rectangle contained in
the disk of radius `4(1 - σ)`.
Claim: the completed zero count in the rectangle satisfies the explicit polynomial-growth
Jensen bound with outer radius `8(1 - σ)`.
Content: the outer circle lies in `re s ≥ 1/2`, and the ratio of outer to inner radii is two.
Proof: establish the outer-circle half-plane condition above and apply the rectangle-to-disk
Jensen estimate.
Role: supplies a Jensen bound for local zero sets around the explicit centers used near `Re s=1`.
-/
theorem rectMass_jensen4_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hq : 1 < q) {σ : ℝ} {c : ℂ} (hcre : c.re = 2 - σ) (hσ : (13 / 14 : ℝ) ≤ σ) (hσlt : σ < 1)
    (hc : DirichletCharacter.LFunction χ c ≠ 0) (z w : ℂ)
    (hcoord :
      ∀ x ∈ Set.uIcc z.re w.re,
        ∀ y ∈ Set.uIcc z.im w.im, (x - c.re) ^ 2 + (y - c.im) ^ 2 ≤ (4 * (1 - σ)) ^ 2) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      Real.log
          (max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + |8 * (1 - σ)|)) / ‖DirichletCharacter.LFunction χ c‖) /
        Real.log ((8 * (1 - σ)) / (4 * (1 - σ))) := by
  have hinner : 0 < 4 * (1 - σ) := by nlinarith only [hσlt]
  have houter : 4 * (1 - σ) < 8 * (1 - σ) := by nlinarith only [hinner]
  have houterPos : 0 < 8 * (1 - σ) := by nlinarith only [hinner]
  have hinnerAbs : 0 < |4 * (1 - σ)| := by simpa only [abs_of_pos hinner] using hinner
  have hratio : |4 * (1 - σ)| < |8 * (1 - σ)| := by
    rw [abs_of_pos hinner, abs_of_pos houterPos]
    exact houter
  have hcircle : ∀ v ∈ Metric.sphere c |8 * (1 - σ)|, 1 / 2 ≤ v.re := by
    intro v hv
    have hv' : v ∈ Metric.sphere c (8 * (1 - σ)) := by simpa only [abs_of_pos houterPos] using hv
    exact outerCircle_re_ge hcre hσ hσlt hv'
  have hcoord' :
    ∀ x ∈ Set.uIcc z.re w.re,
      ∀ y ∈ Set.uIcc z.im w.im, (x - c.re) ^ 2 + (y - c.im) ^ 2 ≤ |4 * (1 - σ)| ^ 2 := by
    simpa only [abs_of_pos hinner] using hcoord
  exact
    rectMass_jensen_le hq hχ z w c (r := 4 * (1 - σ)) (R := 8 * (1 - σ)) hinnerAbs hratio hc hcircle
      hcoord'

/-- For 13/14 ≤ σ < 1 and a nontrivial character modulo q > 1, bound the
multiplicity in a rectangle inside the Jensen disk of radius 4(1-σ) centred at c
with real part 2-σ. The reciprocal centre value costs at most (2-σ)/(1-σ)
by the uniform L-function lower bound. This removes the neighbourhood cutoff
from the near-one count. -/
theorem rectMass_near_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hq : 1 < q)
    {σ : ℝ} {c : ℂ} (hcre : c.re = 2 - σ) (hσ : (13 / 14 : ℝ) ≤ σ) (hσlt : σ < 1) (z w : ℂ)
    (hcoord :
      ∀ x ∈ Set.uIcc z.re w.re,
        ∀ y ∈ Set.uIcc z.im w.im, (x - c.re) ^ 2 + (y - c.im) ^ 2 ≤ (4 * (1 - σ)) ^ 2) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      Real.log (max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + |8 * (1 - σ)|)) * ((2 - σ) / (1 - σ))) /
        Real.log 2 := by
  have hx := sub_pos.mpr hσlt
  have hcenter := DirichletL.LFunction_norm_lower χ (s := c) (by linarith only [hcre, hσlt])
  rw [hcre, show 2 - σ - 1 = 1 - σ by ring] at hcenter
  have hpos := div_pos hx (by linarith only [hσlt] : 0 < 2 - σ)
  have hb := hpos.trans_le hcenter
  have hc := norm_pos_iff.mp hb
  have hJ := rectMass_jensen4_le χ hχ hq hcre hσ hσlt hc z w hcoord
  have hratio : 8 * (1 - σ) / (4 * (1 - σ)) = 2 := by
    rw [mul_div_mul_right _ _ hx.ne']
    norm_num only
  rw [hratio] at hJ
  refine hJ.trans (div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num only : (1 : ℝ) < 2)).le)
  have hm := zero_lt_one.trans_le (le_max_left (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + |8 * (1 - σ)|)))
  apply Real.log_le_log (div_pos hm hb)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_anti₀ hpos hcenter).trans_eq (inv_div _ _)) hm.le

/--
Inputs: a center with `re c = 2 - σ`, `29/30 ≤ σ < 1`, a nonzero center value, and a
rectangle contained in the disk of radius `8(1 - σ)`.
Claim: its completed zero count is bounded by the polynomial-growth Jensen estimate with outer
radius `16(1 - σ)`.
Content: the outer circle stays in `re s ≥ 1/2`, and the outer-to-inner radius ratio is two.
Proof: use the scale-16 circle bound and the rectangle-to-disk Jensen theorem.
Role: bounds the zero count in a square that contains the explicit local divisor ball.
-/
theorem rectMass_jensen8_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hq : 1 < q) {σ : ℝ} {c : ℂ} (hcre : c.re = 2 - σ) (hσ : (29 / 30 : ℝ) ≤ σ) (hσlt : σ < 1)
    (hc : DirichletCharacter.LFunction χ c ≠ 0) (z w : ℂ)
    (hcoord :
      ∀ x ∈ Set.uIcc z.re w.re,
        ∀ y ∈ Set.uIcc z.im w.im, (x - c.re) ^ 2 + (y - c.im) ^ 2 ≤ (8 * (1 - σ)) ^ 2) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      Real.log
          (max (1 : ℝ) (2 * (q : ℝ) * (‖c‖ + |16 * (1 - σ)|)) /
            ‖DirichletCharacter.LFunction χ c‖) /
        Real.log ((16 * (1 - σ)) / (8 * (1 - σ))) := by
  have hinner : 0 < 8 * (1 - σ) := by nlinarith only [hσlt]
  have houter : 8 * (1 - σ) < 16 * (1 - σ) := by nlinarith only [hinner]
  have houterPos : 0 < 16 * (1 - σ) := by nlinarith only [hinner]
  have hinnerAbs : 0 < |8 * (1 - σ)| := by simpa only [abs_of_pos hinner] using hinner
  have hratio : |8 * (1 - σ)| < |16 * (1 - σ)| := by
    rw [abs_of_pos hinner, abs_of_pos houterPos]
    exact houter
  have hcircle : ∀ v ∈ Metric.sphere c |16 * (1 - σ)|, 1 / 2 ≤ v.re := by
    intro v hv
    have hv' : v ∈ Metric.sphere c (16 * (1 - σ)) := by simpa only [abs_of_pos houterPos] using hv
    exact outerCircle16_re_ge hcre hσ hσlt hv'
  have hcoord' :
    ∀ x ∈ Set.uIcc z.re w.re,
      ∀ y ∈ Set.uIcc z.im w.im, (x - c.re) ^ 2 + (y - c.im) ^ 2 ≤ |8 * (1 - σ)| ^ 2 := by
    simpa only [abs_of_pos hinner] using hcoord
  exact
    rectMass_jensen_le hq hχ z w c (r := 8 * (1 - σ)) (R := 16 * (1 - σ)) hinnerAbs hratio hc
      hcircle hcoord'

/--
Inputs: a nontrivial completed Dirichlet `L`-function, a disk, and a point in the disk.
Claim: the divisor multiplicity in the disk equals the global completed-function divisor
multiplicity at that point.
Proof: apply the analytic divisor formula on the disk and on the whole plane; both values are the
same analytic order of the completed function.
Role: identifies finite local zero sums with the corresponding part of the global zero sum.
-/
theorem completedLocal_global {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (c : ℂ)
    (R : ℝ) {ρ : ℂ} (hρ : ρ ∈ Metric.ball c |R|) :
    MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.ball c |R|) ρ =
      MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) Set.univ ρ := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) Set.univ := by
    intro z hz
    exact (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have hFlocal : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) (Metric.ball c |R|) := by
    intro z hz
    exact hF z (Set.mem_univ z)
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hFlocal hρ,
    MeromorphicOn.AnalyticOnNhd.divisor_apply hF (Set.mem_univ ρ)]

/--
Inputs: a nontrivial character, a local ball, and a rectangle containing every point in the
ball's completed-function divisor support.
Claim: the number of distinct divisor-support points is at most the rectangle's
multiplicity-weighted completed zero count.
Content: every support point is a zero in the rectangle, and each analytic zero order is positive.
Proof: map the finite divisor support into the rectangle's finite zero ledger, then use
`Finset.card_nsmul_le_sum` and nonnegativity of all remaining multiplicities.
Role: converts local divisor support size, which controls the Turán derivative order, into the
standard multiplicity-weighted zero-counting interface.
-/
theorem localSupport_card_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (c : ℂ)
    (R : ℝ) (z w : ℂ)
    (hbox :
      ∀ u,
        u ∈
            (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
                (Metric.ball c |R|)).support →
          u ∈ DirichletL.completedRectangleBox z w) :
    (((completedSupport_fin χ hχ c R).toFinset.card : ℕ) : ℝ) ≤
      DirichletL.completedMultiplicityCount χ hχ z w := by
  classical
  let F : ℂ → ℂ := DirichletCharacter.completedLFunction χ
  let U := Metric.ball c |R|
  let D : ℂ → ℤ := MeromorphicOn.divisor F U
  let hfinite : D.support.Finite := completedSupport_fin χ hχ c R
  let S := hfinite.toFinset
  let Z := DirichletL.completedZerosInRectangle χ hχ z w
  have hFanalytic : AnalyticOnNhd ℂ F U := by
    intro u hu
    exact (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt u
  have hFglobal : AnalyticOnNhd ℂ F Set.univ := by
    intro u hu
    exact (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt u
  have hnormal : MeromorphicNFOn F U := hFanalytic.meromorphicNFOn
  have hs : ∀ u ∈ S, u ∈ Z := by
    intro u hu
    have huD : u ∈ D.support := (Set.Finite.mem_toFinset hfinite).mp hu
    have hzmem : u ∈ U ∩ F ⁻¹' {0} := by
      rw [hnormal.zero_set_eq_divisor_support
          (fun v => DirichletL.meromorphicOrderAt_completed_ne_top χ hχ v)]
      exact huD
    have hz : F u = 0 := hzmem.2
    exact (DirichletL.mem_completedZerosInRectangle_iff).2 ⟨hbox u huD, hz⟩
  have horderpos : ∀ u ∈ Z, 0 < analyticOrderNatAt F u := by
    intro u hu
    have hz : F u = 0 := (DirichletL.mem_completedZerosInRectangle_iff.mp hu).2
    have hA := (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt u
    have hAorder : analyticOrderAt F u ≠ 0 := hA.analyticOrderAt_ne_zero.mpr hz
    have htop : analyticOrderAt F u ≠ ⊤ := by
      intro heq
      have htop' := DirichletL.meromorphicOrderAt_completed_ne_top χ hχ u
      rw [hA.meromorphicOrderAt_eq, heq, ENat.map_top] at htop'
      exact htop' rfl
    have hnat : analyticOrderNatAt F u ≠ 0 := by
      intro hzeroNat
      have hzeroOrder : analyticOrderAt F u = 0 := by
        rw [← Nat.cast_analyticOrderNatAt htop]
        simp only [hzeroNat, Nat.cast_zero]
      exact hAorder hzeroOrder
    exact Nat.pos_of_ne_zero hnat
  have hcard : S.card ≤ ∑ u ∈ S, analyticOrderNatAt F u := by
    have hsum :=
      S.card_nsmul_le_sum (fun u => analyticOrderNatAt F u) 1
        (fun u hu => Nat.succ_le_iff.mpr (horderpos u (hs u hu)))
    simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using hsum
  have hcardReal : (S.card : ℝ) ≤ ∑ u ∈ S, (analyticOrderNatAt F u : ℝ) := by exact_mod_cast hcard
  have hsum : (∑ u ∈ S, (analyticOrderNatAt F u : ℝ)) ≤ ∑ u ∈ Z, (analyticOrderNatAt F u : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (by
        intro u hu
        exact hs u hu)
      (by
        intro u huS huZ
        exact Nat.cast_nonneg _)
  unfold DirichletL.completedMultiplicityCount
  simpa only [S, Z, D, F, U] using hcardReal.trans hsum

/--
Inputs: a nontrivial completed Dirichlet `L`-function, a local divisor ball, and a rectangle
containing its divisor support.

Claim: the total analytic multiplicity in the local divisor support is bounded by the
multiplicity-weighted zero count in the rectangle.

Proof: identify each local divisor order with the analytic zero order, then extend the finite sum
to the full rectangle zero set using nonnegativity.

Role: supplies the total-multiplicity bound needed to place local zero power sums in a fixed
multiple exponent block.
-/
theorem localSupport_mass_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (c : ℂ)
    (R : ℝ) (z w : ℂ)
    (hbox :
      ∀ u,
        u ∈
            (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
                (Metric.ball c |R|)).support →
          u ∈ DirichletL.completedRectangleBox z w) :
    (∑ u ∈ (completedSupport_fin χ hχ c R).toFinset,
        ((MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.ball c |R|)
              u).toNat :
          ℝ)) ≤
      DirichletL.completedMultiplicityCount χ hχ z w := by
  classical
  let F : ℂ → ℂ := DirichletCharacter.completedLFunction χ
  let U := Metric.ball c |R|
  let D : ℂ → ℤ := MeromorphicOn.divisor F U
  let hfinite : D.support.Finite := completedSupport_fin χ hχ c R
  let S := hfinite.toFinset
  let Z := DirichletL.completedZerosInRectangle χ hχ z w
  have hFanalytic : AnalyticOnNhd ℂ F U := by
    intro u hu
    exact (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt u
  have hFglobal : AnalyticOnNhd ℂ F Set.univ := by
    intro u hu
    exact (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt u
  have hnormal : MeromorphicNFOn F U := hFanalytic.meromorphicNFOn
  have hs : ∀ u ∈ S, u ∈ Z := by
    intro u hu
    have huD : u ∈ D.support := (Set.Finite.mem_toFinset hfinite).mp hu
    have hzmem : u ∈ U ∩ F ⁻¹' {0} := by
      rw [hnormal.zero_set_eq_divisor_support
          (fun v => DirichletL.meromorphicOrderAt_completed_ne_top χ hχ v)]
      exact huD
    exact (DirichletL.mem_completedZerosInRectangle_iff).2 ⟨hbox u huD, hzmem.2⟩
  have horder : ∀ u ∈ S, D u = (analyticOrderNatAt F u : ℤ) := by
    intro u hu
    have huD : u ∈ D.support := (Set.Finite.mem_toFinset hfinite).mp hu
    have huU : u ∈ U := by
      change u ∈ (MeromorphicOn.divisor F U).support at huD
      exact (MeromorphicOn.divisor F U).supportWithinDomain huD
    have hlocalGlobal := completedLocal_global χ hχ c R huU
    rw [show D = MeromorphicOn.divisor F U from rfl, hlocalGlobal,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hFglobal (Set.mem_univ u)]
    change
      ((analyticOrderAt F u).map (fun k : ℕ => (k : ℤ))).untop₀ = ((analyticOrderAt F u).toNat : ℤ)
    induction analyticOrderAt F u using ENat.recTopCoe
    · rfl
    · rfl
  have hsum : (∑ u ∈ S, (analyticOrderNatAt F u : ℝ)) ≤ ∑ u ∈ Z, (analyticOrderNatAt F u : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs
      (by
        intro u huS huZ
        exact Nat.cast_nonneg _)
  calc
    (∑ u ∈ (completedSupport_fin χ hχ c R).toFinset,
          ((MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.ball c |R|)
                u).toNat :
            ℝ)) =
        ∑ u ∈ S, (analyticOrderNatAt F u : ℝ) :=
      by
      apply Finset.sum_congr rfl
      intro u hu
      have huS : u ∈ S := by simpa only [S] using hu
      rw [show
          MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ) (Metric.ball c |R|) = D by
          rfl,
        horder u huS]
      have htoNat : ((analyticOrderNatAt F u : ℤ).toNat : ℤ) = (analyticOrderNatAt F u : ℤ) :=
        Int.toNat_of_nonneg (Int.natCast_nonneg _)
      exact_mod_cast htoNat
    _ ≤ DirichletL.completedMultiplicityCount χ hχ z w := by
      unfold DirichletL.completedMultiplicityCount
      simpa only [Z, F] using hsum

/--
Inputs: a completed-function divisor ball of positive radius and a point in its divisor support.
Claim: every point in the support lies in the axis-aligned square with half-width equal to the
ball radius.
Content: each coordinate difference is bounded by the complex distance, which is strictly less
than the radius inside the ball.
Proof: apply the real- and imaginary-coordinate norm inequalities and rewrite the rectangle as
the product of its two closed intervals.
Role: gives the geometric covering needed to turn a local divisor-support cardinality into a
rectangular zero count.
-/
theorem localSupport_square {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (c : ℂ) {R : ℝ}
    (hR : 0 < R) {u : ℂ}
    (hu :
      u ∈
        (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
            (Metric.ball c R)).support) :
    u ∈ DirichletL.completedRectangleBox (⟨c.re - R, c.im - R⟩ : ℂ) (⟨c.re + R, c.im + R⟩ : ℂ) := by
  have huB : u ∈ Metric.ball c R :=
    (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
          (Metric.ball c R)).supportWithinDomain
      hu
  have hdist : dist u c < R := Metric.mem_ball.mp huB
  have hnorm : ‖u - c‖ < R := by simpa only [dist_eq_norm] using hdist
  have hreNorm : |u.re - c.re| ≤ ‖u - c‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm (u - c)
  have himNorm : |u.im - c.im| ≤ ‖u - c‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm (u - c)
  have hre : c.re - R ≤ u.re ∧ u.re ≤ c.re + R := by
    have h := abs_le.mp hreNorm
    constructor <;> linarith only [h.1, h.2, hnorm]
  have him : c.im - R ≤ u.im ∧ u.im ≤ c.im + R := by
    have h := abs_le.mp himNorm
    constructor <;> linarith only [h.1, h.2, hnorm]
  change u.re ∈ Set.uIcc (c.re - R) (c.re + R) ∧ u.im ∈ Set.uIcc (c.im - R) (c.im + R)
  rw [Set.uIcc_of_le (by linarith only [hR]), Set.uIcc_of_le (by linarith only [hR])]
  exact ⟨hre, him⟩

/--
Inputs: a positive shift `η`, a real height `t`, and a zero `ρ` lying within `η / 4` of
`1 + it`, with real part below one.
Claim: the real part of the shifted reciprocal kernel at `1 + η + it` is at least `1 / (2η)`.
Content: the shifted denominator has real part at least `η` and norm at most `5η / 4`, so its
reciprocal has the stated positive lower bound.
Role: supplies the pointwise contribution of each nearby zero in the unconditional local
multiplicity estimate.
-/
theorem re_inv_near_one_ge {η : ℝ} (hη : 0 < η) {t : ℝ} {ρ : ℂ}
    (hclose : ‖ρ - ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ η / 4) (hρ : ρ.re < 1) :
    (1 / ((1 + η) + (t : ℂ) * Complex.I - ρ)).re ≥ 1 / (2 * η) := by
  let z : ℂ := (1 + η) + (t : ℂ) * Complex.I - ρ
  have hzre' : z.re = 1 + η - ρ.re := by
    simp only [z, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hzre : η ≤ z.re := by
    rw [hzre']; linarith only [hρ]
  have hηnorm : ‖(η : ℂ)‖ = η := by exact (RCLike.norm_ofReal η).trans (abs_of_pos hη)
  have hcenter : ‖(1 : ℂ) + (t : ℂ) * Complex.I - ρ‖ ≤ η / 4 := by
    rw [norm_sub_rev]
    exact hclose
  have hznorm : ‖z‖ ≤ (5 / 4 : ℝ) * η := by
    dsimp only [z]
    calc
      ‖(1 + η) + (t : ℂ) * Complex.I - ρ‖ = ‖(η : ℂ) + ((1 : ℂ) + (t : ℂ) * Complex.I - ρ)‖ := by
        congr 1
        ring
      _ ≤ ‖(η : ℂ)‖ + ‖(1 : ℂ) + (t : ℂ) * Complex.I - ρ‖ := norm_add_le _ _
      _ ≤ η + η / 4 := add_le_add (le_of_eq hηnorm) hcenter
      _ = (5 / 4 : ℝ) * η := by ring
  have hzsq : Complex.normSq z ≤ ((5 / 4 : ℝ) * η) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hznorm 2
  have hzpos : 0 < Complex.normSq z := by
    apply Complex.normSq_pos.mpr
    intro hz
    rw [hz] at hzre
    exact (not_lt_of_ge hzre) hη
  rw [one_div, Complex.inv_re]
  apply (div_le_div_iff₀ (mul_pos (by norm_num only : (0 : ℝ) < 2) hη) hzpos).2
  have hmul := mul_le_mul_of_nonneg_right hzre (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hη.le)
  rw [one_mul]
  exact
    hzsq.trans ((by nlinarith only [sq_nonneg η] : ((5 / 4 : ℝ) * η) ^ 2 ≤ η * (2 * η)).trans hmul)

/--
Inputs: a nontrivial completed Dirichlet `L`-function, a zero within `η / 4` of `1 + it`, and
a positive shift `η`.
Claim: the zero's real Poisson-kernel contribution at `1 + η + it` is at least `1 / (2η)`.
Content: unconditional nonvanishing to the right of one gives `Re ρ < 1`; apply
`re_inv_near_one_ge` to the geometric closeness hypothesis.
Role: turns a nearby completed zero into a quantitative term for the local multiplicity estimate.
-/
theorem re_inv_zero_near_ge {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℝ}
    (hη : 0 < η) {t : ℝ} {ρ : ℂ} (hclose : ‖ρ - ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ η / 4)
    (hzero : χ.completedLFunction ρ = 0) :
    (1 / ((1 + η) + (t : ℂ) * Complex.I - ρ)).re ≥ 1 / (2 * η) := by
  exact re_inv_near_one_ge hη hclose (DirichletL.completedLFunction_zero_re_lt_one hχ hzero)

/--
Inputs: a primitive nonprincipal character of modulus at least two, a positive shift `η`, and a
rectangle whose completed zeros lie within `η / 4` of `1 + it`.
Claim: the rectangle's analytic multiplicity count is at most `2η` times the real centered
logarithmic derivative at `1 + η + it`.
Content: the unconditional genus expansion has nonnegative terms; each rectangle zero contributes
at least its analytic order divided by `2η` to the shifted reciprocal kernel.
Role: converts local zero multiplicity into a lower bound for the full right-half-plane genus sum.
-/
theorem rectMass_genus_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hinv : χ⁻¹ ≠ 1) {η : ℝ} (hη : 0 < η) {t : ℝ} (z w : ℂ)
    (hbox :
      ∀ ρ ∈ DirichletL.completedRectangleBox z w, ‖ρ - ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ η / 4) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      2 * η *
        (logDeriv χ.completedLFunction ((1 + η) + (t : ℂ) * Complex.I) -
            logDeriv χ.completedLFunction 0).re := by
  let F : ℂ → ℂ := χ.completedLFunction
  let s : ℂ := (1 + η) + (t : ℂ) * Complex.I
  let D : ℂ → ℤ := MeromorphicOn.divisor F Set.univ
  let cterm : ℂ → ℂ := fun ρ => (D ρ : ℂ) * (1 / (s - ρ) + 1 / ρ)
  let rterm : ℂ → ℝ := fun ρ => (cterm ρ).re
  have hs : 1 < s.re := by
    simpa only [s, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using
      (lt_add_of_pos_right (1 : ℝ) hη)
  have hseries : Summable cterm := by
    simpa only [cterm, D, F, s] using
      (DirichletL.summable_completed_genus_terms_right hq hp hχ hinv hs)
  have hrseries : Summable rterm := by
    apply Summable.of_norm_bounded hseries.norm
    intro ρ
    exact Complex.abs_re_le_norm (cterm ρ)
  have hF : AnalyticOnNhd ℂ F Set.univ := by
    have hdiff := DirichletCharacter.differentiable_completedLFunction hχ
    intro u hu
    exact hdiff.analyticAt u
  have hDnonneg (ρ : ℂ) : 0 ≤ (D ρ : ℝ) := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF ρ
  have hcast (ρ : ℂ) : (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) := by
    push_cast
    ring
  have hterm (ρ : ℂ) : rterm ρ = (D ρ : ℝ) * ((1 / (s - ρ)).re + (1 / ρ).re) := by
    dsimp only [rterm, cterm]
    rw [hcast, Complex.re_ofReal_mul, Complex.add_re]
  have hnonneg (ρ : ℂ) : 0 ≤ rterm ρ := by
    by_cases hD : D ρ = 0
    · simp only [rterm, cterm, D, hD, Int.cast_zero, zero_mul, Complex.zero_re, le_refl]
    · have hz := DirichletL.completed_zero_of_divisor_ne_zero hχ hD
      have hrepos := DirichletL.completedLFunction_zero_re_pos hp hinv hz
      have hrelt := DirichletL.completedLFunction_zero_re_lt_one hχ hz
      rw [hterm]
      apply mul_nonneg (hDnonneg ρ)
      apply add_nonneg
      · rw [one_div, Complex.inv_re]
        apply div_nonneg
        · exact sub_nonneg.mpr (hrelt.trans hs).le
        · exact Complex.normSq_nonneg _
      · rw [one_div, Complex.inv_re]
        exact div_nonneg hrepos.le (Complex.normSq_nonneg _)
  have hglobal : (logDeriv F s - logDeriv F 0).re = ∑' ρ, rterm ρ := by
    rw [DirichletL.completedLogDeriv_genus_eq_right hq hp hχ hinv hs, Complex.re_tsum hseries]
  let S := DirichletL.completedZerosInRectangle χ hχ z w
  have hpoint (ρ : ℂ) (hρ : ρ ∈ S) : (analyticOrderNatAt F ρ : ℝ) ≤ 2 * η * rterm ρ := by
    have hmem := DirichletL.mem_completedZerosInRectangle_iff.mp hρ
    have hzero := hmem.2
    have hclose := hbox ρ hmem.1
    have hk : (1 / (s - ρ)).re ≥ 1 / (2 * η) := by
      simpa only [s] using re_inv_zero_near_ge hχ hη hclose hzero
    have hpos := DirichletL.completedLFunction_zero_re_pos hp hinv hzero
    have horder : D ρ = (analyticOrderNatAt F ρ : ℤ) := by
      rw [show D = MeromorphicOn.divisor F Set.univ from rfl,
        MeromorphicOn.AnalyticOnNhd.divisor_apply hF (Set.mem_univ ρ)]
      change
        ((analyticOrderAt F ρ).map (fun k : ℕ => (k : ℤ))).untop₀ =
          ((analyticOrderAt F ρ).toNat : ℤ)
      induction analyticOrderAt F ρ using ENat.recTopCoe
      · rfl
      · rfl
    have hm : 0 ≤ (analyticOrderNatAt F ρ : ℝ) := Nat.cast_nonneg _
    have hd : (D ρ : ℝ) = (analyticOrderNatAt F ρ : ℝ) := by
      rw [horder]
      push_cast
      rfl
    rw [hterm, hd]
    have hkernel : 0 ≤ (1 / ρ).re := by
      rw [one_div, Complex.inv_re]
      exact div_nonneg hpos.le (Complex.normSq_nonneg _)
    have hmain :
      (analyticOrderNatAt F ρ : ℝ) ≤ 2 * η * ((analyticOrderNatAt F ρ : ℝ) * (1 / (s - ρ)).re) := by
      have hden : 0 < 2 * η := mul_pos (by norm_num only : (0 : ℝ) < 2) hη
      have hmul := mul_le_mul_of_nonneg_left hk hm
      have hdiv :
        (analyticOrderNatAt F ρ : ℝ) / (2 * η) ≤
          (analyticOrderNatAt F ρ : ℝ) * (1 / (s - ρ)).re := by
        convert hmul using 1; ring
      calc
        (analyticOrderNatAt F ρ : ℝ) = ((analyticOrderNatAt F ρ : ℝ) / (2 * η)) * (2 * η) := by
          rw [div_mul_cancel₀ _ hden.ne']
        _ ≤ ((analyticOrderNatAt F ρ : ℝ) * (1 / (s - ρ)).re) * (2 * η) :=
          mul_le_mul_of_nonneg_right hdiv hden.le
        _ = _ := by ring
    calc
      (analyticOrderNatAt F ρ : ℝ) ≤ 2 * η * ((analyticOrderNatAt F ρ : ℝ) * (1 / (s - ρ)).re) :=
        hmain
      _ ≤ 2 * η * ((analyticOrderNatAt F ρ : ℝ) * ((1 / (s - ρ)).re + (1 / ρ).re)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hkernel) hm
        · exact mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hη.le
  have hcount : (∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ)) ≤ 2 * η * ∑' ρ, rterm ρ := by
    calc
      (∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ)) ≤ ∑ ρ ∈ S, 2 * η * rterm ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact hpoint ρ hρ
      _ = 2 * η * ∑ ρ ∈ S, rterm ρ := by rw [Finset.mul_sum]
      _ ≤ 2 * η * ∑' ρ, rterm ρ := by
        apply mul_le_mul_of_nonneg_left
        · exact hrseries.sum_le_tsum S (fun ρ _ => hnonneg ρ)
        · exact mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hη.le
  unfold DirichletL.completedMultiplicityCount
  simpa only [S, F, s] using hcount.trans_eq (by rw [hglobal])

/-- Bound completed zero multiplicity when the slab fits inside the inner Jensen disk
centered at `2 + I * y`. The explicit disk condition permits narrower sampling windows. -/
theorem slab_mass_le_of_jensen_disk {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) {σ y v T : ℝ} (hhi : σ ≤ 1) (hv : 0 ≤ v)
    (hg : (2 - σ) ^ 2 + v ^ 2 ≤ (29 / 20 : ℝ) ^ 2) (hy : |y| ≤ T) :
    DirichletL.completedMultiplicityCount χ hχ (⟨σ, y - v⟩ : ℂ) (⟨1, y + v⟩ : ℂ) ≤
      Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29) := by
  let c : ℂ := ⟨2, y⟩
  have hc : c = 2 + Complex.I * y := by
    apply Complex.ext <;>
      simp only [c, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, one_mul, sub_zero, add_zero, zero_add]
  have hl := LFunction_two_norm_ge χ y
  rw [← hc] at hl
  have hp : 0 < ‖DirichletCharacter.LFunction χ c‖ := lt_of_lt_of_le (by norm_num only) hl
  have hz (z : ℂ) (hz : z ∈ Metric.sphere c |(3 / 2 : ℝ)|) : 1 / 2 ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - c)
    rw [← dist_eq_norm, Metric.mem_sphere.mp hz, Complex.sub_re] at h
    change |z.re - 2| ≤ |(3 / 2 : ℝ)| at h
    norm_num only [abs_of_pos (by norm_num only : (0 : ℝ) < 3 / 2)] at h
    linarith only [(abs_le.mp h).1]
  have hg' : (2 - σ) ^ 2 + v ^ 2 ≤ |(29 / 20 : ℝ)| ^ 2 := by
    simpa only [abs_of_pos (by norm_num only : (0 : ℝ) < 29 / 20)] using hg
  have h :=
    twoLineSlab_jensen_le hq hχ σ y v hhi hv (r := 29 / 20) (R := 3 / 2)
      (by norm_num only [abs_of_pos]) (by norm_num only [abs_of_pos]) (norm_pos_iff.mp hp) hz hg'
  have hn : ‖c‖ ≤ 2 + T := by
    rw [hc]
    apply (norm_add_le _ _).trans
    simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat] using add_le_add_right hy (2 : ℝ)
  let M := max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))
  have hmax : max 1 (2 * (q : ℝ) * (‖c‖ + 3 / 2)) ≤ M :=
    max_le_max_left _
      (mul_le_mul_of_nonneg_left (add_le_add_left hn _)
        (mul_nonneg (by norm_num only) (Nat.cast_nonneg q)))
  have hratio :=
    (div_le_div_of_nonneg_left (zero_le_one.trans (le_max_left 1 _))
          (by norm_num only : (0 : ℝ) < 1 / 2) hl).trans
      (div_le_div_of_nonneg_right hmax (by norm_num only))
  norm_num only [abs_of_pos (by norm_num only : (0 : ℝ) < 3 / 2),
    show (3 / 2 : ℝ) / (29 / 20) = 30 / 29 by norm_num only] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num only))
  apply Real.log_le_log (div_pos (zero_lt_one.trans_le (le_max_left _ _)) hp)
  change _ ≤ 2 * M
  linarith only [hratio]

/-- Throughout the real-part range starting at `73/125`, a height slab of
half-width at most one quarter fits in the Jensen disk of radius `29/20`
centered at `2 + iy`. The outer radius `3/2` yields a uniform logarithmic
bound for the completed zero count with multiplicity when `|y| ≤ T`. -/
theorem quarter_slab_mass_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) {σ y v T : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hv : 0 ≤ v) (hsmall : v ≤ 1 / 4)
    (hy : |y| ≤ T) :
    DirichletL.completedMultiplicityCount χ hχ (⟨σ, y - v⟩ : ℂ) (⟨1, y + v⟩ : ℂ) ≤
      Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29) := by
  apply slab_mass_le_of_jensen_disk hq hχ hhi hv _ hy
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hv hsmall 2
  linarith only [h₁, h₂]

/-- Bound the multiplicity in a window with the same Jensen disk condition as the slab.
The height padding ensures that the center of each nonempty window has height at most `T`. -/
theorem window_order_le_of_jensen_disk {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (Z : Finset ℂ) {σ T v : ℝ} (hhi : σ ≤ 1) (hv : 0 ≤ v)
    (hg : (2 - σ) ^ 2 + v ^ 2 ≤ (29 / 20 : ℝ) ^ 2)
    (hZ :
      ∀ ρ ∈ Z, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + v ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (y : ℝ) :
    (∑ ρ ∈ Z with |ρ.im - y| ≤ v,
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) ≤
      Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29) := by
  classical
  let W := Z.filter (fun ρ ↦ |ρ.im - y| ≤ v)
  by_cases hn : W.Nonempty
  · obtain ⟨ρ, hρ⟩ := hn
    obtain ⟨hz, hy⟩ := Finset.mem_filter.mp hρ
    have ht := (hZ ρ hz).2.2.1
    have hab : |y| ≤ T := by
      have h := abs_sub_comm y ρ.im
      have htri := abs_sub_le y ρ.im 0
      simp only [sub_zero] at htri
      linarith only [htri, h, hy, ht]
    apply le_trans _ (slab_mass_le_of_jensen_disk hq hχ hhi hv hg hab)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ Nat.cast_nonneg _)
    intro z hz
    obtain ⟨hz, hy⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁, h₂, _, he⟩ := hZ z hz
    apply DirichletL.mem_completedZerosInRectangle_iff.mpr
    refine ⟨⟨Set.Icc_subset_uIcc ⟨h₁, h₂⟩, Set.Icc_subset_uIcc ⟨?_, ?_⟩⟩, he⟩
    · linarith only [(abs_le.mp hy).1]
    · linarith only [(abs_le.mp hy).2]
  · change (∑ ρ ∈ W, _) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num only))
    linarith only [le_max_left 1 (2 * (q : ℝ) * (2 + T + 3 / 2))]

/-- The Jensen slab estimate bounds the local weighted count used in sampling
for any finite subset of completed zeros in the target strip. Radius padding
makes the estimate uniform even for window centers outside the height range. -/
theorem quarter_window_order_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (Z : Finset ℂ) {σ T v : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hv : 0 ≤ v)
    (hsmall : v ≤ 1 / 4)
    (hZ :
      ∀ ρ ∈ Z, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + v ≤ T ∧ DirichletCharacter.completedLFunction χ ρ = 0)
    (y : ℝ) :
    (∑ ρ ∈ Z with |ρ.im - y| ≤ v,
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)) ≤
      Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29) := by
  apply window_order_le_of_jensen_disk hq hχ Z hhi hv _ hZ
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
  have h₂ := pow_le_pow_left₀ hv hsmall 2
  linarith only [h₁, h₂]

/-- A bound B for every quarter-radius window bounds the mass in a window
of radius m/4 by m B for every positive integer m. Split off the rightmost
half-unit interval and translate the remaining window. -/
private theorem quarter_window_cover {ι : Type*} (Z : Finset ι) (t w : ι → ℝ)
    (hw : ∀ i ∈ Z, 0 ≤ w i) {B : ℝ} (hb : ∀ y : ℝ, (∑ i ∈ Z with |t i - y| ≤ 1 / 4, w i) ≤ B)
    (n : ℕ) (y : ℝ) : (∑ i ∈ Z with |t i - y| ≤ ((n : ℝ) + 1) / 4, w i) ≤ ((n : ℝ) + 1) * B := by
  classical
    induction n generalizing y with
  | zero => simpa only [Nat.cast_zero, zero_add, one_mul] using hb y
  | succ n ih =>
    let r := ((n : ℝ) + 1) / 4
    let A := Z.filter (fun i ↦ |t i - (y - 1 / 4)| ≤ r)
    let C := Z.filter (fun i ↦ |t i - (y + r)| ≤ 1 / 4)
    have hsub : Z.filter (fun i ↦ |t i - y| ≤ ((n + 1 : ℕ) + 1 : ℝ) / 4) ⊆ A ∪ C := by
      intro i hi
      obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
      obtain ⟨hl, hu⟩ := abs_le.mp hd
      simp only [Nat.cast_add, Nat.cast_one] at hl hu
      by_cases h : t i ≤ y + r - 1 / 4
      · apply Finset.mem_union_left C
        refine Finset.mem_filter.mpr ⟨hi, abs_le.mpr ⟨?_, ?_⟩⟩
        · dsimp only [r]; linarith only [hl]
        · linarith only [h]
      · apply Finset.mem_union_right A
        refine Finset.mem_filter.mpr ⟨hi, abs_le.mpr ⟨?_, ?_⟩⟩
        · linarith only [lt_of_not_ge h]
        · dsimp only [r]; linarith only [hu]
    have hp (i) (hi : i ∈ A ∪ C) :=
      hw i
        ((Finset.mem_union.mp hi).elim (fun h ↦ (Finset.mem_filter.mp h).1)
          (fun h ↦ (Finset.mem_filter.mp h).1))
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ ↦ hp i hi)).trans
    have hinter : 0 ≤ ∑ i ∈ A ∩ C, w i :=
      Finset.sum_nonneg fun i hi ↦ hp i (Finset.mem_union_left C (Finset.mem_inter.mp hi).1)
    have hu := Finset.sum_union_inter (s₁ := A) (s₂ := C) (f := w)
    have hA : (∑ i ∈ A, w i) ≤ ((n : ℝ) + 1) * B := ih _
    have hC : (∑ i ∈ C, w i) ≤ B := hb _
    rw [Nat.cast_succ]
    linarith only [hA, hC, hinter, hu]

/-- Every window of radius R ≥ 1/4 contains completed-zero order at most
ceil(4R) times the quarter-window Jensen bound. The height hypothesis only
requires the selected zeros and their quarter-windows to lie below T. -/
theorem wide_window_order_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (Z : Finset ℂ) {σ T R : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hR : 1 / 4 ≤ R)
    (hZ : ∀ ρ ∈ Z, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 4 ≤ T ∧ χ.completedLFunction ρ = 0) (y : ℝ) :
    (∑ ρ ∈ Z with |ρ.im - y| ≤ R, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      (⌈4 * R⌉₊ : ℝ) *
        (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)) := by
  have hpos : 0 < ⌈4 * R⌉₊ := Nat.ceil_pos.mpr (by linarith only [hR])
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hceil := Nat.le_ceil (4 * R)
  rw [hn, Nat.cast_succ] at hceil ⊢
  apply
    le_trans _
      (quarter_window_cover Z Complex.im (fun ρ ↦ (analyticOrderNatAt χ.completedLFunction ρ : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _)
        (quarter_window_order_le hq hχ Z hlo hhi (by norm_num only) le_rfl hZ) n y)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  obtain ⟨hz, hd⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hz, hd.trans (by linarith only [hceil])⟩

/-- Cover an integer-height window by 5J Jensen windows of radius one fifth.
The smaller radius admits real parts down to 17/30 with the same Jensen ratio. -/
theorem fifth_window_order_le {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (Z : Finset ℂ) {σ T : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J)
    (hZ : ∀ ρ ∈ Z, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 5 ≤ T ∧ χ.completedLFunction ρ = 0) :
    (∑ ρ ∈ Z with |ρ.im| ≤ (J : ℝ), (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      5 * (J : ℝ) *
        (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)) := by
  classical
  have hg : (2 - σ) ^ 2 + (1 / 5 : ℝ) ^ 2 ≤ (29 / 20 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
    norm_num only at h ⊢
    linarith only [h]
  let w (ρ : ℂ) : ℝ := analyticOrderNatAt χ.completedLFunction ρ
  have he (x y : ℝ) : |(5 / 4 : ℝ) * x - (5 / 4 : ℝ) * y| = (5 / 4 : ℝ) * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 5 / 4)]
  have hw (y : ℝ) :
    (∑ ρ ∈ Z with |(5 / 4 : ℝ) * ρ.im - y| ≤ 1 / 4, w ρ) ≤
      Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29) := by
    have h := window_order_le_of_jensen_disk hq hχ Z hhi (by norm_num only) hg hZ (4 / 5 * y)
    have hf (ρ : ℂ) : |(5 / 4 : ℝ) * ρ.im - y| ≤ 1 / 4 ↔ |ρ.im - 4 / 5 * y| ≤ 1 / 5 := by
      have hc : (5 / 4 : ℝ) * (4 / 5 * y) = y := by ring
      have hh := he ρ.im (4 / 5 * y)
      rw [hc] at hh
      rw [hh]
      constructor <;> intro hb <;> linarith only [hb]
    simpa only [w, hf] using h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (by decide : 0 < 5) hJ).ne'
  have h :=
    quarter_window_cover Z (fun ρ ↦ (5 / 4 : ℝ) * ρ.im) w (fun _ _ ↦ Nat.cast_nonneg _) hw n 0
  have hn' : (n : ℝ) + 1 = 5 * J := by exact_mod_cast hn.symm
  rw [hn'] at h
  have hf (ρ : ℂ) : |(5 / 4 : ℝ) * ρ.im - 0| ≤ (5 * J : ℝ) / 4 ↔ |ρ.im| ≤ J := by
    rw [sub_zero, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 5 / 4)]
    constructor <;> intro hb <;> linarith only [hb]
  simpa only [w, hf] using h

/-- For real parts at least 16/25, cover an integer-height window by 2J Jensen windows
with ordinate radius one half. -/
theorem half_window_order_le {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (Z : Finset ℂ) {σ T : ℝ} (hlo : 16 / 25 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J)
    (hZ : ∀ ρ ∈ Z, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 2 ≤ T ∧ χ.completedLFunction ρ = 0) :
    (∑ ρ ∈ Z with |ρ.im| ≤ (J : ℝ), (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      2 * (J : ℝ) *
        (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)) := by
  classical
  have hg : (2 - σ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ (29 / 20 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
    norm_num only at h ⊢
    linarith only [h]
  let w (ρ : ℂ) : ℝ := analyticOrderNatAt χ.completedLFunction ρ
  have he (x y : ℝ) : |(1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y| = (1 / 2 : ℝ) * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 1 / 2)]
  have hw (y : ℝ) :
    (∑ ρ ∈ Z with |(1 / 2 : ℝ) * ρ.im - y| ≤ 1 / 4, w ρ) ≤
      Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29) := by
    have h := window_order_le_of_jensen_disk hq hχ Z hhi (by norm_num only) hg hZ (2 * y)
    have hf (ρ : ℂ) : |(1 / 2 : ℝ) * ρ.im - y| ≤ 1 / 4 ↔ |ρ.im - 2 * y| ≤ 1 / 2 := by
      have hc : (1 / 2 : ℝ) * (2 * y) = y := by ring
      have hh := he ρ.im (2 * y)
      rw [hc] at hh
      rw [hh]
      constructor <;> intro hb <;> linarith only [hb]
    simpa only [w, hf] using h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (by decide : 0 < 2) hJ).ne'
  have h :=
    quarter_window_cover Z (fun ρ ↦ (1 / 2 : ℝ) * ρ.im) w (fun _ _ ↦ Nat.cast_nonneg _) hw n 0
  have hn' : (n : ℝ) + 1 = 2 * J := by exact_mod_cast hn.symm
  rw [hn'] at h
  have hf (ρ : ℂ) : |(1 / 2 : ℝ) * ρ.im - 0| ≤ (2 * J : ℝ) / 4 ↔ |ρ.im| ≤ J := by
    rw [sub_zero, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 1 / 2)]
    constructor <;> intro hb <;> linarith only [hb]
  simpa only [w, hf] using h

/-- For real parts at least 19/20, cover the full rectangle by J unit-radius ordinate windows. -/
theorem unit_window_order_le {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (Z : Finset ℂ) {σ T : ℝ} (hlo : 19 / 20 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J)
    (hZ : ∀ ρ ∈ Z, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 ≤ T ∧ χ.completedLFunction ρ = 0) :
    (∑ ρ ∈ Z with |ρ.im| ≤ (J : ℝ), (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      (J : ℝ) * (Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)) := by
  classical
  have hg : (2 - σ) ^ 2 + (1 : ℝ) ^ 2 ≤ (29 / 20 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hhi]) (sub_le_sub_left hlo 2) 2
    norm_num only at h ⊢
    linarith only [h]
  let w (ρ : ℂ) : ℝ := analyticOrderNatAt χ.completedLFunction ρ
  have he (x y : ℝ) : |(1 / 4 : ℝ) * x - (1 / 4 : ℝ) * y| = (1 / 4 : ℝ) * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 1 / 4)]
  have hw (y : ℝ) :
    (∑ ρ ∈ Z with |(1 / 4 : ℝ) * ρ.im - y| ≤ 1 / 4, w ρ) ≤
      Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29) := by
    have h := window_order_le_of_jensen_disk hq hχ Z hhi (by norm_num only) hg hZ (4 * y)
    have hf (ρ : ℂ) : |(1 / 4 : ℝ) * ρ.im - y| ≤ 1 / 4 ↔ |ρ.im - 4 * y| ≤ 1 := by
      have hc : (1 / 4 : ℝ) * (4 * y) = y := by ring
      have hh := he ρ.im (4 * y)
      rw [hc] at hh
      rw [hh]
      constructor <;> intro hb <;> linarith only [hb]
    simpa only [w, hf] using h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hJ).ne'
  have h :=
    quarter_window_cover Z (fun ρ ↦ (1 / 4 : ℝ) * ρ.im) w (fun _ _ ↦ Nat.cast_nonneg _) hw n 0
  have hn' : (n : ℝ) + 1 = J := by exact_mod_cast hn.symm
  rw [hn'] at h
  have hf (ρ : ℂ) : |(1 / 4 : ℝ) * ρ.im - 0| ≤ (J : ℝ) / 4 ↔ |ρ.im| ≤ J := by
    rw [sub_zero, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 1 / 4)]
    constructor <;> intro hb <;> linarith only [hb]
  simpa only [w, hf] using h

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
