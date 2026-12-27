/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.MellinTent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovery from the real part of a vertical Mellin transform -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The angular transform of a real input is conjugate symmetric.
Move conjugation through the integral and negate the phase. -/
theorem angularFourier_conj (f : ℝ → ℝ) (t : ℝ) :
    angularFourier (fun y => (f y : ℂ)) (-t) =
      starRingEnd ℂ (angularFourier (fun y => (f y : ℂ)) t) := by
  rw [angularFourier, angularFourier, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, angularPhase, angularPhase, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_neg, neg_neg, Complex.ofReal_neg, neg_mul,
    neg_neg]

/-- The sum of sG(t) and its reflection on the same vertical line.
For a conjugate-symmetric spectrum G the sum is real and twice
the real part of sG(t). -/
noncomputable def linePair (b : ℝ) (G : ℝ → ℂ) (t : ℝ) : ℂ :=
  linePoint b t * G t + linePoint b (-t) * G (-t)

/-- Under conjugate symmetry of G, express the pair using only
the real part at positive or negative t. -/
theorem linePair_eq_re (b : ℝ) {G : ℝ → ℂ} (hc : ∀ t, G (-t) = starRingEnd ℂ (G t)) (t : ℝ) :
    linePair b G t = ((2 * (linePoint b t * G t).re : ℝ) : ℂ) := by
  have hs : linePoint b (-t) = starRingEnd ℂ (linePoint b t) := by
    rw [linePoint, linePoint, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]
  rw [linePair, hc, hs, ← map_mul, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Splitting the pair times a kernel gives one forward term and
two reflected terms. Write the reflected line coordinate as 2b - s
so both reflected integrals can use the support argument. -/
private theorem linePair_split (b : ℝ) (G K : ℝ → ℂ) (t : ℝ) :
    linePair b G t * K t =
      linePoint b t * K t * G t +
        (2 * (b : ℂ) * (K t * G (-t)) - linePoint b t * K t * G (-t)) := by
  rw [linePair, linePoint, linePoint, Complex.ofReal_neg]
  ring

variable {f K : ℝ → ℂ} {b : ℝ}

/-- An integrable kernel K with integrable sK can be paired with
the transform of every integrable f. Use the separate integrability
of the forward term and the two reflected terms. -/
theorem integrable_linePair_mul (hf : MeasureTheory.Integrable f) (hK : MeasureTheory.Integrable K)
    (hs : MeasureTheory.Integrable (fun t => linePoint b t * K t)) :
    MeasureTheory.Integrable (fun t => linePair b (angularFourier f) t * K t) := by
  simp only [linePair_split]
  exact
    (integrable_mul_angular hs hf).add
      (((integrable_mul_angular_neg hK hf).const_mul _).sub (integrable_mul_angular_neg hs hf))

/-- If f vanishes at negative arguments and both K and sK have
transforms zero at nonpositive arguments, precisely the forward
integral remains. Apply Fourier duality after canceling the two
reflections by disjoint supports. -/
theorem integral_linePair_mul (hf : MeasureTheory.Integrable f) (h0 : ∀ y < 0, f y = 0)
    (hK : MeasureTheory.Integrable K) (hs : MeasureTheory.Integrable (fun t => linePoint b t * K t))
    (hF : ∀ y ≤ 0, angularFourier K y = 0)
    (hS : ∀ y ≤ 0, angularFourier (fun t => linePoint b t * K t) y = 0) :
    (∫ t : ℝ, linePair b (angularFourier f) t * K t) =
      ∫ y : ℝ, f y * angularFourier (fun t => linePoint b t * K t) y := by
  have h1 := integrable_mul_angular_neg hK hf
  have h2 := integrable_mul_angular_neg hs hf
  simp only [linePair_split]
  rw [MeasureTheory.integral_add (integrable_mul_angular hs hf) ((h1.const_mul _).sub' h2),
    MeasureTheory.integral_sub (h1.const_mul _) h2, MeasureTheory.integral_const_mul,
    integral_mul_angular_zero hK hf hF h0, integral_mul_angular_zero hs hf hS h0, mul_zero,
    sub_zero, add_zero, integral_mul_angular hs hf]

/-- For an integrable input, the paired line transform times the
Mellin tent kernel is absolutely integrable for b > 0 and u ≥ 0.
The two factors required by the general theorem are explicit. -/
theorem integrable_linePair_tent (hf : MeasureTheory.Integrable f) (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u)
    (h : ℝ) :
    MeasureTheory.Integrable
      (fun t => linePair b (angularFourier f) t * mellinTentKernel b h u t) := by
  exact
    integrable_linePair_mul hf (integrable_mellinTentKernel hb hu h) (integrable_line_kernel hb h u)

/-- For f supported on the nonnegative axis, the paired frequency
integral equals its weighted integral against a difference of tents
in time. Both reflected contributions vanish, including at zero. -/
theorem integral_linePair_tent (hf : MeasureTheory.Integrable f) (h0 : ∀ y < 0, f y = 0)
    (hb : 0 < b) {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    (∫ t : ℝ, linePair b (angularFourier f) t * mellinTentKernel b h u t) =
      ∫ y : ℝ, f y * ((Real.exp (b * y) * (logTent h (y - u) - logTent h y) : ℝ) : ℂ) := by
  rw [integral_linePair_mul hf h0 (integrable_mellinTentKernel hb hu h)
      (integrable_line_kernel hb h u) (angularFourier_kernel_zero hb hh hu)
      (angularFourier_line_kernel_zero hb hh hu)]
  simp only [angularFourier_line_kernel hb]

/-- The real part of a paired transform of real data times K
is twice the product of the two real parts. This scalar expression
will be evaluated using the Poisson mass of xi. -/
theorem linePair_mul_re (g : ℝ → ℝ) (b t : ℝ) (z : ℂ) :
    (linePair b (angularFourier (fun y => (g y : ℂ))) t * z).re =
      2 * (linePoint b t * angularFourier (fun y => (g y : ℂ)) t).re * z.re := by
  rw [linePair_eq_re b (angularFourier_conj g), Complex.re_ofReal_mul]

/-- For an integrable real input, the scalar product of twice the
real part of s times its transform with the real kernel is absolutely
integrable. Take the real part of the paired complex integrand. -/
theorem integrable_real_tent {g : ℝ → ℝ} (hg : MeasureTheory.Integrable (fun y => (g y : ℂ)))
    (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) (h : ℝ) :
    MeasureTheory.Integrable
      (fun t =>
        2 * (linePoint b t * angularFourier (fun y => (g y : ℂ)) t).re *
          (mellinTentKernel b h u t).re) := by
  have hi := (integrable_linePair_tent hg hb hu h).re
  simpa only [RCLike.re_to_complex, linePair_mul_re] using hi

/-- Pairing twice the real part of s times the angular transform
of a real signal supported on the nonnegative ray with the real
kernel gives the difference of its two weighted tent averages.
Take the real part of the complex pairing after the support argument. -/
theorem integral_real_tent {g : ℝ → ℝ} (hg : MeasureTheory.Integrable (fun y => (g y : ℂ)))
    (h0 : ∀ y < 0, g y = 0) (hb : 0 < b) {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    (∫ t : ℝ,
        2 * (linePoint b t * angularFourier (fun y => (g y : ℂ)) t).re *
          (mellinTentKernel b h u t).re) =
      ∫ y : ℝ, g y * (Real.exp (b * y) * (logTent h (y - u) - logTent h y)) := by
  have he := integral_linePair_tent hg (fun y hy => by rw [h0 y hy, Complex.ofReal_zero]) hb hh hu
  have hr := integral_re (integrable_linePair_tent hg hb hu h)
  rw [he] at hr
  simpa only [RCLike.re_to_complex, linePair_mul_re, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_re] using hr

end PseudoPrime.Analysis
