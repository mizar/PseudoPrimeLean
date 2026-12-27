/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fourier duality in angular frequency -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The phase exp(-i t y) in the convention with unscaled
angular frequency y. Its arguments can be interchanged in Fubini. -/
noncomputable def angularPhase (t y : ℝ) : ℂ :=
  Complex.exp (((-(t * y) : ℝ) : ℂ) * Complex.I)

/-- The Fourier integral of an integrable complex function f in
angular frequency, without a normalizing factor. The Mellin line
is parametrized by t rather than by 2πt. -/
noncomputable def angularFourier (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t : ℝ, f t * angularPhase t y

/-- Interchanging the height and frequency preserves the phase
by commutativity of real multiplication. -/
theorem angularPhase_comm (t y : ℝ) : angularPhase t y = angularPhase y t := by
  rw [angularPhase, mul_comm t y, angularPhase]

/-- In each real argument the phase has norm one, so modulation
preserves absolute integrability. -/
theorem norm_angularPhase (t y : ℝ) : ‖angularPhase t y‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

/-- Multiplying two phases adds their frequencies. This identity
will shift the transform of a modulated line integral. -/
theorem angularPhase_mul (t x y : ℝ) :
    angularPhase t x * angularPhase t y = angularPhase t (x + y) := by
  rw [angularPhase, angularPhase, angularPhase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    mul_add, neg_add]

/-- The phase varies continuously with both arguments. Compose
real multiplication with the exponential on the imaginary axis. -/
theorem continuous_angularPhase : Continuous (fun p : ℝ × ℝ => angularPhase p.1 p.2) := by
  exact
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd).neg).mul
        continuous_const)

variable {f g : ℝ → ℂ}

/-- Modulating an integrable function by the phase associated
with y preserves integrability by the norm-one identity. -/
theorem integrable_phase (hf : MeasureTheory.Integrable f) (y : ℝ) :
    MeasureTheory.Integrable (fun t => f t * angularPhase t y) := by
  have hc : Continuous (fun t => angularPhase t y) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const).neg).mul
        continuous_const)
  exact hf.mul_bdd hc.aestronglyMeasurable (.of_forall fun t => (norm_angularPhase t y).le)

/-- An integrable pair gives an absolutely integrable double
integral because the phase on the product space is bounded by one. -/
private theorem integrable_angular_pair (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) :
    MeasureTheory.Integrable (Function.uncurry (fun t y => f t * g y * angularPhase t y))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  exact
    (hf.mul_prod hg).mul_bdd continuous_angularPhase.aestronglyMeasurable
      (.of_forall fun p => (norm_angularPhase p.1 p.2).le)

/-- For fixed t the inner integral of the product with the phase
is f(t) times the angular Fourier transform of g at t. -/
private theorem angular_inner (f g : ℝ → ℂ) (t : ℝ) :
    (∫ y : ℝ, f t * g y * angularPhase t y) = f t * angularFourier g t := by
  rw [angularFourier, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [angularPhase_comm, mul_assoc]

/-- The product of f with the angular transform of g is integrable
for any two integrable inputs. Integrate the phase over one variable. -/
theorem integrable_mul_angular (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) :
    MeasureTheory.Integrable (fun t => f t * angularFourier g t) := by
  have h := (integrable_angular_pair hf hg).integral_prod_left
  simp only [Function.uncurry_apply_pair, angular_inner] at h
  exact h

/-- Fourier duality for integrable complex functions in angular
frequency. Swap the two absolutely convergent integrals and use
the symmetry of the bilinear phase. -/
theorem integral_mul_angular (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) :
    (∫ t : ℝ, f t * angularFourier g t) = ∫ y : ℝ, g y * angularFourier f y := by
  have h := MeasureTheory.integral_integral_swap (integrable_angular_pair hf hg)
  simp only [angular_inner] at h
  refine h.trans (MeasureTheory.integral_congr_ae (.of_forall fun y => ?_))
  dsimp only
  rw [angularFourier, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [mul_comm (f t) (g y), mul_assoc]

/-- Reflection in the argument of an integrable function reflects
its transform. The equality follows by negating the integration
variable, and also holds for the total integral. -/
theorem angularFourier_neg (g : ℝ → ℂ) (t : ℝ) :
    angularFourier (fun y => g (-y)) t = angularFourier g (-t) := by
  rw [angularFourier, angularFourier, ←
    MeasureTheory.integral_neg_eq_self (fun y => g y * angularPhase y (-t)) MeasureTheory.volume]
  simp only [angularPhase, neg_mul, mul_neg, neg_neg]

/-- Modulating the input by frequency y translates the Fourier
argument by y. Combine the phases pointwise. -/
theorem angularFourier_modulate (f : ℝ → ℂ) (y x : ℝ) :
    angularFourier (fun t => f t * angularPhase t y) x = angularFourier f (y + x) := by
  simp only [angularFourier, mul_assoc, angularPhase_mul]

/-- The product with a reflected transform is integrable.
Reflect g first, preserving Lebesgue integrability. -/
theorem integrable_mul_angular_neg (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) :
    MeasureTheory.Integrable (fun t => f t * angularFourier g (-t)) := by
  simpa only [angularFourier_neg] using integrable_mul_angular hf hg.comp_neg

/-- If g is supported on the nonnegative axis and the transform
of f vanishes at nonpositive arguments, the pairing of f with
the reflected transform of g is zero. Use Fourier duality once. -/
theorem integral_mul_angular_zero (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) (hF : ∀ y ≤ 0, angularFourier f y = 0)
    (h0 : ∀ y < 0, g y = 0) : (∫ t : ℝ, f t * angularFourier g (-t)) = 0 := by
  have he := integral_mul_angular hf hg.comp_neg
  simp only [angularFourier_neg] at he
  rw [he]
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun y => ?_)
  rcases le_or_gt y 0 with hy | hy
  · exact mul_eq_zero_of_right _ (hF y hy)
  · exact mul_eq_zero_of_left (h0 _ (neg_neg_of_pos hy)) _

/-- Multiplying by a reflected transform supported in nonnegative
time preserves vanishing on nonpositive times. Apply the preceding
zero pairing after modulating the first factor. -/
theorem angularFourier_mul_zero (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g)
    (hF : ∀ y ≤ 0, angularFourier f y = 0) (h0 : ∀ y < 0, g y = 0) {y : ℝ} (hy : y ≤ 0) :
    angularFourier (fun t => f t * angularFourier g (-t)) y = 0 := by
  have he (x : ℝ) (hx : x ≤ 0) : angularFourier (fun t => f t * angularPhase t y) x = 0 := by
    rw [angularFourier_modulate, hF _ (add_nonpos hy hx)]
  refine Eq.trans ?_ (integral_mul_angular_zero (integrable_phase hf y) hg he h0)
  exact MeasureTheory.integral_congr_ae (.of_forall fun t => mul_right_comm _ _ _)

/-- Transforming the difference of integrable functions subtracts
their transforms. Split the modulated integral using integrability. -/
theorem angularFourier_sub (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g)
    (y : ℝ) : angularFourier (fun t => f t - g t) y = angularFourier f y - angularFourier g y := by
  simp only [angularFourier, sub_mul,
    MeasureTheory.integral_sub (integrable_phase hf y) (integrable_phase hg y)]

/-- Constant multiples commute with the angular transform by
linearity of the integral. This includes real constants cast to ℂ. -/
theorem angularFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    angularFourier (fun t => c * f t) y = c * angularFourier f y := by
  simp only [angularFourier, mul_assoc, MeasureTheory.integral_const_mul]

end PseudoPrime.Analysis
