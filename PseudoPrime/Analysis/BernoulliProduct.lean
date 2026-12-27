/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entire products of Bernoulli factors -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι : Type*}

/-- The affine complex function 1 + p(z - 1) for a real parameter p.
It encodes the two weights of a Bernoulli variable when 0 ≤ p ≤ 1. -/
noncomputable def bernoulliFactor (p : ℝ) (z : ℂ) : ℂ :=
  1 + (p : ℂ) * (z - 1)

/-- The product of the Bernoulli factors with real weights p over all
indices, evaluated at z. Summability of p gives the entire function
used for the cosine quadrature. -/
noncomputable def bernoulliProduct (p : ι → ℝ) (z : ℂ) : ℂ :=
  ∏' i, bernoulliFactor (p i) z

/-- A factor is a convex combination of 1 and z for p in [0,1].
This identity will give the norm bound on the closed unit disk. -/
theorem bernoulliFactor_eq (p : ℝ) (z : ℂ) :
    bernoulliFactor p z = ((1 - p : ℝ) : ℂ) + (p : ℂ) * z := by
  rw [bernoulliFactor, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- A factor with 0 ≤ p ≤ 1 maps the closed unit disk into itself.
Bound the two summands in the convex combination separately. -/
theorem norm_bernoulliFactor_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖bernoulliFactor p z‖ ≤ 1 := by
  rw [bernoulliFactor_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr h1), Complex.norm_of_nonneg h0]
  linarith only [mul_le_mul_of_nonneg_left hz h0]

/-- Finite products are holomorphic on every open ball. Apply the
product rule to the affine factors before passing to a limit. -/
private theorem differentiableOn_bernoulliPart (p : ι → ℝ) (s : Finset ι) (r : ℝ) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, bernoulliFactor (p i) z) (Metric.ball 0 r) := by
  rw [← Finset.prod_fn s (fun i => bernoulliFactor (p i))]
  refine DifferentiableOn.finsetProd fun i _ => ?_
  exact
    (differentiableOn_const _).add
      ((differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _)))

/-- On a ball of radius r, the deviation of a factor from one has
norm at most p(r+1) when p is nonnegative. -/
private theorem bernoulliFactor_majorant {p : ℝ} (h0 : 0 ≤ p) {r : ℝ} (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) r) : ‖(p : ℂ) * (z - 1)‖ ≤ p * (r + 1) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [norm_mul, Complex.norm_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) h0
  rw [norm_one]
  exact add_le_add_left hz.le _

/-- Nonnegative summable weights yield a locally uniform product on
each open ball by the summable majorant for the affine perturbations. -/
private theorem bernoulliProduct_uniform {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (hp : Summable p) (r : ℝ) :
    HasProdLocallyUniformlyOn (fun i => bernoulliFactor (p i)) (bernoulliProduct p)
      (Metric.ball 0 r) := by
  refine
    Summable.hasProdLocallyUniformlyOn_one_add (f := fun i z => (p i : ℂ) * (z - 1))
      Metric.isOpen_ball (hp.mul_right (r + 1))
      (.of_forall fun i => bernoulliFactor_majorant (h0 i)) (fun i => ?_)
  exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn

/-- For each complex argument, the finite products of Bernoulli
factors with nonnegative summable weights converge to the product.
Specialize local uniform convergence to a ball containing z. -/
theorem hasProd_bernoulli {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (hp : Summable p) (z : ℂ) :
    HasProd (fun i => bernoulliFactor (p i) z) (bernoulliProduct p z) := by
  refine (bernoulliProduct_uniform h0 hp (‖z‖ + 1)).hasProd ?_
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_add_one _

/-- With nonnegative summable weights the Bernoulli product is
entire. On each ball use compact convergence of holomorphic functions. -/
theorem differentiable_bernoulliProduct {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (hp : Summable p) :
    Differentiable ℂ (bernoulliProduct p) := by
  intro z
  have hd :=
    TendstoLocallyUniformlyOn.differentiableOn (bernoulliProduct_uniform h0 hp (‖z‖ + 1))
      (.of_forall fun s => differentiableOn_bernoulliPart p s _) Metric.isOpen_ball
  refine hd.differentiableAt (Metric.isOpen_ball.mem_nhds ?_)
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_add_one _

/-- For summable weights in [0,1], the entire product has norm at
most one throughout the closed unit disk. Pass the factor bounds
through finite products and then through the limit of the norms. -/
theorem norm_bernoulliProduct_le {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hp : Summable p) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖bernoulliProduct p z‖ ≤ 1 := by
  refine le_of_tendsto (Filter.Tendsto.norm (hasProd_bernoulli h0 hp z)) (.of_forall fun s => ?_)
  rw [norm_prod]
  exact
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
      (fun i _ => norm_bernoulliFactor_le (h0 i) (h1 i) hz)

end PseudoPrime.Analysis
