/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.BernoulliCosine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cosine quadrature for summable Bernoulli products -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι : Type*}

/-- A nonnegative signal at all nodes has a nonnegative quadrature
because all denominators at the midpoints are strictly positive. -/
theorem cosineRule_nonneg (n : ℕ) {f : ℝ → ℝ} (hf : ∀ θ, 0 ≤ f θ) : 0 ≤ cosineRule n f := by
  refine div_nonneg (Finset.sum_nonneg fun j hj => ?_) (Nat.cast_nonneg n)
  exact div_nonneg (hf _) (cosineMidpoint_pos (Finset.mem_range.mp hj)).le

/-- A pointwise limit of real signals commutes with the fixed rule.
Pass through the finite sum of divisions by constants. -/
theorem tendsto_cosineRule {α : Type*} {l : Filter α} {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ θ, Filter.Tendsto (fun a => f a θ) l (nhds (g θ))) (n : ℕ) :
    Filter.Tendsto (fun a => cosineRule n (f a)) l (nhds (cosineRule n g)) := by
  unfold cosineRule
  exact (tendsto_finsetSum _ fun j _ => (hf (cosineMidpoint n j)).div_const _).div_const _

/-- If all weights lie in [0,1] and are summable, the angular signal
obtained from the product is nonnegative on the whole real line. -/
theorem bernoulli_signal_nonneg {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hp : Summable p) (θ : ℝ) : 0 ≤ 1 - (bernoulliProduct p (Complex.exp (θ * Complex.I))).re := by
  exact
    sub_nonneg.mpr
      ((Complex.re_le_norm _).trans
        (norm_bernoulliProduct_le h0 h1 hp (Complex.norm_exp_ofReal_mul_I _).le))

/-- For a nonnegative summable parameter family, the quadrature of
the finite products converges to the quadrature of the entire product.
Use the pointwise product limit at each midpoint. -/
private theorem tendsto_bernoulli_rule {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (hp : Summable p) (n : ℕ) :
    Filter.Tendsto
      (fun s : Finset ι =>
        cosineRule n
          (fun θ => 1 - (∏ i ∈ s, bernoulliFactor (p i) (Complex.exp (θ * Complex.I))).re))
      Filter.atTop
      (nhds
        (cosineRule n (fun θ => 1 - (bernoulliProduct p (Complex.exp (θ * Complex.I))).re))) := by
  refine tendsto_cosineRule (fun θ => ?_) n
  exact
    tendsto_const_nhds.sub
      (Complex.continuous_re.continuousAt.tendsto.comp
        (hasProd_bernoulli h0 hp (Complex.exp (θ * Complex.I))))

/-- For parameters in [0,1] with sum M, the error of the quadrature
is nonnegative and is bounded by twice the product at any real radius
z ≥ 2 divided by z^(2n+1). Pass to the limit in both finite bounds. -/
theorem bernoulli_cosine_error {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 2 ≤ z) {p : ι → ℝ} {M : ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hp : HasSum p M) :
    let Q := cosineRule n (fun θ => 1 - (bernoulliProduct p (Complex.exp (θ * Complex.I))).re)
    0 ≤ M - Q ∧ M - Q ≤ 2 * ‖bernoulliProduct p z‖ / z ^ (2 * n + 1) := by
  have he := Filter.Tendsto.sub hp (tendsto_bernoulli_rule h0 hp.summable n)
  have hr := (Filter.Tendsto.norm (hasProd_bernoulli h0 hp.summable z)).const_mul (2 : ℝ)
  refine
    ⟨ge_of_tendsto he (.of_forall fun s => (cosineRule_finset_bound hn hz h0 h1 s).1),
      (le_div_iff₀ (pow_pos (zero_lt_two.trans_le hz) _)).mpr ?_⟩
  exact
    le_of_tendsto_of_tendsto (he.mul_const _) hr
      (.of_forall fun s => (cosineRule_finset_bound hn hz h0 h1 s).2)

/-- The quadrature error for an infinite Bernoulli product is bounded
by both the mean M and the explicit radial expression. The mean
bound follows from nonnegativity of the entire angular signal. -/
theorem bernoulli_cosine_abs_le {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 2 ≤ z) {p : ι → ℝ} {M : ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hp : HasSum p M) :
    |M - cosineRule n (fun θ => 1 - (bernoulliProduct p (Complex.exp (θ * Complex.I))).re)| ≤
      min M (2 * ‖bernoulliProduct p z‖ / z ^ (2 * n + 1)) := by
  have he := bernoulli_cosine_error hn hz h0 h1 hp
  rw [abs_of_nonneg he.1]
  exact
    le_min (sub_le_self _ (cosineRule_nonneg n (bernoulli_signal_nonneg h0 h1 hp.summable))) he.2

end PseudoPrime.Analysis
