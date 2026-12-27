/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonLogProduct
public import PseudoPrime.Analysis.BernoulliProduct
import PseudoPrime.AnalyticNumberTheory.RiemannXi.Conjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The horizontal xi ratio as an entire Bernoulli product -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- The normalized product of the values of xi at center 1/2 + au
and heights ±t. The real displacement a is positive in applications.
At u = exp(iθ/2) this evaluates the entire angular signal using only
xi and its norm at the reference point. -/
noncomputable def xiRatio (a t : ℝ) (u : ℂ) : ℂ :=
  riemannXi (((1 / 2 : ℝ) : ℂ) + (a : ℂ) * u + (t : ℂ) * Complex.I) *
      riemannXi (((1 / 2 : ℝ) : ℂ) + (a : ℂ) * u - (t : ℂ) * Complex.I) /
    (‖riemannXi (horizontalPoint a t)‖ ^ 2 : ℝ)

/-- The normalized product of xi values is entire in the complex
scale u. Both arguments are affine and the denominator is constant. -/
theorem differentiable_xiRatio (a t : ℝ) : Differentiable ℂ (xiRatio a t) := by
  have hc : Differentiable ℂ (fun u : ℂ => ((1 / 2 : ℝ) : ℂ) + (a : ℂ) * u) :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  exact
    ((differentiable_riemannXi.comp (hc.add (differentiable_const _))).mul
          (differentiable_riemannXi.comp (hc.sub (differentiable_const _)))).div_const
      _

/-- For a real scale, conjugation pairs the two xi values. The
normalized product is therefore a quotient of squared norms. -/
theorem xiRatio_real (a t u : ℝ) :
    xiRatio a t (u : ℂ) =
      ((‖riemannXi (horizontalPoint (a * u) t)‖ ^ 2 / ‖riemannXi (horizontalPoint a t)‖ ^ 2 : ℝ) :
        ℂ) := by
  have he :
    starRingEnd ℂ (horizontalPoint (a * u) t) =
      ((1 / 2 : ℝ) : ℂ) + (a : ℂ) * u - (t : ℂ) * Complex.I := by
    rw [horizontalPoint, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_add, Complex.ofReal_mul, mul_neg, sub_eq_add_neg]
  rw [xiRatio, ← he, riemannXi_conj, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← horizontalPoint,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]

/-- Along the real ray u > 1, the embedding tends to the punctured
complex neighborhood of one. This allows use of the identity theorem. -/
private theorem tendsto_real_ray :
    Filter.Tendsto Complex.ofReal (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
  refine
    tendsto_nhdsWithin_iff.mpr
      ⟨?_, Filter.Eventually.mono (eventually_mem_nhdsWithin) (fun u hu => ?_)⟩
  · rw [← Complex.ofReal_one]
    exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact Complex.ofReal_ne_one.mpr (ne_of_gt hu)

/-- A squared-distance quotient at positive displacement a and real
scale u is exactly the affine factor at u². Clear the positive
denominator using explicit division identities. -/
private theorem distance_factor {a : ℝ} (ha : 0 < a) (t u : ℝ) (i : ZeroCopy) :
    (((a * u) ^ 2 + (t - i.1.im) ^ 2) / (a ^ 2 + (t - i.1.im) ^ 2) : ℝ) =
      1 + poissonParam a t i * (u ^ 2 - 1) := by
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg (t - i.1.im))
  rw [div_eq_iff hd.ne', poissonParam, add_mul, mul_right_comm (_ / _), div_mul_cancel₀ _ hd.ne']
  ring

/-- For a positive real scale, exponentiating one logarithmic
increment produces the corresponding complex Bernoulli factor. -/
private theorem exp_distance_factor {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (t : ℝ) (i : ZeroCopy) :
    (Real.exp (logDistance t i (Real.log (a * u)) - logDistance t i (Real.log a)) : ℂ) =
      Analysis.bernoulliFactor (poissonParam a t i) ((u : ℂ) ^ 2) := by
  rw [Real.exp_sub, exp_logDistance (mul_pos ha hu), exp_logDistance ha, distance_factor ha,
    Analysis.bernoulliFactor, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

/-- A convergent real sum exponentiates to a convergent complex
product of the embedded exponentials. Apply continuity to the
finite sums, then use the finite exponential identity. -/
private theorem hasProd_exp_of_sum {ι : Type*} {f : ι → ℝ} {s : ℝ} (hs : HasSum f s) :
    HasProd (fun i => (Real.exp (f i) : ℂ)) (Real.exp s : ℂ) := by
  have ht := Filter.Tendsto.ofReal (Filter.Tendsto.rexp hs)
  unfold HasProd
  simpa only [Real.exp_sum, Complex.ofReal_prod] using ht

/-- At real scale u ≥ 1 under RH the normalized xi ratio equals
the product at u². Apply the convergent distance log sum followed
by uniqueness of the product limit. -/
private theorem xiRatio_real_product (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) {u : ℝ}
    (hu : 1 ≤ u) :
    xiRatio a t (u : ℂ) = Analysis.bernoulliProduct (poissonParam a t) ((u : ℂ) ^ 2) := by
  have he :=
    hasProd_exp_of_sum
      (hasSum_logDistance_sub hRH t (Real.log_le_log ha (le_mul_of_one_le_right ha.le hu)))
  rw [Real.exp_sub, exp_logXiSquare hRH (mul_pos ha (zero_lt_one.trans_le hu)),
    exp_logXiSquare hRH ha] at he
  rw [xiRatio_real]
  exact
    (he.congr_fun fun i => (exp_distance_factor ha (zero_lt_one.trans_le hu) t i).symm).unique
      (Analysis.hasProd_bernoulli (poissonParam_nonneg _ _) (hasSum_poissonParam hRH ha t).summable
        _)

/-- Under RH and at positive displacement a, the entire normalized
xi ratio at any complex scale u is the Bernoulli product evaluated
at u². Extend equality from the real ray by the identity theorem.
All zeros are counted with their analytic multiplicities. -/
theorem xiRatio_eq_product (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) (u : ℂ) :
    xiRatio a t u = Analysis.bernoulliProduct (poissonParam a t) (u ^ 2) := by
  have hd :=
    Analysis.differentiable_bernoulliProduct (poissonParam_nonneg _ _)
      (hasSum_poissonParam hRH ha t).summable
  have hf : AnalyticOnNhd ℂ (xiRatio a t) Set.univ := fun z _ =>
    (differentiable_xiRatio a t).analyticAt z
  have hg :
    AnalyticOnNhd ℂ (fun z => Analysis.bernoulliProduct (poissonParam a t) (z ^ 2)) Set.univ :=
    fun z _ => (hd.comp (differentiable_id.pow 2)).analyticAt z
  refine congrFun (hf.eq_of_frequently_eq hg (tendsto_real_ray.frequently ?_)) u
  exact
    (eventually_mem_nhdsWithin.mono
        (fun x hx => xiRatio_real_product hRH ha t (Set.mem_Ioi.mp hx).le)).frequently

/-- For positive a under RH, the xi ratio has norm at most one
for every complex scale in the closed unit disk. Use the product
representation and bound the factors by convexity. -/
theorem norm_xiRatio_le_one (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : ‖xiRatio a t u‖ ≤ 1 := by
  rw [xiRatio_eq_product hRH ha]
  refine
    Analysis.norm_bernoulliProduct_le (poissonParam_nonneg _ _) (poissonParam_le_one ha t)
      (hasSum_poissonParam hRH ha t).summable ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hu

end PseudoPrime.AnalyticNumberTheory.RiemannXi
