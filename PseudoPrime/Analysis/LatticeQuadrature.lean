/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Rapid convergence of smooth lattice sums -/

namespace PseudoPrime.Analysis

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Submodule ℤ E) [DiscreteTopology L]

/-- Normalize the lattice sum by the volume scaling of its mesh t.
The shift x is measured in lattice units so differentiation gains a factor t. -/
@[expose]
public noncomputable def latticeMean (f : E → F) (t : ℝ) (x : E) : F :=
  t ^ Module.finrank ℝ E • ∑' y : L, f (t • (y.val + x))

omit [NormedSpace ℝ F] in
/-- A compactly supported function on a discrete lattice has only finitely
many contributing translates on each bounded set of shifts. This gives a
common finite sum for the mean and its derivative on a neighborhood. -/
private theorem lattice_window {f : E → F} (hf : HasCompactSupport f) (R : ℝ) :
    ∃ S : Finset L, ∀ x : E, ‖x‖ ≤ R → ∀ y : L, y ∉ S → f (y.val + x) = 0 := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (show IsCompact (tsupport f) from hf).isBounded
  have hc : IsClosed (L : Set E) := by
    rw [← Submodule.coe_toAddSubgroup]
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact AddSubgroup.isClosed_of_discreteTopology
  have hd : IsDiscrete (L : Set E) := by
    have : DiscreteTopology (L : Set E) := inferInstanceAs (DiscreteTopology L)
    exact DiscreteTopology.isDiscrete
  have hs :=
    ((isCompact_closedBall 0 (B + R)).inter_right hc).finite (hd.mono Set.inter_subset_right)
  have h := hs.preimage (Subtype.val_injective (p := fun y ↦ y ∈ L)).injOn
  refine ⟨h.toFinset, fun x hx y hy ↦ not_ne_iff.mp fun hn ↦ hy (h.mem_toFinset.mpr ?_)⟩
  refine ⟨mem_closedBall_zero_iff.mpr ?_, y.property⟩
  exact
    (norm_le_norm_add_norm_sub (y.val + x) y.val).trans
      (add_le_add (hB _ (subset_closure hn))
        (by
          rw [add_sub_cancel_left]
          exact hx))

/-- At a positive mesh the derivative in the shift is the lattice mean of
the derivative times the mesh. Local finite support permits termwise differentiation. -/
private theorem latticeMean_deriv {f : E → F} (hf : HasCompactSupport f) (hd : Differentiable ℝ f)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (latticeMean L f t) (t • latticeMean L (fderiv ℝ f) t x) x := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  obtain ⟨S, hS⟩ := lattice_window L (hf.comp_homeomorph e) (‖x‖ + 1)
  obtain ⟨T, hT⟩ := lattice_window L ((hf.fderiv ℝ).comp_homeomorph e) (‖x‖ + 1)
  classical
  have hterm (y : L) :
    HasFDerivAt (fun z ↦ f (t • (y.val + z))) (t • fderiv ℝ f (t • (y.val + x))) x := by
    have ha := ((hasFDerivAt_id (𝕜 := ℝ) x).const_add y.val).const_smul t
    convert (hd _).hasFDerivAt.comp x ha using 1
    · rfl
    · ext v
      exact (map_smul (fderiv ℝ f (t • (y.val + x))) t v).symm
  have hD :=
    (HasFDerivAt.fun_sum (u := S ∪ T) (fun y _ ↦ hterm y)).const_smul (t ^ Module.finrank ℝ E)
  unfold latticeMean
  rw [tsum_eq_sum (f := fun y : L ↦ fderiv ℝ f (t • (y.val + x))) (s := S ∪ T)
      (fun y hy ↦ hT x (lt_add_one _).le y (fun h ↦ hy (Finset.mem_union_right S h))),
    smul_comm t, Finset.smul_sum]
  refine hD.congr_of_eventuallyEq ?_
  refine
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_add_one ‖x‖))).mono fun z hz ↦
      congrArg (fun a : F ↦ t ^ Module.finrank ℝ E • a) ?_
  exact tsum_eq_sum fun y hy ↦ hS z hz.le y (fun h ↦ hy (Finset.mem_union_left T h))

variable [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  {D : Set E}

omit [DiscreteTopology L] in
/-- Integrating the normalized periodization over a fundamental domain
recovers the original integral. Unfold the translates and cancel the Haar
Jacobian of dilation. -/
private theorem integral_latticeMean [Countable L] [MeasureTheory.VAddInvariantMeasure L E μ]
    (hD : MeasureTheory.IsAddFundamentalDomain L D μ) {f : E → F} (hf : HasCompactSupport f)
    (hc : Continuous f) {t : ℝ} (ht : 0 < t) :
    (∫ x in D, latticeMean L f t x ∂μ) = ∫ x, f x ∂μ := by
  let g := fun x : E ↦ f (t • x)
  have hi : MeasureTheory.Integrable g μ :=
    (hc.comp (continuous_const_smul t)).integrable_of_hasCompactSupport
      (hf.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne'))
  have he : (∫ x in D, ∑' y : L, g (y.val + x) ∂μ) = ∫ x, g x ∂μ := by
    refine Eq.trans ?_ (hD.integral_eq_tsum'' g hi).symm
    apply MeasureTheory.integral_tsum
    · exact fun y ↦
        ((hc.comp (continuous_const_smul t)).comp
            (continuous_const.add continuous_id)).aestronglyMeasurable
    · exact ((hD.lintegral_eq_tsum'' (fun x ↦ ‖g x‖ₑ)).symm.trans_lt hi.2).ne
  unfold latticeMean
  rw [MeasureTheory.integral_smul, he]
  unfold g
  rw [μ.integral_comp_smul_of_nonneg f t (hR := ht.le), smul_inv_smul₀ (pow_ne_zero _ ht.ne')]

/-- The integral of a compactly supported smooth derivative vanishes.
Test the integral on each direction and integrate by parts against one.
This eliminates the main term at every induction step. -/
private theorem integral_derivative_zero {f : E → F} (hf : HasCompactSupport f)
    (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) f) : (∫ x, fderiv ℝ f x ∂μ) = 0 := by
  have hi :=
    ((contDiff_infty_iff_fderiv.mp hd).2.continuous).integrable_of_hasCompactSupport (μ := μ)
      (hf.fderiv ℝ)
  ext v
  rw [ContinuousLinearMap.integral_apply hi]
  have h :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ) (f := fun _ : E ↦ (1 : ℝ)) (g :=
      f) (v := v)
      (by
        simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul]
        exact MeasureTheory.integrable_zero _ _ _)
      (by simpa only [one_smul] using hi.apply_continuousLinearMap v)
      (by simpa only [one_smul] using hd.continuous.integrable_of_hasCompactSupport (μ := μ) hf)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ (contDiff_infty_iff_fderiv.mp hd).1 _)
  simpa only [one_smul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul,
    MeasureTheory.integral_zero, neg_zero] using h

omit [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous compactly supported scalar envelope dominates translates
of f at distance at most twice the radius of the chosen domain. The linear
cutoff outside the enlarged support gives a fixed integrable majorant. -/
private theorem translated_majorant {f : E → F} (hf : HasCompactSupport f) (hc : Continuous f)
    (R : ℝ) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ ∀ u v : E, ‖u - v‖ ≤ 2 * R → ‖f u‖ ≤ g v := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (show IsCompact (tsupport f) from hf).isBounded
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hf.isCompact_range hc).isBounded
  have h0 := (norm_nonneg _).trans (hC _ ⟨0, rfl⟩)
  let A := B + 2 * R + 1
  refine
    ⟨fun v ↦ C * max 0 (A - ‖v‖),
      continuous_const.mul (continuous_const.max (continuous_const.sub continuous_norm)), ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 A) ?_
    intro v hv
    refine mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ hv ?_)
    change C * max 0 (A - ‖v‖) = 0
    rw [max_eq_left (sub_nonpos.mpr h.le), mul_zero]
  · intro u v huv
    by_cases h : f u = 0
    · rw [h, norm_zero]
      exact mul_nonneg h0 (le_max_left _ _)
    have hv := (norm_le_norm_add_norm_sub u v).trans (add_le_add (hB u (subset_closure h)) huv)
    exact
      (hC _ ⟨u, rfl⟩).trans
        (le_mul_of_one_le_right h0
          (le_max_of_le_right
            (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (add_le_add_left hv 1)))))

/-- On a bounded set of shifts the lattice mean of a continuous function
is integrable since a common finite window suffices throughout that set. -/
private theorem latticeMean_integrable {f : E → F} (hf : HasCompactSupport f) (hc : Continuous f)
    {t : ℝ} (ht : 0 < t) {R : ℝ} (hR : D ⊆ Metric.closedBall 0 R) :
    MeasureTheory.IntegrableOn (latticeMean L f t) D μ := by
  obtain ⟨S, hS⟩ := lattice_window L (hf.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')) R
  let g := fun x ↦ t ^ Module.finrank ℝ E • ∑ y ∈ S, f (t • (y.val + x))
  have he : Set.EqOn (latticeMean L f t) g (Metric.closedBall 0 R) := by
    intro x hx
    exact
      congrArg (fun z : F ↦ t ^ Module.finrank ℝ E • z)
        (tsum_eq_sum (hS x (mem_closedBall_zero_iff.mp hx)))
  have hg : Continuous g :=
    continuous_const.smul
      (continuous_finsetSum S fun _ _ ↦
        hc.comp (continuous_const.smul (continuous_const.add continuous_id)))
  exact ((hg.continuousOn.congr he).integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR

omit [MeasurableSpace E] [BorelSpace E] in
/-- Compare a normalized sum with a scalar envelope at a different shift
inside the same ball. The displacement stays small for meshes at most one. -/
private theorem latticeMean_majorized {f : E → F} {g : E → ℝ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) {R : ℝ} (h : ∀ u v : E, ‖u - v‖ ≤ 2 * R → ‖f u‖ ≤ g v) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) {x z : E} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖latticeMean L f t x‖ ≤ latticeMean L g t z := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  obtain ⟨S, hS⟩ := lattice_window L (hf.comp_homeomorph e) R
  obtain ⟨T, hT⟩ := lattice_window L (hg.comp_homeomorph e) R
  classical
  unfold latticeMean
  rw [tsum_eq_sum (s := S ∪ T) (f := fun y : L ↦ f (t • (y.val + x)))
      (fun y hy ↦ hS x hx y (fun a ↦ hy (Finset.mem_union_left T a))),
    tsum_eq_sum (s := S ∪ T) (f := fun y : L ↦ g (t • (y.val + z)))
      (fun y hy ↦ hT z hz y (fun a ↦ hy (Finset.mem_union_right S a))),
    norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le _), smul_eq_mul]
  refine
    mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ h _ _ ?_))
      (pow_nonneg ht.le _)
  rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg ht.le, two_mul]
  exact
    (mul_le_of_le_one_left (norm_nonneg _) ht').trans ((norm_sub_le x z).trans (add_le_add hx hz))

variable [Countable L] [MeasureTheory.VAddInvariantMeasure L E μ] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The translated envelope has a fixed integral over a fundamental domain.
It bounds the lattice means uniformly in the mesh and the shift, giving
the initial estimate for the induction on the rate of convergence. -/
private theorem latticeMean_bounded (hD : MeasureTheory.IsAddFundamentalDomain L D μ)
    (hm : MeasurableSet D) (hp : 0 < μ.real D) (htop : μ D < ⊤) {R : ℝ}
    (hR : D ⊆ Metric.closedBall 0 R) {f : E → F} (hf : HasCompactSupport f) (hc : Continuous f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : E, ‖x‖ ≤ R → ‖latticeMean L f t x‖ ≤ C := by
  obtain ⟨g, hd, hg, h⟩ := translated_majorant hf hc R
  refine ⟨(∫ x, g x ∂μ) / μ.real D, fun t ht ht' x hx ↦ (le_div_iff₀ hp).mpr ?_⟩
  have hi := latticeMean_integrable L (μ := μ) hg hd ht hR
  have hb :=
    MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (C := ‖latticeMean L f t x‖) htop.ne) hi hm
      (fun z hz ↦ latticeMean_majorized L hf hg h ht ht' hx (mem_closedBall_zero_iff.mp (hR hz)))
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm,
    integral_latticeMean L hD hg hd ht] at hb
  exact hb

/-- A uniform derivative bound on a ball containing the fundamental domain
bounds the error from the mean by the diameter times that bound. Integrate
the mean value estimate in the second shift. -/
private theorem latticeMean_error (hD : MeasureTheory.IsAddFundamentalDomain L D μ)
    (hp : 0 < μ.real D) (htop : μ D < ⊤) {R : ℝ} (hR : D ⊆ Metric.closedBall 0 R) {f : E → F}
    (hf : HasCompactSupport f) (hd : Differentiable ℝ f) {t : ℝ} (ht : 0 < t) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ x : E, ‖x‖ ≤ R → ‖t • latticeMean L (fderiv ℝ f) t x‖ ≤ A) {x : E} (hx : ‖x‖ ≤ R) :
    ‖latticeMean L f t x - (μ.real D)⁻¹ • ∫ z, f z ∂μ‖ ≤ A * (2 * R) := by
  have hi := latticeMean_integrable L (μ := μ) hf hd.continuous ht hR
  have hb' (z : E) (hz : z ∈ D) : ‖latticeMean L f t x - latticeMean L f t z‖ ≤ A * (2 * R) := by
    have hz' := mem_closedBall_zero_iff.mp (hR hz)
    refine
      ((convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun y _ ↦ (latticeMean_deriv L hf hd ht y).hasFDerivWithinAt)
            (fun y hy ↦ hb y (mem_closedBall_zero_iff.mp hy)) (hR hz)
            (mem_closedBall_zero_iff.mpr hx)).trans
        ?_
    rw [two_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le x z).trans (add_le_add hx hz')) hA
  have h :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const (f := fun z ↦
      latticeMean L f t x - latticeMean L f t z) htop hb'
  rw [MeasureTheory.integral_sub (MeasureTheory.integrableOn_const htop.ne) hi,
    MeasureTheory.setIntegral_const, integral_latticeMean L hD hf hd.continuous ht] at h
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_of_nonneg hp.le, ← norm_smul, smul_sub, Real.norm_of_nonneg hp.le,
    smul_inv_smul₀ hp.ne', mul_comm (μ.real D)]
  exact h

/-- Each differentiation improves the mesh exponent by one. Apply induction
to the operator-valued derivative, whose integral vanishes, and use the
shift estimate on the same ball at every order. -/
private theorem latticeMean_rate (hD : MeasureTheory.IsAddFundamentalDomain L D μ)
    (hm : MeasurableSet D) (hp : 0 < μ.real D) (htop : μ D < ⊤) {R : ℝ}
    (hR : D ⊆ Metric.closedBall 0 R) (hR0 : 0 ≤ R) (n : ℕ) {f : E → F} (hf : HasCompactSupport f)
    (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ t : ℝ,
          0 < t →
            t ≤ 1 →
            ∀ x : E, ‖x‖ ≤ R → ‖latticeMean L f t x - (μ.real D)⁻¹ • ∫ z, f z ∂μ‖ ≤ C * t ^ n := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C, hC⟩ := latticeMean_bounded L hD hm hp htop hR hf hd.continuous
    refine
      ⟨|C| + ‖(μ.real D)⁻¹ • ∫ z, f z ∂μ‖, add_nonneg (abs_nonneg _) (norm_nonneg _),
        fun t ht ht' x hx ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact (norm_sub_le _ _).trans (add_le_add_left ((hC t ht ht' x hx).trans (le_abs_self C)) _)
  | succ n ih =>
    obtain ⟨hd', hd''⟩ := contDiff_infty_iff_fderiv.mp hd
    obtain ⟨C, hC, hb⟩ := ih (hf.fderiv ℝ) hd''
    refine ⟨C * (2 * R), mul_nonneg hC (mul_nonneg zero_le_two hR0), fun t ht ht' x hx ↦ ?_⟩
    rw [pow_succ, mul_right_comm C, ← mul_assoc C (t ^ n)]
    refine
      latticeMean_error L hD hp htop hR hf hd' ht
        (mul_nonneg (mul_nonneg hC (pow_nonneg ht.le n)) ht.le) (fun z hz ↦ ?_) hx
    have hz' := hb t ht ht' z hz
    rw [integral_derivative_zero hf hd, smul_zero, sub_zero] at hz'
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm t]
    exact mul_le_mul_of_nonneg_right hz' ht.le

include μ in
/-- For a discrete full lattice, every compactly supported smooth function
admits a mesh-independent main term with error at most a constant times
any prescribed natural power of the mesh. The fundamental domain average
normalizes the integral by the covolume. -/
public theorem latticeMean_all_orders [IsZLattice ℝ L] {f : E → F} (hf : HasCompactSupport f)
    (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ∃ c : F,
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ‖latticeMean L f t 0 - c‖ ≤ C * t ^ n := by
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  let U := ZSpan.fundamentalDomain b
  have hD : MeasureTheory.IsAddFundamentalDomain L U μ := by
    have h := ZSpan.isAddFundamentalDomain b μ
    rw [show Submodule.span ℤ (Set.range b) = L from Module.Basis.ofZLatticeBasis_span ℝ L _] at h
    exact h
  have hU := ZSpan.fundamentalDomain_isBounded b
  have ht : μ U < ⊤ := hU.measure_lt_top
  have hp : 0 < μ.real U := ENNReal.toReal_pos (hD.measure_ne_zero (NeZero.ne μ)) ht.ne
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hU
  have hsub : U ⊆ Metric.closedBall 0 |R| := fun x hx ↦
    mem_closedBall_zero_iff.mpr ((hR x hx).trans (le_abs_self _))
  refine ⟨(μ.real U)⁻¹ • ∫ x, f x ∂μ, fun n ↦ ?_⟩
  obtain ⟨C, hC, h⟩ :=
    latticeMean_rate L hD (ZSpan.fundamentalDomain_measurableSet b) hp ht hsub (abs_nonneg R) n hf
      hd
  exact ⟨C, hC, fun t h₁ h₂ ↦ h t h₁ h₂ 0 ((norm_zero : ‖(0 : E)‖ = 0).trans_le (abs_nonneg R))⟩

include μ in
/-- At mesh x raised to minus the reciprocal dimension, a smooth compactly
supported lattice sum divided by x differs from a constant by less than
any real power up to a fixed factor. Choose the mesh order as a multiple
of the dimension to recover an integer decay rate in x. -/
public theorem lattice_sum_rapid [IsZLattice ℝ L] (hE : Module.finrank ℝ E ≠ 0) {f : E → F}
    (hf : HasCompactSupport f) (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ∃ c : F,
      ∀ r : ℝ,
        (fun x : ℝ ↦
            (1 / x) • (∑' y : L, f (((1 / x) ^ (Module.finrank ℝ E : ℝ)⁻¹) • y.val)) -
              c) =O[Filter.atTop]
          (fun x ↦ x ^ r) := by
  obtain ⟨c, hc⟩ := latticeMean_all_orders L (μ := μ) hf hd
  refine ⟨c, fun r ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (-r)
  obtain ⟨C, hC, h⟩ := hc (Module.finrank ℝ E * m)
  refine Asymptotics.IsBigO.of_bound C ((Filter.eventually_ge_atTop 1).mono fun x hx ↦ ?_)
  have hx' := zero_lt_one.trans_le hx
  have hp := one_div_pos.mpr hx'
  let t := (1 / x) ^ (Module.finrank ℝ E : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hp _
  have ht' : t ≤ 1 :=
    Real.rpow_le_one hp.le (one_div_le_one_div_of_le zero_lt_one hx |>.trans (one_div_one.le))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have he : t ^ Module.finrank ℝ E = 1 / x := Real.rpow_inv_natCast_pow hp.le hE
  have hb := h t ht ht'
  simp only [latticeMean, add_zero, pow_mul, he] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx'.le r), one_div, inv_pow, ← Real.rpow_natCast, ←
    Real.rpow_neg hx'.le]
  exact Real.rpow_le_rpow_of_exponent_le hx (neg_le.mp hm.le)

end PseudoPrime.Analysis
