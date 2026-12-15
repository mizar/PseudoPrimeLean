/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindClassSeries
public import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Mellin continuation for smoothed principal ideal sums -/

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- Entire numerators and denominators agreeing with a fixed function on the
right half-plane have equal cross products everywhere by analytic uniqueness.
This compares different smooth weights without dividing at their zeros. -/
private theorem cross_product {f A B C D : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (hC : Differentiable ℂ C) (hD : Differentiable ℂ D)
    (h : ∀ s : ℂ, 1 < s.re → A s = B s * f s) (h' : ∀ s : ℂ, 1 < s.re → C s = D s * f s) :
    A * D = C * B := by
  have h₂ : 1 < (2 : ℂ).re := (Complex.re_ofNat 2).symm ▸ one_lt_two
  refine
    AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (fun x _ ↦ (hA.mul hD).analyticAt x)
      (fun x _ ↦ (hC.mul hB).analyticAt x) ?_
  refine (Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds h₂)).mono fun s hs ↦ ?_
  rw [Pi.mul_apply, Pi.mul_apply, h s hs, h' s hs]
  ring

/-- If every point has an entire multiplier nonzero there making the given
right-half-plane function entire, the local quotients glue to an entire continuation.
The multiplier is allowed to vary with the evaluation point. -/
private theorem glue_quotients (f : ℂ → ℂ)
    (h :
      ∀ z : ℂ,
        ∃ A B : ℂ → ℂ,
          Differentiable ℂ A ∧ Differentiable ℂ B ∧ B z ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → A s = B s * f s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = f s := by
  choose A B hA hB hn he using h
  refine ⟨fun z ↦ A z z / B z z, fun z ↦ ?_, fun s hs ↦ ?_⟩
  · refine ((hA z z).div (hB z z) (hn z)).congr_of_eventuallyEq ?_
    refine ((hB z).continuous.continuousAt.eventually_ne (hn z)).mono fun w hw ↦ ?_
    exact
      (div_eq_div_iff (hn w) hw).mpr
        (congrFun (cross_product (hA w) (hB w) (hA z) (hB z) (he w) (he z)) w)
  · exact (div_eq_iff (hn s)).mpr ((he s s hs).trans (mul_comm _ _))

/-- Dilation scales the absolute Mellin integral by the norm of the
inverse power. This provides a summable majorant for exchanging sum and integral. -/
private theorem integral_norm_dilation (w : ℝ → ℂ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (s - 1) • w (a * t)‖) =
      ‖(a : ℂ) ^ (-s)‖ * ∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (s - 1) • w t‖ := by
  let F := fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) • w t‖
  have h (t : ℝ) : ‖(t : ℂ) ^ (s - 1) • w (a * t)‖ = (a ^ (1 - s.re)) * F (a * t) := by
    unfold F
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow ha.le, mul_smul, norm_smul ((a : ℂ) ^ (s - 1)),
      Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.sub_re, Complex.one_re, ← mul_assoc, ←
      Real.rpow_add ha, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
  simp only [h]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi F 0 ha, mul_zero,
    smul_eq_mul, ← mul_assoc, Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.neg_re, ←
    Real.rpow_neg_one, ← Real.rpow_add ha, show 1 - s.re + -1 = -s.re by ring]

variable {K : Type} [Field K] [NumberField K]
variable (J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)))

/-- Smooth the principal ideal counting measure by dilating a scalar weight
with the absolute ideal norms. The Mellin transform factors on the convergence
half-plane, and small-argument asymptotics will supply the continuation. -/
@[expose]
public noncomputable def principalSmoothing (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' I : PrincipalMultiples J, w (I.val.val.absNorm * t)

/-- For an absolutely Mellin-integrable weight and real part greater than one,
integrate the smoothed principal series termwise. Absolute convergence follows
from the full ideal series restricted to the principal multiples. -/
public theorem mellin_principalSmoothing {w : ℝ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hw : MellinConvergent w s) :
    mellin (principalSmoothing J w) s = mellin w s * principalZeta J s := by
  let F (I : PrincipalMultiples J) (t : ℝ) := (t : ℂ) ^ (s - 1) • w (I.val.val.absNorm * t)
  have hp (I : PrincipalMultiples J) : 0 < (I.val.val.absNorm : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.val)
  have hi (I : PrincipalMultiples J) : MeasureTheory.IntegrableOn (F I) (Set.Ioi 0) :=
    (MellinConvergent.comp_mul_left (hp I)).mpr hw
  have hsum :=
    ((summable_nonzeroIdealZetaWeight K hs).subtype
        (fun I ↦ J ∣ I ∧ Submodule.IsPrincipal I.val)).norm
  have hnorm : Summable fun I ↦ ∫ t : ℝ in Set.Ioi 0, ‖F I t‖ := by
    refine (hsum.mul_right (∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (s - 1) • w t‖)).congr fun I ↦ ?_
    rw [integral_norm_dilation w s (hp I), Complex.ofReal_natCast]
    exact congrArg (fun z : ℂ ↦ ‖z‖ * _) (nonzeroIdealZetaWeight_apply K s I.val)
  have hc : Countable (PrincipalMultiples J) := by
    apply Set.countable_univ_iff.mp
    refine hsum.countable_support.mono fun I _ ↦ ?_
    change ‖nonzeroIdealZetaWeight K s I.val‖ ≠ 0
    rw [nonzeroIdealZetaWeight_apply, norm_ne_zero_iff, Complex.cpow_ne_zero_iff]
    exact Or.inl (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.val).ne')
  unfold mellin principalSmoothing
  simp only [smul_eq_mul, ← tsum_mul_left]
  refine (MeasureTheory.integral_tsum_of_summable_integral_norm hi hnorm).symm.trans ?_
  rw [principalZeta, ← tsum_mul_left]
  refine tsum_congr fun I ↦ ?_
  change mellin (fun t ↦ w (I.val.val.absNorm * t)) s = mellin w s * _
  rw [mellin_comp_mul_left w s (hp I), Complex.ofReal_natCast, smul_eq_mul,
    nonzeroIdealZetaWeight_apply, mul_comm]

/-- The rescaled sum at reciprocal arguments supplies the second function
of a weak functional equation. Its rapid convergence to c gives the sole pole,
so no separate functional equation for a dual ideal class is required. -/
private theorem entire_mellin_of_rapid {f : ℝ → ℂ} {c : ℂ} (hf : ContinuousOn f (Set.Ioi 0))
    (ht : ∀ᶠ t in Filter.atTop, f t = 0)
    (hr : ∀ r : ℝ, (fun x : ℝ ↦ f (1 / x) / x - c) =O[Filter.atTop] (fun x ↦ x ^ r)) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ s : ℂ, 1 < s.re → A s = (s - 1) * mellin f s := by
  have hg : ContinuousOn (fun x : ℝ ↦ f (1 / x) / x) (Set.Ioi 0) :=
    (hf.comp (continuousOn_const.div continuousOn_id (fun _ hx ↦ ne_of_gt hx))
          (fun _ hx ↦ one_div_pos.mpr hx)).div
      Complex.continuous_ofReal.continuousOn (fun _ hx ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
  let P : WeakFEPair ℂ :=
    { f := f
      g := fun x ↦ f (1 / x) / x
      k := 1
      ε := 1
      f₀ := 0
      g₀ := c
      hf_int := hf.locallyIntegrableOn measurableSet_Ioi
      hg_int := hg.locallyIntegrableOn measurableSet_Ioi
      hk := zero_lt_one
      hε := one_ne_zero
      h_feq := fun x hx ↦ by
        rw [Real.rpow_one, one_mul, smul_eq_mul,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))]
      hf_top := fun r ↦
        (Asymptotics.isBigO_zero _ _).congr' (ht.mono fun _ h ↦ (sub_zero _).trans h |>.symm)
          Filter.EventuallyEq.rfl
      hg_top := hr }
  refine
    ⟨fun s ↦ (s - 1) * P.Λ₀ s + c,
      ((differentiable_id.sub_const 1).mul P.differentiable_Λ₀).add_const c, fun s hs ↦ ?_⟩
  have he : mellin f s = P.Λ s := by
    simpa only [show P.f = f from rfl, show P.f₀ = 0 from rfl, sub_zero] using
      (P.hasMellin (s := s) hs).2
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hs.ne' (congrArg Complex.re h))
  change (s - 1) * P.Λ₀ s + c = _
  rw [he, P.Λ₀_eq]
  change (s - 1) * (P.Λ s + (1 / s) • (0 : ℂ) + ((1 : ℂ) / ((↑(1 : ℝ) : ℂ) - s)) • c) + c = _
  rw [smul_zero, add_zero, Complex.ofReal_one, smul_eq_mul, ← neg_sub s 1, div_neg, neg_mul,
    mul_add, mul_neg, ← mul_assoc, mul_one_div, div_self hn, one_mul, add_assoc, neg_add_cancel,
    add_zero]

/-- A weight vanishing above B gives a finite sum near each positive argument.
Use the finiteness of ideals of bounded norm to obtain continuity for Mellin inversion. -/
private theorem smoothing_continuous {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Ioi 0))
    (ht : ∀ᶠ t in Filter.atTop, w t = 0) : ContinuousOn (principalSmoothing J w) (Set.Ioi 0) := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ht
  intro x hx
  have hx' : 0 < x / 2 := half_pos hx
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (x / 2))
  let S := {I : PrincipalMultiples J | I.val.val.absNorm ≤ N}
  have hS : S.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le₀ N).preimage Subtype.val_injective.injOn
  apply ContinuousAt.continuousWithinAt
  have hcont (I : PrincipalMultiples J) :
    ContinuousAt (fun t : ℝ ↦ w (I.val.val.absNorm * t)) x := by
    have hp : 0 < (I.val.val.absNorm : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.val)
    exact
      (hw.continuousAt (isOpen_Ioi.mem_nhds (mul_pos hp hx))).comp
        (continuousAt_const.mul continuousAt_id)
  have hfin : ContinuousAt (fun t ↦ ∑ I ∈ hS.toFinset, w (I.val.val.absNorm * t)) x :=
    tendsto_finsetSum _ (fun I _ ↦ (hcont I).tendsto)
  refine hfin.congr ?_
  refine (eventually_gt_nhds (half_lt_self (show 0 < x from hx))).mono fun t ht ↦ ?_
  refine (tsum_eq_sum fun I hI ↦ hB _ ?_).symm
  have hn : N < I.val.val.absNorm := lt_of_not_ge fun h ↦ hI (hS.mem_toFinset.mpr h)
  exact
    ((div_lt_iff₀ hx').mp (hN.trans (Nat.cast_lt.mpr hn))).le.trans
      (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _))

/-- All ideal norms are at least one, hence the smoothed series vanishes
at infinity whenever the original weight does. -/
private theorem smoothing_vanishes {w : ℝ → ℂ} (ht : ∀ᶠ t in Filter.atTop, w t = 0) :
    ∀ᶠ t in Filter.atTop, principalSmoothing J w t = 0 := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ht
  refine ((Filter.eventually_ge_atTop B).and (Filter.eventually_ge_atTop 0)).mono fun t ht ↦ ?_
  unfold principalSmoothing
  refine (tsum_congr (g := fun _ ↦ (0 : ℂ)) ?_).trans tsum_zero
  exact fun I ↦
    hB _
      (ht.1.trans
        (le_mul_of_one_le_left ht.2
          (Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.val))))

/-- A normalized bump in the interval (1,3), twisted by the complementary
power, has Mellin transform one at the prescribed point. Its support stays
away from the singularity of the power at zero. -/
private theorem weight_exists (z : ℂ) :
    ∃ w : ℝ → ℂ,
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) w (Set.Ioi 0) ∧
        Function.support w ⊆ Set.Ioo 1 3 ∧ mellin w z = 1 := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, one_half_pos, one_half_lt_one⟩
  let v := b.normed MeasureTheory.volume
  have hv : Function.support v ⊆ Set.Ioo 1 3 := by
    rw [show Function.support v = Metric.ball 2 1 from b.support_normed_eq, Real.ball_eq_Ioo]
    rw [show (2 : ℝ) - 1 = 1 by ring, show (2 : ℝ) + 1 = 3 by ring]
  refine ⟨fun t ↦ (t : ℂ) ^ (1 - z) * v t, ?_, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (fun t : ℂ ↦ t ^ (1 - z)) Complex.slitPlane :=
      differentiableOn_id.cpow_const (fun _ h ↦ h)
    intro t ht
    have hp := hd.analyticOnNhd Complex.isOpen_slitPlane _ (Complex.ofReal_mem_slitPlane.mpr ht)
    have hcast := Complex.ofRealCLM.contDiff (n := (↑(⊤ : ℕ∞)))
    exact
      (((hp.contDiffAt.restrict_scalars ℝ).comp t hcast.contDiffAt).mul
          (hcast.comp b.contDiff_normed).contDiffAt).contDiffWithinAt
  · exact fun t ht ↦
      hv (show v t ≠ 0 from fun h ↦ ht (mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.mpr h)))
  · unfold mellin
    trans ∫ t in Set.Ioi (0 : ℝ), (v t : ℂ)
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      change (t : ℂ) ^ (z - 1) * ((t : ℂ) ^ (1 - z) * v t) = _
      rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)),
        sub_add_sub_cancel, sub_self, Complex.cpow_zero, one_mul]
    · have h0 (t : ℝ) (ht : t ∉ Set.Ioi (0 : ℝ)) : (v t : ℂ) = 0 := by
        exact
          Complex.ofReal_eq_zero.mpr
            (by
              by_contra hn
              exact ht (zero_lt_one.trans (hv hn).1))
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h0, integral_complex_ofReal,
        show (∫ t, v t) = 1 from b.integral_normed, Complex.ofReal_one]

/-- A smooth weight supported between one and three has an entire Mellin
transform. Both endpoint bounds follow from eventual vanishing. -/
private theorem weight_mellin {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Ioi 0))
    (hs : Function.support w ⊆ Set.Ioo 1 3) :
    Differentiable ℂ (mellin w) ∧ ∀ s, MellinConvergent w s := by
  have hi := hw.locallyIntegrableOn (μ := MeasureTheory.volume) measurableSet_Ioi
  have ht (r : ℝ) : w =O[Filter.atTop] (fun x ↦ x ^ r) := by
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ Filter.EventuallyEq.rfl
    exact
      (Filter.eventually_ge_atTop 3).mono fun x hx ↦
        (not_ne_iff.mp fun hn ↦ (hs hn).2.not_ge hx).symm
  have hb (r : ℝ) : w =O[nhdsWithin 0 (Set.Ioi 0)] (fun x ↦ x ^ r) := by
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ Filter.EventuallyEq.rfl
    exact
      ((eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
        fun x hx ↦ (not_ne_iff.mp fun hn ↦ (hs hn).1.not_ge hx.le).symm
  exact
    ⟨fun s ↦
      mellin_differentiableAt_of_isBigO_rpow hi (ht _) (lt_add_one s.re) (hb _) (sub_one_lt s.re),
      fun s ↦ mellinConvergent_of_isBigO_rpow hi (ht _) (lt_add_one s.re) (hb _) (sub_one_lt s.re)⟩

/-- Rapid convergence of the normalized smooth counts for every integral
ideal implies continuation for all number fields. For each target point
choose a weight with Mellin transform one there, remove the pole in its
smoothed series, then glue the quotients and sum over ideal classes. -/
public theorem continuation_of_smooth_counts
    (h :
      ∀ (F : Type) [Field F] [NumberField F]
        (L : nonZeroDivisors (Ideal (NumberField.RingOfIntegers F))) (w : ℝ → ℂ),
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) w (Set.Ioi 0) →
          Function.support w ⊆ Set.Ioo 1 3 →
          ∃ c : ℂ,
            ∀ r : ℝ,
              (fun x : ℝ ↦ principalSmoothing L w (1 / x) / x - c) =O[Filter.atTop]
                (fun x ↦ x ^ r)) :
    HasDedekindContinuation := by
  apply continuation_of_principal
  intro F _ _ L
  refine glue_quotients (fun s ↦ (s - 1) * principalZeta L s) fun z ↦ ?_
  obtain ⟨w, hw, hs, hz⟩ := weight_exists z
  obtain ⟨c, hc⟩ := h F L w hw hs
  have ht : ∀ᶠ t in Filter.atTop, w t = 0 :=
    (Filter.eventually_ge_atTop 3).mono fun _ ht ↦ not_ne_iff.mp fun hn ↦ (hs hn).2.not_ge ht
  obtain ⟨A, hA, he⟩ :=
    entire_mellin_of_rapid (smoothing_continuous L hw.continuousOn ht) (smoothing_vanishes L ht) hc
  obtain ⟨hd, hm⟩ := weight_mellin hw.continuousOn hs
  refine ⟨A, mellin w, hA, hd, hz.trans_ne one_ne_zero, fun s h₁ ↦ ?_⟩
  rw [he s h₁, mellin_principalSmoothing L h₁ (hm s), mul_left_comm]

end PseudoPrime.AnalyticNumberTheory.NumberField
