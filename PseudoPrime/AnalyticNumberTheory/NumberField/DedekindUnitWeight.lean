/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindOrbits
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-! # Smooth unit weights in the mixed embedding -/

namespace PseudoPrime.AnalyticNumberTheory.NumberField

variable {K : Type} [Field K] [NumberField K]

attribute [local instance 10] Classical.propDecidable

/-- At positive mixed norm each coordinate is nonzero, so its absolute
value is smooth. The finite product gives smoothness of the radial coordinate. -/
private theorem smooth_mixed_norm {x : NumberField.mixedEmbedding.mixedSpace K}
    (hx : NumberField.mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y ↦ NumberField.mixedEmbedding.norm y) x := by
  simp only [NumberField.mixedEmbedding.norm_apply]
  refine contDiffAt_prod fun w _ ↦ ContDiffAt.pow ?_ _
  have hn := NumberField.mixedEmbedding.norm_ne_zero_iff.mp hx w
  change ContDiffAt ℝ _ (fun y ↦ NumberField.mixedEmbedding.normAtPlace w y) x
  rcases w.isReal_or_isComplex with hr | hc
  · simp only [NumberField.mixedEmbedding.normAtPlace_apply_of_isReal hr] at hn ⊢
    exact
      ContDiffAt.norm ℝ ((contDiffAt_apply ℝ _ _ _).comp x contDiffAt_fst) (norm_ne_zero_iff.mp hn)
  · simp only [NumberField.mixedEmbedding.normAtPlace_apply_of_isComplex hc] at hn ⊢
    exact
      ContDiffAt.norm ℝ ((contDiffAt_apply ℝ _ _ _).comp x contDiffAt_snd) (norm_ne_zero_iff.mp hn)

/-- Bounded sets meet the unit group in finitely many points since the
mixed embedding of the ring of integers is a closed discrete lattice. -/
private theorem finite_small_units (B : ℝ) :
    {u : (NumberField.RingOfIntegers K)ˣ |
        ‖NumberField.mixedEmbedding K (u.val : K)‖ ≤ B}.Finite := by
  let L := NumberField.mixedEmbedding.integerLattice K
  have hL : IsClosed (L : Set (NumberField.mixedEmbedding.mixedSpace K)) := by
    rw [← Submodule.coe_toAddSubgroup]
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact AddSubgroup.isClosed_of_discreteTopology
  have hd : IsDiscrete (L : Set (NumberField.mixedEmbedding.mixedSpace K)) := by
    have : DiscreteTopology (L : Set (NumberField.mixedEmbedding.mixedSpace K)) :=
      inferInstanceAs (DiscreteTopology L)
    exact DiscreteTopology.isDiscrete
  have hfin := ((isCompact_closedBall 0 B).inter_right hL).finite (hd.mono Set.inter_subset_right)
  let i := fun u : (NumberField.RingOfIntegers K)ˣ ↦ NumberField.mixedEmbedding K (u.val : K)
  have hi : Function.Injective i :=
    (NumberField.mixedEmbedding_injective K).comp
      (NumberField.RingOfIntegers.coe_injective.comp Units.val_injective)
  exact (hfin.preimage hi.injOn).subset fun u hu ↦ ⟨mem_closedBall_zero_iff.mpr hu, ⟨u.val, rfl⟩⟩

/-- Near a vector with nonzero coordinates, only finitely many unit
translates can hit a fixed ball. Bound each embedding of a contributing
unit by dividing by a common local lower bound on the coordinates. -/
private theorem finite_unit_window {x : NumberField.mixedEmbedding.mixedSpace K}
    (hx : NumberField.mixedEmbedding.norm x ≠ 0) (B : ℝ) :
    ∃ S : Finset (NumberField.RingOfIntegers K)ˣ,
      ∀ᶠ y in nhds x, ∀ u : (NumberField.RingOfIntegers K)ˣ, ‖u • y‖ < B → u ∈ S := by
  obtain ⟨v, _, hv⟩ :=
    Finset.exists_min_image Finset.univ (fun w ↦ NumberField.mixedEmbedding.normAtPlace w x)
      Finset.univ_nonempty
  let a := NumberField.mixedEmbedding.normAtPlace v x / 2
  have hpos :=
    (NumberField.mixedEmbedding.normAtPlace_nonneg v x).lt_of_ne
      (NumberField.mixedEmbedding.norm_ne_zero_iff.mp hx v).symm
  have h : ∀ᶠ y in nhds x, ∀ w, a < NumberField.mixedEmbedding.normAtPlace w y :=
    Filter.eventually_all.mpr fun w ↦
      (NumberField.mixedEmbedding.continuous_normAtPlace w).continuousAt.eventually
        (eventually_gt_nhds ((half_lt_self hpos).trans_le (hv w (Finset.mem_univ _))))
  refine ⟨(finite_small_units (K := K) (B / a)).toFinset, h.mono fun y hy u hu ↦ ?_⟩
  rw [Set.Finite.mem_toFinset]
  change ‖NumberField.mixedEmbedding K (u.val : K)‖ ≤ B / a
  rw [NumberField.mixedEmbedding.norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
  intro w hw
  apply (le_div_iff₀ (half_pos hpos)).mpr
  refine
    (mul_le_mul_of_nonneg_left (hy w).le (NumberField.mixedEmbedding.normAtPlace_nonneg w _)).trans
      ?_
  rw [NumberField.mixedEmbedding.norm_eq_sup'_normAtPlace] at hu
  have h' :=
    (Finset.le_sup' (fun v ↦ NumberField.mixedEmbedding.normAtPlace v (u • y)) hw).trans hu.le
  rw [NumberField.mixedEmbedding.unitSMul_smul, map_mul] at h'
  exact h'

/-- The sum of all translates is a smooth denominator off the coordinate
hyperplanes because locally only finitely many terms survive. -/
private theorem smooth_unit_sum {b : NumberField.mixedEmbedding.mixedSpace K → ℝ} {B : ℝ}
    (hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b) (hs : Function.support b = Metric.ball 0 B)
    {x : NumberField.mixedEmbedding.mixedSpace K} (hx : NumberField.mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y ↦ ∑' u : (NumberField.RingOfIntegers K)ˣ, b (u • y)) x := by
  obtain ⟨S, hS⟩ := finite_unit_window hx B
  have hd (u : (NumberField.RingOfIntegers K)ˣ) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y ↦ b (u • y)) x := by
    simp only [NumberField.mixedEmbedding.unitSMul_smul]
    exact hb.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)
  refine (ContDiffAt.sum (s := S) (fun u _ ↦ hd u)).congr_of_eventuallyEq ?_
  refine hS.mono fun y hy ↦ tsum_eq_sum fun u hu ↦ not_ne_iff.mp fun hn ↦ hu (hy u ?_)
  exact mem_ball_zero_iff.mp (hs ▸ (show u • y ∈ Function.support b from hn))

/-- On the radial interval up to three a single bounded ball meets every
unit orbit. Divide a fundamental-cone representative by three to enter
the bounded norm-at-most-one part of the cone. -/
private theorem orbit_ball (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ,
      ∀ y : NumberField.mixedEmbedding.mixedSpace K,
        NumberField.mixedEmbedding.norm y ≠ 0 →
          NumberField.mixedEmbedding.norm y ≤ 3 →
          ∃ u : (NumberField.RingOfIntegers K)ˣ, ‖u • y‖ < B := by
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp
      (NumberField.mixedEmbedding.fundamentalCone.isBounded_normLeOne K)
  refine ⟨3 * C + 1, fun y hy h3 ↦ ?_⟩
  obtain ⟨u, hu⟩ := NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem hy
  have hp : 0 < (1 / 3 : ℝ) := by norm_num only
  have hpow :=
    pow_le_of_le_one hp.le (show (1 / 3 : ℝ) ≤ 1 by norm_num only)
      (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have h :=
    hC ((1 / 3 : ℝ) • (u • y))
      ⟨NumberField.mixedEmbedding.fundamentalCone.smul_mem_of_mem hu hp.ne', by
        rw [Set.mem_ofPred_eq, NumberField.mixedEmbedding.norm_smul, abs_of_pos hp,
          NumberField.mixedEmbedding.norm_unit_smul]
        exact
          (mul_le_mul hpow h3 (NumberField.mixedEmbedding.norm_nonneg y) hp.le).trans
            (show (1 / 3 : ℝ) * 3 ≤ 1 by norm_num only)⟩
  rw [norm_smul, Real.norm_of_nonneg hp.le] at h
  exact ⟨u, by linarith only [h]⟩

/-- A nonnegative cutoff positive on the chosen ball has positive unit
sum on the radial shell. The finite window supplies summability. -/
private theorem unit_sum_pos {b : NumberField.mixedEmbedding.mixedSpace K → ℝ} {B : ℝ}
    (hs : Function.support b = Metric.ball 0 B) (hb : ∀ x, 0 ≤ b x)
    {x : NumberField.mixedEmbedding.mixedSpace K} (hx : NumberField.mixedEmbedding.norm x ≠ 0)
    (hu : ∃ u : (NumberField.RingOfIntegers K)ˣ, ‖u • x‖ < B) :
    0 < ∑' u : (NumberField.RingOfIntegers K)ˣ, b (u • x) := by
  obtain ⟨S, hS⟩ := finite_unit_window hx B
  have hsum : Summable (fun u : (NumberField.RingOfIntegers K)ˣ ↦ b (u • x)) := by
    apply summable_of_hasFiniteSupport
    exact
      S.finite_toSet.subset fun u h ↦
        hS.self_of_nhds u (mem_ball_zero_iff.mp (hs ▸ (show u • x ∈ Function.support b from h)))
  obtain ⟨u, hu⟩ := hu
  refine hsum.tsum_pos (fun _ ↦ hb _) u ((hb _).lt_of_ne ?_)
  exact Ne.symm (show u • x ∈ Function.support b from hs.symm ▸ mem_ball_zero_iff.mpr hu)

/-- A smooth radial weight supported in (1,3) is the sum along each
nondegenerate unit orbit of a smooth compactly supported function vanishing
at zero. Normalize a cutoff by its locally finite sum over all units. -/
public theorem exists_unit_weight (K : Type) [Field K] [NumberField K] {w : ℝ → ℂ}
    (hw : ContDiffOn ℝ (↑(⊤ : ℕ∞)) w (Set.Ioi 0)) (hs : Function.support w ⊆ Set.Ioo 1 3) :
    ∃ f : NumberField.mixedEmbedding.mixedSpace K → ℂ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
        HasCompactSupport f ∧
        f 0 = 0 ∧
        ∀ y,
          NumberField.mixedEmbedding.norm y ≠ 0 →
            (∑' u : (NumberField.RingOfIntegers K)ˣ, f (u • y)) =
              w (NumberField.mixedEmbedding.norm y) := by
  obtain ⟨B, hB⟩ := orbit_ball K
  obtain ⟨b, hb, hd, hr⟩ :=
    (Metric.isOpen_ball (x := (0 : NumberField.mixedEmbedding.mixedSpace K)) (ε :=
          B)).exists_contDiff_support_eq
      (n := ⊤)
  let D := fun y ↦ ∑' u : (NumberField.RingOfIntegers K)ˣ, b (u • y)
  let f := fun y ↦ ((b y / D y : ℝ) : ℂ) * w (NumberField.mixedEmbedding.norm y)
  have hp (y) (hy : NumberField.mixedEmbedding.norm y ≠ 0)
    (h3 : NumberField.mixedEmbedding.norm y ≤ 3) : D y ≠ 0 :=
    (unit_sum_pos hb (fun x ↦ (hr ⟨x, rfl⟩).1) hy (hB y hy h3)).ne'
  have hz (y) (h : NumberField.mixedEmbedding.norm y ∉ Set.Icc 1 3) : f y = 0 :=
    mul_eq_zero_of_right _ (not_ne_iff.mp fun hn ↦ h (Set.Ioo_subset_Icc_self (hs hn)))
  refine ⟨f, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_, hz 0 ?_, fun y hy ↦ ?_⟩
  · by_cases h : NumberField.mixedEmbedding.norm y ∈ Set.Icc 1 3
    · have h0 := zero_lt_one.trans_le h.1
      have hm := smooth_mixed_norm h0.ne'
      have hD := hd.contDiffAt.div (smooth_unit_sum hd hb h0.ne') (hp y h0.ne' h.2)
      exact
        (Complex.ofRealCLM.contDiff.contDiffAt.comp y hD).mul
          ((hw.contDiffAt (isOpen_Ioi.mem_nhds h0)).comp y hm)
    · exact
        (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (((NumberField.mixedEmbedding.continuous_norm K).continuousAt.eventually
                (isClosed_Icc.isOpen_compl.eventually_mem h)).mono
            fun x hx ↦ hz x hx)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 B) ?_
    intro y hy
    apply Metric.ball_subset_closedBall
    rw [← hb]
    exact fun h ↦
      hy
        (by
          unfold f
          rw [h, zero_div, Complex.ofReal_zero, zero_mul])
  · rw [map_zero]
    exact fun h ↦ zero_lt_one.not_ge h.1
  · have hD (u : (NumberField.RingOfIntegers K)ˣ) : D (u • y) = D y := by
      unfold D
      simp only [← mul_smul]
      exact (Equiv.mulRight u).tsum_eq (fun v ↦ b (v • y))
    unfold f
    simp only [hD, NumberField.mixedEmbedding.norm_unit_smul, tsum_mul_right, ← Complex.ofReal_tsum,
      tsum_div_const]
    by_cases hn : w (NumberField.mixedEmbedding.norm y) = 0
    · rw [hn, mul_zero]
    · rw [show (∑' u : (NumberField.RingOfIntegers K)ˣ, b (u • y)) = D y from rfl,
        div_self (hp y hy (hs hn).2.le), Complex.ofReal_one, one_mul]

/-- A rapid Riemann-sum estimate for compact smooth functions on ideal
lattices implies Dedekind continuation. Unfold the normalized unit weight,
then apply the Mellin continuation theorem to all principal counts. -/
public theorem continuation_of_lattice_sums
    (h :
      ∀ (F : Type) [Field F] [NumberField F]
        (L : nonZeroDivisors (Ideal (NumberField.RingOfIntegers F)))
        (f : NumberField.mixedEmbedding.mixedSpace F → ℂ),
        ContDiff ℝ (↑(⊤ : ℕ∞)) f →
          HasCompactSupport f →
          f 0 = 0 →
          ∃ c : ℂ,
            ∀ r : ℝ,
              (fun x : ℝ ↦
                  (∑' y : NumberField.mixedEmbedding.idealLattice F (FractionalIdeal.mk0 F L),
                        f (((1 / x) ^ (Module.finrank ℚ F : ℝ)⁻¹) • y.val)) /
                      x -
                    c) =O[Filter.atTop]
                (fun x ↦ x ^ r)) :
    HasDedekindContinuation := by
  apply continuation_of_smooth_counts
  intro F _ _ L w hw hs
  obtain ⟨f, hd, hf, hz, hu⟩ := exists_unit_weight F hw hs
  obtain ⟨c, hc⟩ := h F L f hd hf hz
  refine ⟨c, fun r ↦ (hc r).congr' ?_ Filter.EventuallyEq.rfl⟩
  refine (Filter.eventually_gt_atTop 0).mono fun x hx ↦ ?_
  exact congrArg (fun z : ℂ ↦ z / x - c) (reciprocal_smoothing_eq (J := L) hf hz hu hx).symm

end PseudoPrime.AnalyticNumberTheory.NumberField
