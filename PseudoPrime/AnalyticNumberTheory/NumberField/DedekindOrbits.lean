/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindMellin
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone

/-! # Unfolding principal ideal sums over the mixed embedding -/

namespace PseudoPrime.AnalyticNumberTheory.NumberField

variable {K : Type} [Field K]
variable {J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))}

/-- Fix a generator of each principal multiple to parametrize its orbit.
The choice disappears upon summing over all units. -/
private noncomputable def orbitGenerator (I : PrincipalMultiples J) :
    NumberField.RingOfIntegers K :=
  @Submodule.IsPrincipal.generator _ _ _ _ _ I.val.val I.property.2

/-- The chosen generator spans the original ideal, so the orbit remembers
its ideal index even after a unit acts. -/
private theorem span_orbitGenerator (I : PrincipalMultiples J) :
    Ideal.span {orbitGenerator I} = I.val.val := by
  let := I.property.2
  exact Ideal.span_singleton_generator I.val.val

/-- Nonzero ideal indices give nonzero generators by the span criterion.
This makes the action on generators free. -/
private theorem orbitGenerator_ne_zero (I : PrincipalMultiples J) : orbitGenerator I ≠ 0 := by
  intro h
  exact
    (mem_nonZeroDivisors_iff_ne_zero.mp I.val.property)
      ((span_orbitGenerator I).symm.trans (Ideal.span_singleton_eq_bot.mpr h))

/-- Multiplying the chosen generator by a unit preserves its principal
ideal. This identifies the ideal component of the orbit parametrization. -/
private theorem span_unit_generator (I : PrincipalMultiples J)
    (u : (NumberField.RingOfIntegers K)ˣ) : Ideal.span {u.val * orbitGenerator I} = I.val.val := by
  rw [mul_comm]
  exact (Ideal.span_singleton_eq_span_singleton.mpr ⟨u, rfl⟩).symm.trans (span_orbitGenerator I)

/-- The unit multiples of the selected generators enumerate nonzero
elements of J without repetitions. Equality of spans recovers the ideal,
and cancellation of a nonzero generator recovers the unit. -/
private theorem orbit_injective :
    Function.Injective
      (fun p : PrincipalMultiples J × (NumberField.RingOfIntegers K)ˣ ↦
        p.2.val * orbitGenerator p.1) := by
  rintro ⟨I, u⟩ ⟨L, v⟩ (h : u.val * orbitGenerator I = v.val * orbitGenerator L)
  have hi : I = L := by
    apply Subtype.ext
    apply Subtype.ext
    rw [← span_unit_generator I u, ← span_unit_generator L v, h]
  subst L
  exact Prod.ext rfl (Units.ext (mul_right_cancel₀ (orbitGenerator_ne_zero I) h))

variable [NumberField K]

/-- Each nonzero element of J generates a principal multiple. Associatedness
then supplies the unit needed in the lattice parametrization. -/
private theorem orbit_surjective {x : NumberField.RingOfIntegers K} (hx : x ∈ J.val) (hne : x ≠ 0) :
    ∃ I : PrincipalMultiples J,
      ∃ u : (NumberField.RingOfIntegers K)ˣ, u.val * orbitGenerator I = x := by
  have hs : Ideal.span {x} ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦ hne (Ideal.span_singleton_eq_bot.mp h)
  let I : PrincipalMultiples J :=
    ⟨⟨Ideal.span {x}, hs⟩, nonZeroDivisors_dvd_iff_dvd_coe.mpr (Ideal.dvd_span_singleton.mpr hx),
      inferInstance⟩
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (span_orbitGenerator I)
  exact ⟨I, u, (mul_comm _ _).trans hu⟩

/-- Send an ideal and unit to the corresponding lattice point. Divisibility
by J ensures that the chosen multiple belongs to the embedded ideal. -/
private noncomputable def orbitPoint (p : PrincipalMultiples J × (NumberField.RingOfIntegers K)ˣ) :
    NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) := by
  let x := p.2.val * orbitGenerator p.1
  have hx : x ∈ J.val :=
    Ideal.dvd_span_singleton.mp
      ((span_unit_generator p.1 p.2).symm ▸ nonZeroDivisors_dvd_iff_dvd_coe.mp p.1.property.1)
  refine
    ⟨NumberField.mixedEmbedding K x,
      (NumberField.mixedEmbedding.mem_idealLattice K _).mpr ⟨x, ?_, rfl⟩⟩
  rw [FractionalIdeal.coe_mk0]
  exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩

/-- Injectivity of the mixed embedding transfers uniqueness of the generator
and unit to the lattice. This allows reindexing the compactly supported sum. -/
private theorem orbitPoint_injective : Function.Injective (orbitPoint (J := J)) := by
  intro p q h
  exact
    orbit_injective
      (NumberField.RingOfIntegers.coe_injective
        (NumberField.mixedEmbedding_injective K (congrArg Subtype.val h)))

/-- Every nonzero lattice point comes from a nonzero element in the ideal.
Use its principal ideal and the corresponding associate to recover both indices. -/
private theorem orbitPoint_range
    (y : NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) (hy : y.val ≠ 0) :
    y ∈ Set.range (orbitPoint (J := J)) := by
  obtain ⟨a, ha, he⟩ := (NumberField.mixedEmbedding.mem_idealLattice K _).mp y.property
  rw [FractionalIdeal.coe_mk0] at ha
  obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
  have hn : x ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at he
    exact hy he.symm
  obtain ⟨I, u, hu⟩ := orbit_surjective hx hn
  refine ⟨(I, u), Subtype.ext ?_⟩
  change NumberField.mixedEmbedding K (↑(u.val * orbitGenerator I) : K) = _
  rw [hu]
  exact he

/-- The mixed norm of a chosen generator is its absolute ideal norm.
This identifies the radial parameter of each term in a unit orbit. -/
private theorem norm_orbitGenerator (I : PrincipalMultiples J) :
    NumberField.mixedEmbedding.norm (NumberField.mixedEmbedding K (orbitGenerator I)) =
      I.val.val.absNorm := by
  rw [← span_orbitGenerator I, Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast,
    Int.cast_abs, Algebra.coe_norm_int, NumberField.mixedEmbedding.norm_eq_norm]

/-- A compactly supported weight vanishes outside finitely many points of
an ideal lattice. Its restriction is summable by discreteness and closedness. -/
private theorem summable_on_ideal {f : NumberField.mixedEmbedding.mixedSpace K → ℂ}
    (hf : HasCompactSupport f) :
    Summable
      (fun y : NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ↦ f y.val) := by
  let L := NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)
  have hL : IsClosed (L : Set (NumberField.mixedEmbedding.mixedSpace K)) := by
    rw [← Submodule.coe_toAddSubgroup]
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact AddSubgroup.isClosed_of_discreteTopology
  have hd : IsDiscrete (L : Set (NumberField.mixedEmbedding.mixedSpace K)) := by
    have : DiscreteTopology (L : Set (NumberField.mixedEmbedding.mixedSpace K)) :=
      inferInstanceAs (DiscreteTopology L)
    exact DiscreteTopology.isDiscrete
  have hfin :=
    ((show IsCompact (tsupport f) from hf).inter_right hL).finite (hd.mono Set.inter_subset_right)
  apply summable_of_hasFiniteSupport
  exact
    (hfin.preimage (Subtype.val_injective (p := fun x ↦ x ∈ L)).injOn).subset fun y hy ↦
      ⟨subset_closure hy, y.property⟩

/-- Unfold an ideal lattice sum at a nonzero dilation. If the sum of the
weight along each unit orbit is the radial weight w, every principal ideal
contributes exactly once. Compact support justifies regrouping the series. -/
public theorem principalSmoothing_eq_lattice {w : ℝ → ℂ}
    {f : NumberField.mixedEmbedding.mixedSpace K → ℂ} (hf : HasCompactSupport f) (hzero : f 0 = 0)
    (hu :
      ∀ y : NumberField.mixedEmbedding.mixedSpace K,
        NumberField.mixedEmbedding.norm y ≠ 0 →
          (∑' u : (NumberField.RingOfIntegers K)ˣ, f (u • y)) =
            w (NumberField.mixedEmbedding.norm y))
    {a : ℝ} (ha : 0 < a) :
    principalSmoothing J w (a ^ Module.finrank ℚ K) =
      ∑' y : NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J),
        f (a • y.val) := by
  let F := fun y : NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ↦
    f (a • y.val)
  have hF : Summable F :=
    summable_on_ideal (J := J) (hf.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne'))
  have hr : Function.support F ⊆ Set.range (orbitPoint (J := J)) := by
    intro y hy
    refine orbitPoint_range y fun h ↦ hy ?_
    unfold F
    rw [h, smul_zero, hzero]
  refine Eq.trans ?_ (orbitPoint_injective.tsum_eq hr)
  refine Eq.trans ?_ (hF.comp_injective orbitPoint_injective).tsum_prod.symm
  unfold principalSmoothing
  refine tsum_congr fun I ↦ ?_
  let y := a • NumberField.mixedEmbedding K (orbitGenerator I)
  have hn : NumberField.mixedEmbedding.norm y = I.val.val.absNorm * a ^ Module.finrank ℚ K := by
    rw [show y = _ from rfl, NumberField.mixedEmbedding.norm_smul, abs_of_pos ha,
      norm_orbitGenerator, mul_comm]
  have hp : 0 < NumberField.mixedEmbedding.norm y :=
    hn.symm ▸ mul_pos (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.val)) (pow_pos ha _)
  refine (congrArg w hn.symm).trans ((hu y hp.ne').symm.trans (tsum_congr fun u ↦ ?_))
  change f (u • y) = f (a • NumberField.mixedEmbedding K (↑(u.val * orbitGenerator I) : K))
  rw [← NumberField.mixedEmbedding.unit_smul_eq_iff_mul_eq.mpr rfl]
  unfold y
  rw [NumberField.mixedEmbedding.unitSMul_smul, NumberField.mixedEmbedding.unitSMul_smul,
    mul_smul_comm]

/-- The lattice unfolding at the inverse degree root of the reciprocal
scale matches the normalized counts required by the Mellin argument.
The degree is positive for every number field. -/
public theorem reciprocal_smoothing_eq {w : ℝ → ℂ} {f : NumberField.mixedEmbedding.mixedSpace K → ℂ}
    (hf : HasCompactSupport f) (hzero : f 0 = 0)
    (hu :
      ∀ y : NumberField.mixedEmbedding.mixedSpace K,
        NumberField.mixedEmbedding.norm y ≠ 0 →
          (∑' u : (NumberField.RingOfIntegers K)ˣ, f (u • y)) =
            w (NumberField.mixedEmbedding.norm y))
    {x : ℝ} (hx : 0 < x) :
    principalSmoothing J w (1 / x) =
      ∑' y : NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J),
        f (((1 / x) ^ (Module.finrank ℚ K : ℝ)⁻¹) • y.val) := by
  have h := one_div_pos.mpr hx
  rw [← principalSmoothing_eq_lattice hf hzero hu (Real.rpow_pos_of_pos h _),
    Real.rpow_inv_natCast_pow h.le (Module.finrank_pos.ne')]

end PseudoPrime.AnalyticNumberTheory.NumberField
