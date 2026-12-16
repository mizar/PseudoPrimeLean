/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.Analytic.Uniqueness
public import PseudoPrime.AnalyticNumberTheory.NumberField.ERH
public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindZetaContinuation
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected

/-! # Equivalent formulations of the extended Riemann hypothesis

The universal formulation does not assert existence. We separate that input from
the zero condition, including when the comparator ranges over larger universes.
The strip and comparator statements follow Rational and FormalConjectures respectively.
The ideal correspondence below generalizes the transport in FormalConjectures to
isomorphisms between two arbitrary universes.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

universe u

/-- Alpöge's statement is the project's ERH for all number fields in Type.
It requires an entire pole-removed continuation with every positive-real-part
zero on the critical line. This name identifies the first comparison endpoint. -/
abbrev AlpogeERH : Prop :=
  ExtendedRiemannHypothesis

/-- For every small number field there is an entire pole-removed continuation
nonzero at one whose zeros in the open strip lie on the critical line.
This is the intermediate formulation for the two comparisons. -/
def OAICriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧
        g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
        ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2

/-- A candidate for the comparator over K is holomorphic off one and agrees
with the Dedekind series on its convergence half-plane. Its value at one is free. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The comparator for K places the strip zeros of every candidate on the line.
Quantifying this proposition over K gives the third comparison endpoint. -/
def OAIERH (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- Alpöge's formulation is equivalent to the strip formulation. Restrict its
zeros in one direction and use nonvanishing on the closed right half-plane
in the other. At one the positive-real-part condition would force one to equal one half. -/
theorem alpoge_erh_iff_oai_criticalLine : AlpogeERH ↔ OAICriticalLine := by
  constructor
  · intro h K _ _
    obtain ⟨g, hg, he, hz⟩ := h K
    refine ⟨g, hg, ?_, he, fun s hs _ ↦ hz s hs⟩
    exact fun h1 ↦ one_half_lt_one.ne' (hz 1 zero_lt_one h1)
  · intro h K _ _
    obtain ⟨g, hg, _, he, hz⟩ := h K
    refine ⟨g, hg, he, fun s hs hzero ↦ hz s hs ?_ hzero⟩
    exact lt_of_not_ge fun hge ↦ dedekindZeta_continuation_ne_zero K hg he hge hzero

/-- A field isomorphism preserves the series by matching integral ideals
and their finite quotient cardinalities. This permits universe changes in both
directions of the comparison. -/
private theorem zeta_eq_of_equiv {K : Type*} {F : Type*} [Field K] [NumberField K] [Field F]
    [NumberField F] (e : K ≃+* F) : NumberField.dedekindZeta K = NumberField.dedekindZeta F := by
  let f := NumberField.RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact
    congrArg LSeries
      (funext fun n ↦ congrArg Nat.cast (Nat.card_congr (r.subtypeEquiv (fun I ↦ by rw [he]))))

/-- Dividing an entire continuation by the pole factor gives a comparator
candidate. The denominator is nonzero throughout the required domain. -/
private theorem quotient_is_zeta (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) :
    IsDedekindZeta K (fun s ↦ g s / (s - 1)) := by
  refine
    ⟨hg.differentiableOn.div (differentiable_id.sub_const 1).differentiableOn
        (fun _ h ↦ sub_ne_zero.mpr h),
      fun s hs ↦ ?_⟩
  have hn : s ≠ 1 := fun h ↦ hs.ne' (congrArg Complex.re h)
  change g s / (s - 1) = _
  rw [he s hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

/-- Two candidates for one field coincide off one. The identity theorem
propagates agreement near two through the connected punctured plane. -/
private theorem zeta_unique {K : Type*} [Field K] [NumberField K] {Z W : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z) (hW : IsDedekindZeta K W) : Set.EqOn Z W {1}ᶜ := by
  have hr : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex.symm ▸ Cardinal.one_lt_two
  refine
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hZ.1.analyticOnNhd isOpen_compl_singleton)
      (hW.1.analyticOnNhd isOpen_compl_singleton)
      (isConnected_compl_singleton_of_one_lt_rank hr (1 : ℂ)).isPreconnected (z₀ := 2)
      (fun h ↦ (one_lt_two : (1 : ℝ) < 2).ne' (congrArg Complex.re h)) ?_
  have ht : 1 < (2 : ℂ).re := (Complex.re_ofNat 2).symm ▸ one_lt_two
  exact
    (Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds ht)).mono fun z hz ↦
      (hZ.2 z hz).trans (hW.2 z hz).symm

/-- Transport the comparator across any isomorphism of number fields by
rewriting only the series equality, leaving the candidate unchanged. -/
private theorem comparator_of_equiv {K : Type*} {F : Type*} [Field K] [NumberField K] [Field F]
    [NumberField F] (e : K ≃+* F) (h : OAIERH F) : OAIERH K := by
  intro Z hZ
  exact h Z ⟨hZ.1, fun s hs ↦ (hZ.2 s hs).trans (congrFun (zeta_eq_of_equiv e) s)⟩

/-- For a small field, uniqueness identifies any candidate with the quotient
off one, so the strip condition transfers to every comparator candidate. -/
private theorem comparator_small (h : OAICriticalLine) (K : Type) [Field K] [NumberField K] :
    OAIERH K := by
  obtain ⟨g, hg, _, he, hz⟩ := h K
  intro Z hZ s h0 h1 hzero
  have hn : s ≠ 1 := fun e ↦ h1.ne (congrArg Complex.re e)
  have hq := zeta_unique (quotient_is_zeta K hg he) hZ hn
  exact hz s h0 h1 ((div_eq_zero_iff.mp (hq.trans hzero)).resolve_right (sub_ne_zero.mpr hn))

/-- Realize an arbitrary number field inside the complex numbers to obtain
the universe-polymorphic comparator from the small-field strip condition. -/
theorem oai_erh_of_criticalLine (h : OAICriticalLine) (K : Type*) [Field K] [NumberField K] :
    OAIERH K := by
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := i.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  exact comparator_of_equiv e (comparator_small h i.fieldRange)

/-- The comparator in any fixed universe implies the strip condition. Lift each
small field and apply the comparator to the quotient of its entire continuation. -/
theorem criticalLine_of_oai_erh (h : ∀ (K : Type u) [Field K] [NumberField K], OAIERH K) :
    OAICriticalLine := by
  intro K _ _
  let e : K ≃+* ULift.{u} K := ULift.ringEquiv.symm
  let := NumberField.of_ringEquiv K (ULift.{u} K) e
  obtain ⟨g, hg, he⟩ := hasDedekindContinuation K
  refine ⟨g, hg, continuation_one_ne_zero K hg he, he, fun s h0 h1 hz ↦ ?_⟩
  exact
    comparator_of_equiv e (h _) _ (quotient_is_zeta K hg he) s h0 h1
      (div_eq_zero_iff.mpr (Or.inl hz))

/-- The existential strip statement is exactly the conjunction of continuation
existence and the universal comparator. Project the witness for the forward direction. -/
theorem criticalLine_iff_exists_and_erh :
    OAICriticalLine ↔
      HasDedekindContinuation ∧ ∀ (K : Type u) [Field K] [NumberField K], OAIERH K := by
  refine ⟨fun h ↦ ⟨?_, oai_erh_of_criticalLine h⟩, fun h ↦ criticalLine_of_oai_erh h.2⟩
  intro K _ _
  obtain ⟨g, hg, _, he, _⟩ := h K
  exact ⟨g, hg, he⟩

/-- Alpöge's assertion splits into an analytic existence statement and the
universal strip condition by the preceding two equivalences. -/
theorem alpoge_iff_exists_and_erh :
    AlpogeERH ↔ HasDedekindContinuation ∧ ∀ (K : Type u) [Field K] [NumberField K], OAIERH K := by
  exact alpoge_erh_iff_oai_criticalLine.trans criticalLine_iff_exists_and_erh

/-- The strip statement and the comparator in any universe are equivalent.
Apply the comparator to the continuation constructed by lattice summation. -/
theorem oai_criticalLine_iff_erh :
    OAICriticalLine ↔ ∀ (K : Type u) [Field K] [NumberField K], OAIERH K := by
  exact ⟨oai_erh_of_criticalLine, criticalLine_of_oai_erh⟩

/-- For any universe, compare Alpöge's statement with the comparator by
composing the two conversions through the strip formulation. -/
theorem alpoge_erh_iff_erh : AlpogeERH ↔ ∀ (K : Type u) [Field K] [NumberField K], OAIERH K := by
  exact alpoge_erh_iff_oai_criticalLine.trans oai_criticalLine_iff_erh

end PseudoPrime.AnalyticNumberTheory.NumberField
