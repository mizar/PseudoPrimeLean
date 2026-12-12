/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-! # Dedekind zeta for the rational field -/

public section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- Transport along the integer ring isomorphism preserves the absolute norm because it induces
a bijection of the quotient rings. This identifies the norm fibers for the rational field. -/
private theorem absNorm_rat_map (I : Ideal (NumberField.RingOfIntegers ℚ)) :
    (I.map Rat.ringOfIntegersEquiv.toRingHom).absNorm = I.absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I _ Rat.ringOfIntegersEquiv rfl).toEquiv.symm

/-- An ideal of the rational ring of integers is determined by its absolute norm.
Transport it to an ideal of the integers and use its nonnegative generator. -/
private theorem rat_ideal_absNorm_injective :
    Function.Injective (Ideal.absNorm : Ideal (NumberField.RingOfIntegers ℚ) → ℕ) := by
  intro I J h
  apply Rat.ringOfIntegersEquiv.idealComapOrderIso.symm.injective
  rw [RingEquiv.idealComapOrderIso_symm_apply, RingEquiv.idealComapOrderIso_symm_apply]
  change I.map Rat.ringOfIntegersEquiv.toRingHom = J.map Rat.ringOfIntegersEquiv.toRingHom
  rw [← Int.ideal_span_absNorm_eq_self (I.map Rat.ringOfIntegersEquiv.toRingHom), ←
    Int.ideal_span_absNorm_eq_self (J.map Rat.ringOfIntegersEquiv.toRingHom), absNorm_rat_map,
    absNorm_rat_map, h]

/-- There is exactly one ideal of each absolute norm in the rational ring of integers.
The span of the corresponding natural number supplies an inhabitant. -/
private theorem card_rat_ideals (n : ℕ) :
    Nat.card { I : Ideal (NumberField.RingOfIntegers ℚ) // I.absNorm = n } = 1 := by
  let _ : Subsingleton { I : Ideal (NumberField.RingOfIntegers ℚ) // I.absNorm = n } :=
    ⟨fun I J ↦ Subtype.ext (rat_ideal_absNorm_injective (I.property.trans J.property.symm))⟩
  refine Nat.card_of_subsingleton ⟨Ideal.span {(n : NumberField.RingOfIntegers ℚ)}, ?_⟩
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- The Dedekind zeta series of the rational field is Riemann zeta on `1 < s.re`.
Each coefficient counts a single ideal, so the series has constant coefficients one. -/
theorem rat_dedekindZeta_eq {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [NumberField.dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  congr 1
  funext n
  rw [card_rat_ideals, Nat.cast_one, Pi.one_apply]

end PseudoPrime.AnalyticNumberTheory.NumberField
