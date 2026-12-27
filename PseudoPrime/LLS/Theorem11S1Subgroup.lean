/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.MulChar.Duality
public import PseudoPrime.LLS.Statement

/-!
# Pulling characters back from a quotient of the unit group

A character on the quotient of `(ZMod q)ˣ` by a subgroup `H` pulls back to a Dirichlet character
that is trivial on `H`. Surjectivity of the quotient map preserves nontriviality.
-/

@[expose] public section

namespace PseudoPrime.LLS

variable {q : ℕ} [NeZero q]

/--
The Dirichlet character of level `q` obtained by pulling a character of the quotient group
`(ZMod q)ˣ ⧸ H` back along the quotient map.

The subgroup bound uses `pullbackCharacter_eq_one_of_mem` and
`pullbackCharacter_ne_one_of_ne_one` to pass from a quotient character to a witness.
-/
noncomputable def pullbackCharacter {H : Subgroup (ZMod q)ˣ} (χ' : MulChar ((ZMod q)ˣ ⧸ H) ℂ) :
    DirichletCharacter ℂ q :=
  have : H.Normal := H.normal_of_isMulCommutative
  MulChar.ofUnitHom
    (χ'.toUnitHom.comp
      ((toUnits : (ZMod q)ˣ ⧸ H ≃* ((ZMod q)ˣ ⧸ H)ˣ).toMonoidHom.comp (QuotientGroup.mk' H)))

omit [NeZero q] in
/-- The pullback character evaluates on a unit `u` as `χ'` evaluates on the image of `u`. -/
theorem pullbackCharacter_apply {H : Subgroup (ZMod q)ˣ} (χ' : MulChar ((ZMod q)ˣ ⧸ H) ℂ)
    (u : (ZMod q)ˣ) :
    have : H.Normal := H.normal_of_isMulCommutative
    pullbackCharacter χ' (u : ZMod q) = χ' (QuotientGroup.mk' H u) := by
  have : H.Normal := H.normal_of_isMulCommutative
  unfold pullbackCharacter
  rw [MulChar.ofUnitHom_coe]
  rfl

omit [NeZero q] in
/-- The pullback character in `pullbackCharacter` is trivial on `H`. -/
theorem pullbackCharacter_eq_one_of_mem {H : Subgroup (ZMod q)ˣ} (χ' : MulChar ((ZMod q)ˣ ⧸ H) ℂ)
    {h : (ZMod q)ˣ} (hh : h ∈ H) : pullbackCharacter χ' (h : ZMod q) = 1 := by
  have : H.Normal := H.normal_of_isMulCommutative
  rw [pullbackCharacter_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).mpr hh,
    map_one]

omit [NeZero q] in
/--
The pullback character in `pullbackCharacter` is not the trivial character, provided the
character `χ'` of the quotient is nontrivial at some point `x`.
-/
theorem pullbackCharacter_ne_one_of_ne_one {H : Subgroup (ZMod q)ˣ} (χ' : MulChar ((ZMod q)ˣ ⧸ H) ℂ)
    {x : (ZMod q)ˣ ⧸ H} (hx : χ' x ≠ 1) : pullbackCharacter χ' ≠ 1 := by
  have : H.Normal := H.normal_of_isMulCommutative
  intro hcontra
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective H x
  apply hx
  rw [← hu, ← pullbackCharacter_apply, hcontra]
  exact MulChar.one_apply_coe u

end PseudoPrime.LLS
