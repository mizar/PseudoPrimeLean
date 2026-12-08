/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Conductors of quadratic characters at powers of two -/

namespace PseudoPrime.NumberTheory

/-- Reduction of units from level `2^(k+3)` to level eight has kernel of
order `2^k`, by surjectivity and the totient formula. -/
private theorem card_units_ker_eight (k : ℕ) [NeZero (2 ^ (k + 3))] (hd : 8 ∣ 2 ^ (k + 3)) :
    Nat.card (ZMod.unitsMap hd).ker = 2 ^ k := by
  have cardUnits (n : ℕ) [NeZero n] : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hc := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)
  rw [cardUnits, cardUnits, Nat.totient_prime_pow_succ Nat.prime_two (k + 2),
    show Nat.totient 8 = 4 by decide, show (2 : ℕ) - 1 = 1 by decide, mul_one] at hc
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) (hc.trans (pow_add 2 k 2))

/-- The square of the unit represented by five generates the reduction
kernel. It lies in the kernel and has order equal to its cardinality. -/
private theorem five_sq_generates_ker (k : ℕ) [NeZero (2 ^ (k + 3))] (hd : 8 ∣ 2 ^ (k + 3)) :
    let five := ZMod.unitOfCoprime 5 ((show Nat.Coprime 5 2 by decide).pow_right (k + 3))
    Subgroup.zpowers (five ^ 2) = (ZMod.unitsMap hd).ker := by
  dsimp only
  let five := ZMod.unitOfCoprime 5 ((show Nat.Coprime 5 2 by decide).pow_right (k + 3))
  have hm : five ^ 2 ∈ (ZMod.unitsMap hd).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [map_pow, Units.val_pow_eq_pow_val, Units.val_one, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast hd]
    decide
  have ho : orderOf five = 2 ^ (k + 1) := by
    rw [← orderOf_injective (Units.coeHom _) Units.val_injective, Units.coeHom_apply,
      ZMod.coe_unitOfCoprime]
    exact ZMod.orderOf_five (k + 1)
  have hs : orderOf (five ^ 2) = 2 ^ k := by
    rw [orderOf_pow' _ (by decide : 2 ≠ 0), ho,
      Nat.gcd_eq_right_iff_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero k)), pow_succ,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
  rw [Nat.card_zpowers, hs, card_units_ker_eight k hd]

/-- A quadratic character of level `2^(k+3)` factors through level eight.
Its associated unit homomorphism is trivial on the kernel generator,
which is a square. -/
public theorem quadratic_factors_eight {k : ℕ} {χ : DirichletCharacter ℂ (2 ^ (k + 3))}
    (hχ : χ.IsQuadratic) : χ.FactorsThrough 8 := by
  let : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ (by decide : 2 ≠ 0)⟩
  have hd : 8 ∣ 2 ^ (k + 3) := pow_dvd_pow 2 (Nat.le_add_left 3 k)
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
  rw [← five_sq_generates_ker k hd]
  apply Subgroup.zpowers_le.mpr
  apply MonoidHom.mem_ker.mpr
  rw [map_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one, ← MulChar.pow_apply_coe,
    hχ.sq_eq_one, MulChar.one_apply_coe]

/-- The conductor of a quadratic character of level `2^k` is at most eight.
At levels below eight this follows from divisibility, and at larger levels
it follows from descent to level eight. -/
public theorem quadratic_conductor_two_pow {k : ℕ} {χ : DirichletCharacter ℂ (2 ^ k)}
    (hχ : χ.IsQuadratic) : χ.conductor ≤ 8 := by
  let : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide : 2 ≠ 0)⟩
  by_cases hk : k ≤ 3
  · exact
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) χ.conductor_dvd_level).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_of_lt (lt_of_not_ge hk))
  have he : k = r + 3 := hr.trans (Nat.add_comm 3 r)
  clear hr
  subst k
  have h8 := quadratic_factors_eight (k := r) hχ
  exact
    Nat.le_of_dvd (by decide)
      ((DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ h8.dvd).mp h8)

/-- A primitive quadratic character of level greater than eight has an odd
prime divisor of its conductor. Otherwise the level is a power of two, so
descent to at most level eight contradicts primitivity. -/
public theorem quadratic_primitive_odd_prime {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) (hp : χ.IsPrimitive) (hq : 8 < q) : ∃ j, j.Prime ∧ j ≠ 2 ∧ j ∣ q := by
  by_contra h
  have he : q = 2 ^ q.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.ne_of_gt ((by decide : 0 < 8).trans hq))
      (fun hn hd ↦ Classical.byContradiction fun hne ↦ h ⟨_, hn, hne, hd⟩)
  generalize q.primeFactorsList.length = k at he
  subst q
  exact (not_lt_of_ge (hp ▸ quadratic_conductor_two_pow (k := k) hχ)) hq

end PseudoPrime.NumberTheory
