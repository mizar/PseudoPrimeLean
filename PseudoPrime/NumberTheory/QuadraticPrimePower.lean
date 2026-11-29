/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Quadratic characters of odd prime-power level -/

namespace PseudoPrime.NumberTheory

/-- Reduction of units from level `p^(k+1)` to prime level `p` has kernel
of order `p^k`, by surjectivity and the prime-power totient formula. -/
private theorem card_prime_power_kernel {p k : ℕ} (hp : p.Prime) [NeZero p] [NeZero (p ^ (k + 1))]
    (h : p ∣ p ^ (k + 1)) : Nat.card (ZMod.unitsMap h).ker = p ^ k := by
  have cardUnits (n : ℕ) [NeZero n] : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hc := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective h)
  rw [cardUnits, cardUnits, Nat.totient_prime hp, Nat.totient_prime_pow_succ hp] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hc

/-- At odd prime-power level, every quadratic character factors through the
prime level. The reduction kernel has odd order, so its image under a
quadratic character is trivial. This includes the principal character. -/
public theorem quadratic_factors_prime {p k : ℕ} {χ : DirichletCharacter ℂ (p ^ (k + 1))}
    (hp : p.Prime) (ho : Odd p) (hχ : χ.IsQuadratic) : χ.FactorsThrough p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
  intro x hx
  have hc := Subgroup.orderOf_dvd_natCard (ZMod.unitsMap hd).ker hx
  rw [card_prime_power_kernel hp hd] at hc
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hc
  have hs : (χ.toUnitHom x) ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
    rw [← MulChar.pow_apply_coe, hχ.sq_eq_one, MulChar.one_apply_coe]
  have hm := congrArg χ.toUnitHom hpow
  rw [map_pow, map_one] at hm
  obtain ⟨j, hj⟩ := ho.pow (n := k)
  rw [hj, pow_succ, pow_mul, hs, one_pow, one_mul] at hm
  exact MonoidHom.mem_ker.mpr hm

/-- A nonprincipal quadratic character of level `p^(k+1)` has conductor
exactly `p` when `p` is an odd prime. The descent excludes larger conductors
and nonprincipality excludes conductor one. -/
public theorem quadratic_conductor_prime {p k : ℕ} {χ : DirichletCharacter ℂ (p ^ (k + 1))}
    (hp : p.Prime) (ho : Odd p) (hχ : χ.IsQuadratic) (hn : χ ≠ 1) : χ.conductor = p := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hf := quadratic_factors_prime hp ho hχ
  have hd := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hf.dvd).mp hf
  exact
    ((Nat.dvd_prime hp).mp hd).resolve_left
      (fun h ↦ hn (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))

end PseudoPrime.NumberTheory
