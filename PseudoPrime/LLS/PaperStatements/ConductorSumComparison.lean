/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.ResidueSubgroup

/-! # Conductor-sensitive cutting-point and least-prime bounds

Retain the exact sum of primitive-conductor logarithms. The integral lower
bound and additive ambient allowances yield a least-prime estimate uniform
in subgroups and conductors, including conductors that remain bounded.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

open Classical in
/-- Sum the logarithms of the primitive conductors of the nonprincipal
annihilator characters of H. This is the exact conductor cost retained in
the subgroup kernel comparison, instead of the common ambient logarithm. -/
noncomputable def subgroupConductorLogSum {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) : ℝ :=
  ∑ χ ∈ Finset.univ.erase (1 : NumberTheory.subgroupAnnihilator H), Real.log χ.val.conductor

/-- Each primitive conductor divides the nonzero ambient level and is at
most that level. Sum logarithmic monotonicity over the nonprincipal
annihilator characters, whose number is the subgroup index minus one.
This bounds the conductor cost by the ambient logarithmic cost. -/
theorem subgroupConductorLogSum_le {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) :
    subgroupConductorLogSum H ≤ ((H.index : ℝ) - 1) * Real.log q := by
  classical
  have hb : ∀ χ : NumberTheory.subgroupAnnihilator H, Real.log χ.val.conductor ≤ Real.log q := by
    intro χ
    have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.val.conductor_dvd_level
    exact
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero χ.val.conductor_ne_zero)
        (by exact_mod_cast hd)
  have hs :=
    Finset.sum_le_sum
      (fun χ (_ : χ ∈ Finset.univ.erase (1 : NumberTheory.subgroupAnnihilator H)) ↦ hb χ)
  have hcard :
    ((Finset.univ.erase (1 : NumberTheory.subgroupAnnihilator H)).card : ℝ) =
      (H.index : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))),
      Nat.cast_one, NumberTheory.card_subgroupAnnihilator]
  simpa only [subgroupConductorLogSum, Finset.sum_const, nsmul_eq_mul, hcard] using hs

end PseudoPrime.LLS.PaperStatements
