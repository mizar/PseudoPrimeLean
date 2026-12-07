/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntegerIntervalComputed
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-! # Outward-rounded powers of a real interval -/

@[expose] public section
namespace PseudoPrime.Analysis

/-- Compute the interval enclosures of powers zero through `N` at scale
`G`. Each rounded multiplication reuses the preceding enclosure. -/
def intervalPowerTable (G : ℤ) (I : IntegerInterval) (N : ℕ) : Array IntegerInterval :=
  ((List.replicate N ()).scanl (fun J _ ↦ roundedProduct G J I) ⟨G, G⟩).toArray

/-- At positive scale, each tabulated interval encloses its intended
power. The shared computation needs one interval multiplication per step. -/
theorem interval_power_table_contains {G : ℤ} {I : IntegerInterval} {x : ℝ} (hG : 0 < G)
    (hx : I.Contains G x) {n N : ℕ} (hn : n ≤ N) :
    ((intervalPowerTable G I N)[n]?.getD ⟨0, 0⟩).Contains G (x ^ n) := by
  have hGr : (G : ℝ) ≠ 0 := ((Int.cast_pos (R := ℝ)).mpr hG).ne'
  induction n with
  | zero =>
    simp only [intervalPowerTable, List.getElem?_toArray, List.getElem?_scanl_zero,
      Option.getD_some, pow_zero, IntegerInterval.Contains, div_self hGr, le_rfl, and_self]
  | succ n ih =>
    have hlt : n < N := Nat.lt_of_succ_le hn
    have hin : n < ((List.replicate N ()).scanl
        (fun J _ ↦ roundedProduct G J I) ⟨G, G⟩).length := by
      simpa only [List.length_scanl, List.length_replicate] using Nat.lt_succ_of_le hlt.le
    simp only [intervalPowerTable, List.getElem?_toArray, List.getElem?_succ_scanl,
      List.getElem?_replicate_of_lt hlt, List.getElem?_eq_getElem hin, Option.bind_some,
      Option.map_some, Option.getD_some, pow_succ] at ih ⊢
    exact roundedProduct_contains hG (ih hlt.le) hx

end PseudoPrime.Analysis
