/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePrefixConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Lower bounds on the selected spline refinements -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate a cell gain using the supplied Bernstein controls and the rational weight. -/
private def cubicGainAt (controls : ℕ → ℤ × ℤ × ℤ × ℤ) (j : ℕ) : ℚ :=
  let (a, b, c, d) := controls j
  splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 *
    ((((List.range 128).map (fun i : ℕ ↦ cubicRefinementNumerator a b c d i)).sum : ℚ) /
      (3 * 128 ^ 3))

/-- Correct controls give the same value as the formal cell gain. -/
private theorem cubic_gain_eq {controls : ℕ → ℤ × ℤ × ℤ × ℤ} {j : ℕ}
    (h : controls j = refinedPrefixControls 66560 j) :
    cubicGainAt controls j = refinedCellGain j := by
  unfold cubicGainAt refinedCellGain
  rw [h]

/-- Compare candidate integer gains to the computed gains of the listed cells. -/
private def gainCheck (controls : ℕ → ℤ × ℤ × ℤ × ℤ) (rows : List (ℕ × ℤ)) : Bool :=
  rows.all fun row ↦ decide ((row.2 : ℚ) ≤ cubicGainAt controls row.1)

/-- A pointwise bound on a finite list implies the same comparison of its sums. -/
private theorem sum_map_le {α : Type} (f g : α → ℚ) (rows : List α) (h : ∀ r ∈ rows, f r ≤ g r) :
    (rows.map f).sum ≤ (rows.map g).sum := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil, le_rfl]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h r List.mem_cons_self) (ih fun s hs ↦ h s (List.mem_cons_of_mem _ hs))

/-- Cast an integer sum to rationals before taking a pointwise lower bound. -/
private theorem sum_int_cast {α : Type} (f : α → ℤ) (rows : List α) :
    ((rows.map f).sum : ℚ) = (rows.map (fun r ↦ (f r : ℚ))).sum := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero]
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]

/-- A successful row-wise check gives a lower bound for the sum of computed gains. -/
private theorem gain_check_sound {controls : ℕ → ℤ × ℤ × ℤ × ℤ} {rows : List (ℕ × ℤ)}
    (hc : gainCheck controls rows = true) :
    (((rows.map Prod.snd).sum : ℤ) : ℚ) ≤ (rows.map fun row ↦ cubicGainAt controls row.1).sum := by
  rw [sum_int_cast]
  apply sum_map_le
  intro row hrow
  exact of_decide_eq_true (List.all_eq_true.mp hc row hrow)

/-- The total contribution of a slice of the selected refinement cells
before dividing by the common grid and control scales. -/
def refinedGainChunk (start count : ℕ) : ℚ :=
  (((refinedGainCells.drop start).take count).map refinedCellGain).sum

/-- Check that the row indices give exactly one slice of the refinement cells
and that the proposed integer lower bounds hold for that slice. -/
def refinedGainChunkCheck (controls : ℕ → ℤ × ℤ × ℤ × ℤ) (start : ℕ) (rows : List (ℕ × ℤ)) : Bool :=
  decide (rows.map Prod.fst = (refinedGainCells.drop start).take rows.length) &&
    (rows.all (fun r ↦ decide (3 ≤ r.1 ∧ r.1 < 66560)) && gainCheck controls rows)

/-- A verified slice bounds below the corresponding chunk of the formal gain. -/
theorem refined_gain_chunk_sound {controls : ℕ → ℤ × ℤ × ℤ × ℤ} {start : ℕ} {rows : List (ℕ × ℤ)}
    (hcontrols : ∀ j : ℕ, 3 ≤ j → j < 66560 → controls j = refinedPrefixControls 66560 j)
    (h : refinedGainChunkCheck controls start rows = true) :
    (((rows.map Prod.snd).sum : ℤ) : ℚ) ≤ refinedGainChunk start rows.length := by
  have h' :
    (decide (rows.map Prod.fst = (refinedGainCells.drop start).take rows.length) &&
        (rows.all (fun r ↦ decide (3 ≤ r.1 ∧ r.1 < 66560)) && gainCheck controls rows)) =
      true :=
    h
  obtain ⟨hr, hh⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨hx, hc⟩ := Bool.and_eq_true_iff.mp hh
  have hrow :
    (rows.map fun row ↦ cubicGainAt controls row.1) =
      ((refinedGainCells.drop start).take rows.length).map refinedCellGain := by
    have hr' : rows.map Prod.fst = (refinedGainCells.drop start).take rows.length :=
      of_decide_eq_true hr
    rw [← hr', List.map_map]
    apply List.map_congr_left
    intro r hr
    have hb : 3 ≤ r.1 ∧ r.1 < 66560 := of_decide_eq_true (List.all_eq_true.mp hx r hr)
    exact cubic_gain_eq (hcontrols r.1 hb.1 hb.2)
  exact (gain_check_sound hc).trans_eq (congrArg List.sum hrow)

/-- A certified input prefix supplies the controls needed for each verified gain. -/
theorem refined_gain_chunk_of_prefix {word start : ℕ} {rows : List (ℕ × ℤ)}
    (hword : refinedBinaryInput % (2 ^ 128) ^ 66560 = word)
    (h : refinedGainChunkCheck (refinedControlsFromPrefix word) start rows = true) :
    (((rows.map Prod.snd).sum : ℤ) : ℚ) ≤ refinedGainChunk start rows.length := by
  apply refined_gain_chunk_sound _ h
  intro j h₃ hj
  exact
    (refined_prefix_controls_of_residue hword h₃ hj (by decide)).trans
      (refined_prefix_controls_eq hj (by decide)).symm

/-- The sum over a chunk splits at an arbitrary index offset. -/
theorem refined_gain_chunk_add (start m n : ℕ) :
    refinedGainChunk start (m + n) = refinedGainChunk start m + refinedGainChunk (start + m) n := by
  simp only [refinedGainChunk, List.take_add, List.drop_drop, List.map_append, List.sum_append]

/-- The full selected gain is the sum of its 32 contributions divided by the common scale. -/
theorem refined_spline_mass_gain_eq_chunk :
    refinedSplineMassGain =
      refinedGainChunk 0 32 / (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℚ) ^ 2)) := by
  have hlen : refinedGainCells.length ≤ 32 := by decide +kernel
  simp only [refinedSplineMassGain, refinedGainChunk, List.drop_zero, List.take_of_length_le hlen]

end PseudoPrime.PrimeTestBounds.MillerRabin
