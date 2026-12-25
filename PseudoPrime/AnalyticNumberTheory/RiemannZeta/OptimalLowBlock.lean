/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBand
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMixedBand
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpChecks
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpChecks
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters
import Mathlib.Tactic.Eval

/-! # One transform block for the low triangular estimate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option Elab.async false

meta section

/-- Choose the nearest transform bin for a center r at spacing 1/496.
The frequency, including the reduction modulo 4096, is checked with its residual. -/
private def lowFrequency (r : ℚ) : Fin 4096 :=
  Fin.ofNat 4096 ⌊2048 * r / (496 * chirpPi) + 1 / 2⌋₊

/-- Encode x in one biased 88-bit field at the binary scale used for chirp records.
Only values that pass the rational checks are used in the transform. -/
private def lowField (x : ℚ) : ℕ :=
  (⌊x * 2 ^ 80 + 1 / 2⌋ + 32 * 2 ^ 80).toNat

/-- Propose a frequency and five fields for the ordinate r at origin 69/5.
The initial pair uses the midpoint of the block and includes the quadratic phase. -/
private def lowRecord (r : ℚ) : ℕ :=
  let f := lowFrequency r
  let v := startingAngle r (69 / 5) (1 / 496) f
  let x := startingPair r (shortExp (phaseIndexShort v))
  let y := shortExp (phaseIndexShort (r * (4096 / 496)))
  let d := 2048 * r / 496 - chirpPi * f.val
  let words := [x.1, x.2, y.1, y.2, d].foldr (fun u t => lowField u + (t <<< 88)) 0
  f.val + (words <<< 16)

/-- For row j, encode the number of columns below the row and the 32 bin counts.
The scan checks all indices and their frequencies after unpacking these fields. -/
private def lowRow (fs : List ℕ) (j : ℕ) : ℕ :=
  let first := fs.countP fun x => Nat.blt x (32 * j)
  let bins := (List.range 32).foldr (fun k t => fs.count (32 * j + k) + (t <<< 4)) 0
  first + (bins <<< 16)

end

/-- Store the 480 proposed records in increasing order of the rational centers.
Combine short pages before reading the individual 456-bit records. -/
private def lowWord : ℕ :=
  joinPages
    (eval%
      wordPages
        ((List.finRange 480).foldr (fun i w => lowRecord (optimalCenter i.val) + (w <<< 456)) 0))

/-- Read record i from the proposed low block to check its seed and position. -/
private def lowData (i : Fin 480) : ℕ :=
  Nat.land (Nat.shiftRight lowWord (Nat.mul 456 i.val)) (2 ^ 456 - 1)

/-- The first 1056 frequency bins form 33 rows. The scan also verifies that
the 3040 padded bins complete the length of the transform. -/
private def lowPlan : BinPlan 480 :=
  binPlan 480 3040
    (eval%
      let fs := (List.finRange 480).map fun i => (lowFrequency (optimalCenter i.val)).val
      (List.range 33).map (lowRow fs))

/-- Check one seed with the same rational tests as on the five larger intervals. -/
private def lowTest : ℕ → Bool :=
  startTest (fun i ↦ optimalCenter i.val) (69 / 5) (1 / 496) lowData

/-- Every column agrees with its rational phase, rotation and residual.
The fixed-point tests are applied once to all 480 centers. -/
private theorem low_seeds : (List.range 480).all lowTest = true := by
  decide +kernel

/-- Each row has 32 bins. The complete scan visits all 480 indices once in order. -/
private theorem low_layout : lowPlan.check lowData = true := by
  decide +kernel

/-- Check all 4096 outputs of the block using the certified pair of kernel words.
No later rotation or boundary state is needed for this interval. -/
private theorem low_initial :
    binaryRecordCheck readInitial
        (recordRows lowPlan.rows fun i ↦ firstRecord (startColumn (lowData i))) lowPlan.padding
        21000 882 =
      true := by
  rw [← fixed_record_eq]
  decide +kernel

/-- At origin 69/5 the 480 zero boxes and the checked columns give a chirp band
with one block of spacing 1/496. Read the seeds from the full finite check. -/
private theorem low_chirp : ChirpBand 480 1 496 21000 882 13.8 3.677 426000 := by
  have he : PhasePrefix lowTest 480 := fun i hi ↦
    List.all_eq_true.mp low_seeds i (List.mem_range.mpr hi)
  have hs :=
    start_checks_of_prefix (r := fun i : Fin 480 ↦ optimalCenter i.val) (a := 69 / 5) (h := 1 / 496)
      (data := lowData) he
  have hr : RotationState.Starts ⟨rollingRows lowData lowPlan 0⟩ lowData lowPlan := rfl
  have hh :=
    power_band_of_checks (x := fun i : Fin 480 ↦ optimalCenter i.val) (u := 69 / 5) (r := 496) (K :=
      1) (G := 21000) (t := 882) (count := 0) (by decide) (by decide) rfl phase_boxes_last hs
      low_layout low_initial hr power_tail_zero
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hh ⊢
  exact hh

/-- There are 480 ordered positive critical zeros with mass at least 3.677 and
phase at most 1.10 throughout [13.8, 22.05]. Interpolate through sample 4092
and transfer the result across the certified boxes for the low triangular estimate. -/
theorem low_triangle_band : ∃ g : Fin 480 → ℝ, BandData g 13.8 22.05 3.677 1.10 426000 := by
  exact
    band_of_chirp low_chirp (by decide) (by decide) (by norm_num only [Nat.cast_ofNat]) 4092
      (by decide) (by norm_num only) (by decide) (by norm_num only)
      (by norm_num only [Nat.cast_ofNat]) (by norm_num only [Nat.cast_ofNat])

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
