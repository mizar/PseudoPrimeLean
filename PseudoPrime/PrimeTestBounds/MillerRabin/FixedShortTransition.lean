/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientRefinement
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltTriple
import all PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientRefinement
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStair679
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8

/-! # FixedShort witnesses from the quarter bound to the uniform range -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational comparison at the left endpoint of a compressed cell extends
the cumulative witness bound up to the certified right endpoint. -/
private theorem compressed_step {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (i : Fin 166) (a b : ℚ)
    (ha : 0 < a) (hb : b ≤ mrCompressedEndpoint i)
    (h :
      Analysis.rationalLogIntervalCheck (1 + a / (5569 / 1000)) 7 16 0
          ((2713 / 10000 - mrCompressedCoefficient i) * a / (361 / 125)) =
        true)
    (hl : (a : ℝ) ≤ Real.log n) (hu : Real.log n ≤ (b : ℝ)) :
    HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  have hw := mr_compressed_prefix i hn ho hc hg (hu.trans (Rat.cast_le.mpr hb))
  exact hw.fixedShort ((fixedShortCoeff_from ha hl 7 h).trans (le_max_right _ _))

/-- The corrected coefficient dominates one quarter from log height
645.606 onward. This permits a separate treatment of uniform triples. -/
theorem quarter_le_fixedShort {L : ℝ} (h : 645.606 ≤ L) : 1 / 4 ≤ fixedShortCoeff L := by
  have ha : (((322803 / 500 : ℚ) : ℝ)) ≤ L := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    linarith only [h]
  have hc := fixedShortCoeff_from (c := 1 / 4) (by decide +kernel) ha 7 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc

/-- Under GRH all odd nonuniform composites above log height 645.606 have
the requested witness, by the quarter bound and coefficient monotonicity. -/
theorem fixedShort_nonuniform {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hu : ¬UniformKorseltTriple n)
    (hl : 645.606 ≤ Real.log n) : HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  exact
    (quarter_nonuniform_witness hn ho hc hu hg).fixedShort
      ((quarter_le_fixedShort hl).trans (le_max_right _ _))

/-- Under GRH, the quarter bound followed by nine compressed prefix bounds
covers the entire closed interval from log height 645.606 through 727.75.
Each row uses its own coefficient at the left endpoint and includes the right one. -/
theorem fixedShort_transition {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hl : 645.606 ≤ Real.log n)
    (hu : Real.log n ≤ 727.75) : HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  rcases le_total (Real.log n) 679.09025 with h | h
  · exact
      (quarter_witness_to67909025 hn ho hc hg h).fixedShort
        ((quarter_le_fixedShort hl).trans (le_max_right _ _))
  rcases le_total (Real.log n) (2747 / 4) with h0 | h0
  · refine
        compressed_step hn ho hc hg 40 (2716361 / 4000) (2747 / 4) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h, h0]
  rcases le_total (Real.log n) (2775 / 4) with h1 | h1
  · refine
        compressed_step hn ho hc hg 51 (2747 / 4) (2775 / 4) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h0, h1]
  rcases le_total (Real.log n) (2799 / 4) with h2 | h2
  · refine
        compressed_step hn ho hc hg 55 (2775 / 4) (2799 / 4) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h1, h2]
  rcases le_total (Real.log n) (2823 / 4) with h3 | h3
  · refine
        compressed_step hn ho hc hg 58 (2799 / 4) (2823 / 4) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h2, h3]
  rcases le_total (Real.log n) (2839 / 4) with h4 | h4
  · refine
        compressed_step hn ho hc hg 59 (2823 / 4) (2839 / 4) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h3, h4]
  rcases le_total (Real.log n) (2855 / 4) with h5 | h5
  · refine
        compressed_step hn ho hc hg 61 (2839 / 4) (2855 / 4) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h4, h5]
  rcases le_total (Real.log n) (2879 / 4) with h6 | h6
  · refine
        compressed_step hn ho hc hg 63 (2855 / 4) (2879 / 4) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h5, h6]
  rcases le_total (Real.log n) (2895 / 4) with h7 | h7
  · refine
        compressed_step hn ho hc hg 64 (2879 / 4) (2895 / 4) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) ?_ ?_ <;>
      norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
      linarith only [h6, h7]
  refine
      compressed_step hn ho hc hg 65 (2895 / 4) (2911 / 4) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) ?_ ?_ <;>
    norm_num only [Rat.cast_div, Rat.cast_ofNat] <;>
    linarith only [h7, hu]

end PseudoPrime.PrimeTestBounds.MillerRabin
