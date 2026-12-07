/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentCells
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentPoly
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.ExtendedSieve
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Scan

/-! # Rounded prime mass of the quarter staircase by logarithmic cell -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem quarter_ticks_580 :
    (∑ k ∈ Finset.Ico 580 590, quarterCellUpperTicks k) = 31013886505302 := by
  decide +kernel

private theorem quarter_ticks_590 :
    (∑ k ∈ Finset.Ico 590 598, quarterCellUpperTicks k) = 24026252421120 := by
  decide +kernel

private theorem quarter_ticks_598 :
    (∑ k ∈ Finset.Ico 598 605, quarterCellUpperTicks k) = 19075895377645 := by
  decide +kernel

private theorem quarter_ticks_605 :
    (∑ k ∈ Finset.Ico 605 611, quarterCellUpperTicks k) = 15012547958478 := by
  decide +kernel

private theorem quarter_ticks_611 :
    (∑ k ∈ Finset.Ico 611 617, quarterCellUpperTicks k) = 13635058316052 := by
  decide +kernel

private theorem quarter_ticks_617 :
    (∑ k ∈ Finset.Ico 617 622, quarterCellUpperTicks k) = 10187265797437 := by
  decide +kernel

private theorem quarter_ticks_622 :
    (∑ k ∈ Finset.Ico 622 626, quarterCellUpperTicks k) = 7385615061730 := by
  decide +kernel

private theorem quarter_ticks_626 :
    (∑ k ∈ Finset.Ico 626 630, quarterCellUpperTicks k) = 6647464887521 := by
  decide +kernel

private theorem quarter_ticks_630 :
    (∑ k ∈ Finset.Ico 630 634, quarterCellUpperTicks k) = 6105682818693 := by
  decide +kernel

private theorem quarter_ticks_634 :
    (∑ k ∈ Finset.Ico 634 637, quarterCellUpperTicks k) = 4107558560139 := by
  decide +kernel

private theorem quarter_ticks_637 :
    (∑ k ∈ Finset.Ico 637 640, quarterCellUpperTicks k) = 3718407379098 := by
  decide +kernel

private theorem quarter_ticks_640 :
    (∑ k ∈ Finset.Ico 640 643, quarterCellUpperTicks k) = 3341291028199 := by
  decide +kernel

private theorem quarter_ticks_643 :
    (∑ k ∈ Finset.Ico 643 646, quarterCellUpperTicks k) = 2997208860403 := by
  decide +kernel

private theorem quarter_ticks_646 :
    (∑ k ∈ Finset.Ico 646 649, quarterCellUpperTicks k) = 2712267162922 := by
  decide +kernel

private theorem quarter_ticks_649 :
    (∑ k ∈ Finset.Ico 649 651, quarterCellUpperTicks k) = 1618422899961 := by
  decide +kernel

private theorem quarter_ticks_651 :
    (∑ k ∈ Finset.Ico 651 653, quarterCellUpperTicks k) = 1440758062020 := by
  decide +kernel

private theorem quarter_ticks_653 :
    (∑ k ∈ Finset.Ico 653 655, quarterCellUpperTicks k) = 1352566460858 := by
  decide +kernel

private theorem quarter_ticks_655 :
    (∑ k ∈ Finset.Ico 655 657, quarterCellUpperTicks k) = 1212524603845 := by
  decide +kernel

private theorem quarter_ticks_657 :
    (∑ k ∈ Finset.Ico 657 659, quarterCellUpperTicks k) = 1103913052568 := by
  decide +kernel

private theorem quarter_ticks_659 :
    (∑ k ∈ Finset.Ico 659 661, quarterCellUpperTicks k) = 968512156487 := by
  decide +kernel

private theorem quarter_ticks_661 :
    (∑ k ∈ Finset.Ico 661 663, quarterCellUpperTicks k) = 863463516200 := by
  decide +kernel

private theorem quarter_ticks_663 :
    (∑ k ∈ Finset.Ico 663 665, quarterCellUpperTicks k) = 770492756312 := by
  decide +kernel

private theorem quarter_ticks_665 :
    (∑ k ∈ Finset.Ico 665 667, quarterCellUpperTicks k) = 671779176289 := by
  decide +kernel

private theorem quarter_ticks_667 :
    (∑ k ∈ Finset.Ico 667 669, quarterCellUpperTicks k) = 567725198534 := by
  decide +kernel

private theorem quarter_ticks_669 :
    (∑ k ∈ Finset.Ico 669 670, quarterCellUpperTicks k) = 258359998593 := by
  decide +kernel

/-- The exact rounded tick sum over the checked cells from 580 to 669. -/
public theorem quarter_moment_ticks_low :
    (∑ k ∈ Finset.Ico 580 670, quarterCellUpperTicks k) = 160794920016406 := by
  have h1_1 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_580 quarter_ticks_590
  have h1_2 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_598 quarter_ticks_605
  have h1_3 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_611 quarter_ticks_617
  have h1_4 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_622 quarter_ticks_626
  have h1_5 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_630 quarter_ticks_634
  have h1_6 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_637 quarter_ticks_640
  have h1_7 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_643 quarter_ticks_646
  have h1_8 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_649 quarter_ticks_651
  have h1_9 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_653 quarter_ticks_655
  have h1_10 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_657 quarter_ticks_659
  have h1_11 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_661 quarter_ticks_663
  have h1_12 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_665 quarter_ticks_667
  have h2_1 := quarter_moment_ticks_join (by decide) (by decide) h1_1 h1_2
  have h2_2 := quarter_moment_ticks_join (by decide) (by decide) h1_3 h1_4
  have h2_3 := quarter_moment_ticks_join (by decide) (by decide) h1_5 h1_6
  have h2_4 := quarter_moment_ticks_join (by decide) (by decide) h1_7 h1_8
  have h2_5 := quarter_moment_ticks_join (by decide) (by decide) h1_9 h1_10
  have h2_6 := quarter_moment_ticks_join (by decide) (by decide) h1_11 h1_12
  have h3_1 := quarter_moment_ticks_join (by decide) (by decide) h2_1 h2_2
  have h3_2 := quarter_moment_ticks_join (by decide) (by decide) h2_3 h2_4
  have h3_3 := quarter_moment_ticks_join (by decide) (by decide) h2_5 h2_6
  have h4_1 := quarter_moment_ticks_join (by decide) (by decide) h3_1 h3_2
  have h4_2 := quarter_moment_ticks_join (by decide) (by decide) h3_3 quarter_ticks_669
  exact quarter_moment_ticks_join (by decide) (by decide) h4_1 h4_2

end PseudoPrime.PrimeTestBounds.MillerRabin
