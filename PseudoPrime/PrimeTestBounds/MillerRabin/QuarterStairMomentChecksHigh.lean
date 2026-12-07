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

private theorem quarter_ticks_670 :
    (∑ k ∈ Finset.Ico 670 671, quarterCellUpperTicks k) = 239216427792 := by
  decide +kernel

private theorem quarter_ticks_671 :
    (∑ k ∈ Finset.Ico 671 672, quarterCellUpperTicks k) = 219227343195 := by
  decide +kernel

private theorem quarter_ticks_672 :
    (∑ k ∈ Finset.Ico 672 673, quarterCellUpperTicks k) = 201527679828 := by
  decide +kernel

private theorem quarter_ticks_673 :
    (∑ k ∈ Finset.Ico 673 674, quarterCellUpperTicks k) = 187042212382 := by
  decide +kernel

private theorem quarter_ticks_674 :
    (∑ k ∈ Finset.Ico 674 675, quarterCellUpperTicks k) = 168123819133 := by
  decide +kernel

private theorem quarter_ticks_675 :
    (∑ k ∈ Finset.Ico 675 676, quarterCellUpperTicks k) = 150817099047 := by
  decide +kernel

private theorem quarter_ticks_676 :
    (∑ k ∈ Finset.Ico 676 677, quarterCellUpperTicks k) = 135909593491 := by
  decide +kernel

private theorem quarter_ticks_677 :
    (∑ k ∈ Finset.Ico 677 678, quarterCellUpperTicks k) = 126232606843 := by
  decide +kernel

private theorem quarter_ticks_678 :
    (∑ k ∈ Finset.Ico 678 679, quarterCellUpperTicks k) = 110818183920 := by
  decide +kernel

private theorem quarter_ticks_679 :
    (∑ k ∈ Finset.Ico 679 680, quarterCellUpperTicks k) = 100646249835 := by
  decide +kernel

private theorem quarter_ticks_680 :
    (∑ k ∈ Finset.Ico 680 681, quarterCellUpperTicks k) = 87034753709 := by
  decide +kernel

private theorem quarter_ticks_681 :
    (∑ k ∈ Finset.Ico 681 682, quarterCellUpperTicks k) = 77434010474 := by
  decide +kernel

private theorem quarter_ticks_682 :
    (∑ k ∈ Finset.Ico 682 683, quarterCellUpperTicks k) = 66457239091 := by
  decide +kernel

private theorem quarter_ticks_683 :
    (∑ k ∈ Finset.Ico 683 684, quarterCellUpperTicks k) = 59256630312 := by
  decide +kernel

private theorem quarter_ticks_684 :
    (∑ k ∈ Finset.Ico 684 685, quarterCellUpperTicks k) = 50421996220 := by
  decide +kernel

private theorem quarter_ticks_685 :
    (∑ k ∈ Finset.Ico 685 686, quarterCellUpperTicks k) = 43188164187 := by
  decide +kernel

private theorem quarter_ticks_686 :
    (∑ k ∈ Finset.Ico 686 687, quarterCellUpperTicks k) = 36175876263 := by
  decide +kernel

private theorem quarter_ticks_687 :
    (∑ k ∈ Finset.Ico 687 688, quarterCellUpperTicks k) = 29789864447 := by
  decide +kernel

private theorem quarter_ticks_688 :
    (∑ k ∈ Finset.Ico 688 689, quarterCellUpperTicks k) = 24407271339 := by
  decide +kernel

private theorem quarter_ticks_689 :
    (∑ k ∈ Finset.Ico 689 690, quarterCellUpperTicks k) = 19739148234 := by
  decide +kernel

private theorem quarter_ticks_690 :
    (∑ k ∈ Finset.Ico 690 691, quarterCellUpperTicks k) = 15825554523 := by
  decide +kernel

private theorem quarter_ticks_691 :
    (∑ k ∈ Finset.Ico 691 692, quarterCellUpperTicks k) = 12416207729 := by
  decide +kernel

private theorem quarter_ticks_692 :
    (∑ k ∈ Finset.Ico 692 693, quarterCellUpperTicks k) = 9268064770 := by
  decide +kernel

private theorem quarter_ticks_693 :
    (∑ k ∈ Finset.Ico 693 694, quarterCellUpperTicks k) = 6588894823 := by
  decide +kernel

private theorem quarter_ticks_694 :
    (∑ k ∈ Finset.Ico 694 695, quarterCellUpperTicks k) = 4754892563 := by
  decide +kernel

private theorem quarter_ticks_695 :
    (∑ k ∈ Finset.Ico 695 696, quarterCellUpperTicks k) = 3158228293 := by
  decide +kernel

private theorem quarter_ticks_696 :
    (∑ k ∈ Finset.Ico 696 697, quarterCellUpperTicks k) = 1897663402 := by
  decide +kernel

private theorem quarter_ticks_697 :
    (∑ k ∈ Finset.Ico 697 698, quarterCellUpperTicks k) = 1014106160 := by
  decide +kernel

private theorem quarter_ticks_698 :
    (∑ k ∈ Finset.Ico 698 699, quarterCellUpperTicks k) = 455780133 := by
  decide +kernel

private theorem quarter_ticks_699 :
    (∑ k ∈ Finset.Ico 699 700, quarterCellUpperTicks k) = 113781760 := by
  decide +kernel

/-- The exact rounded tick sum over the checked cells from 670 to 699. -/
public theorem quarter_moment_ticks_high :
    (∑ k ∈ Finset.Ico 670 700, quarterCellUpperTicks k) = 2188959343898 := by
  have h1_1 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_670 quarter_ticks_671
  have h1_2 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_672 quarter_ticks_673
  have h1_3 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_674 quarter_ticks_675
  have h1_4 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_676 quarter_ticks_677
  have h1_5 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_678 quarter_ticks_679
  have h1_6 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_680 quarter_ticks_681
  have h1_7 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_682 quarter_ticks_683
  have h1_8 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_684 quarter_ticks_685
  have h1_9 := quarter_moment_ticks_join (by decide) (by decide) quarter_ticks_686 quarter_ticks_687
  have h1_10 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_688 quarter_ticks_689
  have h1_11 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_690 quarter_ticks_691
  have h1_12 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_692 quarter_ticks_693
  have h1_13 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_694 quarter_ticks_695
  have h1_14 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_696 quarter_ticks_697
  have h1_15 := quarter_moment_ticks_join (by decide) (by decide)
    quarter_ticks_698 quarter_ticks_699
  have h2_1 := quarter_moment_ticks_join (by decide) (by decide) h1_1 h1_2
  have h2_2 := quarter_moment_ticks_join (by decide) (by decide) h1_3 h1_4
  have h2_3 := quarter_moment_ticks_join (by decide) (by decide) h1_5 h1_6
  have h2_4 := quarter_moment_ticks_join (by decide) (by decide) h1_7 h1_8
  have h2_5 := quarter_moment_ticks_join (by decide) (by decide) h1_9 h1_10
  have h2_6 := quarter_moment_ticks_join (by decide) (by decide) h1_11 h1_12
  have h2_7 := quarter_moment_ticks_join (by decide) (by decide) h1_13 h1_14
  have h3_1 := quarter_moment_ticks_join (by decide) (by decide) h2_1 h2_2
  have h3_2 := quarter_moment_ticks_join (by decide) (by decide) h2_3 h2_4
  have h3_3 := quarter_moment_ticks_join (by decide) (by decide) h2_5 h2_6
  have h3_4 := quarter_moment_ticks_join (by decide) (by decide) h2_7 h1_15
  have h4_1 := quarter_moment_ticks_join (by decide) (by decide) h3_1 h3_2
  have h4_2 := quarter_moment_ticks_join (by decide) (by decide) h3_3 h3_4
  exact quarter_moment_ticks_join (by decide) (by decide) h4_1 h4_2

end PseudoPrime.PrimeTestBounds.MillerRabin
