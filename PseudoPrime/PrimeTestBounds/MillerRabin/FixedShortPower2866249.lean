/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerBlock
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02

/-! # Power credits through 2866249 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point2601769 : PowerPoint 2601769 1477 (45789529 / 1250000000) := by
  exact
    power_point 1613 2 2601769 1477 11 21 (45789529 / 1250000000) (147717021 / 20000000)
      (1613000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2621161 : PowerPoint 2621161 1477 (365142133 / 10000000000) := by
  exact
    power_point 1619 2 2621161 1477 11 21 (365142133 / 10000000000) (738956393 / 100000000)
      (1619000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2627641 : PowerPoint 2627641 1478 (364752547 / 10000000000) := by
  exact
    power_point 1621 2 2627641 1478 11 21 (364752547 / 10000000000) (14781597 / 2000000)
      (1621000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2647129 : PowerPoint 2647129 1478 (363589087 / 10000000000) := by
  exact
    power_point 1627 2 2647129 1478 11 21 (363589087 / 10000000000) (184862327 / 25000000)
      (1627000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2679769 : PowerPoint 2679769 1480 (361667467 / 10000000000) := by
  exact
    power_point 1637 2 2679769 1480 11 21 (361667467 / 10000000000) (148012411 / 20000000)
      (1637000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2685619 : PowerPoint 2685619 1480 (120442191 / 5000000000) := by
  exact
    power_point 139 3 2685619 1480 7 21 (120442191 / 5000000000) (493447391 / 100000000)
      (204848229 / 125000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2745649 : PowerPoint 2745649 1482 (44736053 / 1250000000) := by
  exact
    power_point 1657 2 2745649 1482 11 21 (44736053 / 1250000000) (741276399 / 100000000)
      (1657000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2765569 : PowerPoint 2765569 1483 (356771061 / 10000000000) := by
  exact
    power_point 1663 2 2765569 1483 11 21 (356771061 / 10000000000) (148327569 / 20000000)
      (1663000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2778889 : PowerPoint 2778889 1483 (14241211 / 400000000) := by
  exact
    power_point 1667 2 2778889 1483 11 21 (14241211 / 400000000) (370939043 / 50000000)
      (1667000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2785561 : PowerPoint 2785561 1483 (355661109 / 10000000000) := by
  exact
    power_point 1669 2 2785561 1483 11 21 (355661109 / 10000000000) (74199799 / 10000000)
      (1669000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2825761 : PowerPoint 2825761 1485 (88365783 / 5000000000) := by
  exact
    power_point 41 4 2825761 1485 5 22 (88365783 / 5000000000) (92839301 / 25000000)
      (1681000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2866249 : PowerPoint 2866249 1486 (351293909 / 10000000000) := by
  exact
    power_point 1693 2 2866249 1486 11 22 (351293909 / 10000000000) (92928217 / 12500000)
      (1693000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 2588881
through 2866249. Both endpoint lags are checked at every step. -/
theorem power_0_2866249 :
    PowerBlock midRow0 2588881 2866249 (834605274820371 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 2588881
  have h :=
    h.step
      (point2601769.credit mid_row_0_valid (by decide +kernel) (127947 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5858632866963 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2621161.credit mid_row_0_valid (by decide +kernel) (127947 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (18717580685331 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2627641.credit mid_row_0_valid (by decide +kernel) (60897 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (138012575135973 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2647129.credit mid_row_0_valid (by decide +kernel) (60897 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (182295544398051 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2679769.credit mid_row_0_valid (by decide +kernel) (109121 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (110880530032279 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2685619.credit mid_row_0_valid (by decide +kernel) (109121 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12402330235639 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2745649.credit mid_row_0_valid (by decide +kernel) (192553 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4414107024469 / 781250000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2765569.credit mid_row_0_valid (by decide +kernel) (179791 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (629149924960283 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2778889.credit mid_row_0_valid (by decide +kernel) (179791 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (86645120516601 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2785561.credit mid_row_0_valid (by decide +kernel) (179791 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (757105630581027 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2825761.credit mid_row_0_valid (by decide +kernel) (38703 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (784465797776619 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2866249.credit mid_row_0_valid (by decide +kernel) (17841 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (834605274820371 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 2588881
through 2866249. Both endpoint lags are checked at every step. -/
theorem power_1_2866249 :
    PowerBlock midRow1 2588881 2866249 (1272947809498487 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 2588881
  have h :=
    h.step
      (point2601769.credit mid_row_1_valid (by decide +kernel) (338837 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (15515186637773 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2621161.credit mid_row_1_valid (by decide +kernel) (338837 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (49569031604301 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2627641.credit mid_row_1_valid (by decide +kernel) (168241 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (370577824541159 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2647129.credit mid_row_1_valid (by decide +kernel) (168241 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (492919007713093 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2679769.credit mid_row_1_valid (by decide +kernel) (20453 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (611273962953909 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2685619.credit mid_row_1_valid (by decide +kernel) (20453 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (138020579038929 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2745649.credit mid_row_1_valid (by decide +kernel) (312863 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (802072941192557 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2765569.credit mid_row_1_valid (by decide +kernel) (60813 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (455277266927761 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2778889.credit mid_row_1_valid (by decide +kernel) (60813 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1018810879423397 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2785561.credit mid_row_1_valid (by decide +kernel) (60813 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (563477487265741 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2825761.credit mid_row_1_valid (by decide +kernel) (283893 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7357048931237 / 625000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2866249.credit mid_row_1_valid (by decide +kernel) (272763 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1272947809498487 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 2588881
through 2866249. Both endpoint lags are checked at every step. -/
theorem power_2_2866249 :
    PowerBlock midRow2 2588881 2866249 (123604525796021 / 10000000000000000000) := by
  have h := PowerBlock.start midRow2 2588881
  have h :=
    h.step
      (point2601769.credit mid_row_2_valid (by decide +kernel) (12499 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (572323322971 / 625000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2621161.credit mid_row_2_valid (by decide +kernel) (12499 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1828499620827 / 1000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2627641.credit mid_row_2_valid (by decide +kernel) (16977 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (70482106482351 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2647129.credit mid_row_2_valid (by decide +kernel) (16977 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (95172714202347 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2679769.credit mid_row_2_valid (by decide +kernel) (153491 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (245858129581991 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2685619.credit mid_row_2_valid (by decide +kernel) (153491 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (282831714259553 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2745649.credit mid_row_2_valid (by decide +kernel) (332169 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (342271434215381 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2765569.credit mid_row_2_valid (by decide +kernel) (341161 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (806259240372583 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2778889.credit mid_row_2_valid (by decide +kernel) (341161 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (463861442510929 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2785561.credit mid_row_2_valid (by decide +kernel) (341161 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1049060584629407 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2825761.credit mid_row_2_valid (by decide +kernel) (176223 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1111348918139843 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2866249.credit mid_row_2_valid (by decide +kernel) (354963 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (123604525796021 / 10000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
