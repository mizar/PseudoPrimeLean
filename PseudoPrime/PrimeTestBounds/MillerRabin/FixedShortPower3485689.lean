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

/-! # Power credits through 3485689 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point3193369 : PowerPoint 3193369 1497 (335234179 / 10000000000) := by
  exact
    power_point 1787 2 3193369 1497 11 22 (335234179 / 10000000000) (748829349 / 100000000)
      (1787000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3200521 : PowerPoint 3200521 1497 (167454713 / 5000000000) := by
  exact
    power_point 1789 2 3200521 1497 11 22 (167454713 / 5000000000) (374470603 / 50000000)
      (1789000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3243601 : PowerPoint 3243601 1499 (166487447 / 5000000000) := by
  exact
    power_point 1801 2 3243601 1499 11 22 (166487447 / 5000000000) (187402433 / 25000000)
      (1801000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3279721 : PowerPoint 3279721 1500 (331380869 / 10000000000) := by
  exact
    power_point 1811 2 3279721 1500 11 22 (331380869 / 10000000000) (750163443 / 100000000)
      (1811000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3307949 : PowerPoint 3307949 1501 (220101611 / 10000000000) := by
  exact
    power_point 149 3 3307949 1501 7 22 (220101611 / 10000000000) (125098657 / 25000000)
      (1818776787 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3323329 : PowerPoint 3323329 1501 (164744679 / 5000000000) := by
  exact
    power_point 1823 2 3323329 1501 11 22 (164744679 / 5000000000) (6006591 / 800000)
      (1823000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3352561 : PowerPoint 3352561 1502 (328241071 / 10000000000) := by
  exact
    power_point 1831 2 3352561 1502 11 22 (328241071 / 10000000000) (93907719 / 12500000)
      (1831000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3411409 : PowerPoint 3411409 1504 (2545113 / 78125000) := by
  exact
    power_point 1847 2 3411409 1504 11 22 (2545113 / 78125000) (188032949 / 25000000)
      (1847000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3418801 : PowerPoint 3418801 1504 (81367227 / 5000000000) := by
  exact
    power_point 43 4 3418801 1504 6 22 (81367227 / 5000000000) (376120009 / 100000000)
      (1849000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3442951 : PowerPoint 3442951 1505 (108159057 / 5000000000) := by
  exact
    power_point 151 3 3442951 1505 7 22 (108159057 / 5000000000) (501727981 / 100000000)
      (371103813 / 200000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3463321 : PowerPoint 3463321 1505 (323648327 / 10000000000) := by
  exact
    power_point 1861 2 3463321 1505 11 22 (323648327 / 10000000000) (752886923 / 100000000)
      (1861000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3485689 : PowerPoint 3485689 1506 (322746143 / 10000000000) := by
  exact
    power_point 1867 2 3485689 1506 11 22 (322746143 / 10000000000) (188302203 / 25000000)
      (1867000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 3179089
through 3485689. Both endpoint lags are checked at every step. -/
theorem power_0_3485689 :
    PowerBlock midRow0 3179089 3485689 (69133872009861 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 3179089
  have h :=
    h.step
      (point3193369.credit mid_row_0_valid (by decide +kernel) (40243 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13490829065497 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3200521.credit mid_row_0_valid (by decide +kernel) (40243 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5393717819203 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3243601.credit mid_row_0_valid (by decide +kernel) (28691 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (36521971779769 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3279721.credit mid_row_0_valid (by decide +kernel) (23727 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11096161414633 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3307949.credit mid_row_0_valid (by decide +kernel) (9643 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (24314762664139 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3323329.credit mid_row_0_valid (by decide +kernel) (9643 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (27492028543333 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3352561.credit mid_row_0_valid (by decide +kernel) (15347 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (60021572803303 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3411409.credit mid_row_0_valid (by decide +kernel) (4447 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (62919010886119 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3418801.credit mid_row_0_valid (by decide +kernel) (4447 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12873274223999 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3442951.credit mid_row_0_valid (by decide +kernel) (1583 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (65736097417843 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3463321.credit mid_row_0_valid (by decide +kernel) (1583 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (67785438624407 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3485689.credit mid_row_0_valid (by decide +kernel) (2089 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (69133872009861 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 3179089
through 3485689. Both endpoint lags are checked at every step. -/
theorem power_1_3485689 :
    PowerBlock midRow1 3179089 3485689 (322684534579797 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 3179089
  have h :=
    h.step
      (point3193369.credit mid_row_1_valid (by decide +kernel) (68299 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (22896159191521 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3200521.credit mid_row_1_valid (by decide +kernel) (68299 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9154027615579 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3243601.credit mid_row_1_valid (by decide +kernel) (57037 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (64762027106973 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3279721.credit mid_row_1_valid (by decide +kernel) (10347 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5119126022793 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3307949.credit mid_row_1_valid (by decide +kernel) (93351 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (184358738217837 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3323329.credit mid_row_1_valid (by decide +kernel) (93351 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (43023379855299 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3352561.credit mid_row_1_valid (by decide +kernel) (41871 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (242604463044177 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3411409.credit mid_row_1_valid (by decide +kernel) (6613 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (264147928348497 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3418801.credit mid_row_1_valid (by decide +kernel) (6613 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (274909557791517 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3442951.credit mid_row_1_valid (by decide +kernel) (7269 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (57497777751369 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3463321.credit mid_row_1_valid (by decide +kernel) (7269 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (306309686268549 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3485689.credit mid_row_1_valid (by decide +kernel) (3171 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (322684534579797 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 3179089
through 3485689. Both endpoint lags are checked at every step. -/
theorem power_2_3485689 :
    PowerBlock midRow2 3179089 3485689 (760829907731667 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 3179089
  have h :=
    h.step
      (point3193369.credit mid_row_2_valid (by decide +kernel) (271947 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (91165929276513 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3200521.credit mid_row_2_valid (by decide +kernel) (271947 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (36448708589787 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3243601.credit mid_row_2_valid (by decide +kernel) (24663 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (52873028211231 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3279721.credit mid_row_2_valid (by decide +kernel) (29201 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (341778363101507 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3307949.credit mid_row_2_valid (by decide +kernel) (220471 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6098506021567 / 1562500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3323329.credit mid_row_2_valid (by decide +kernel) (220471 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (231473616813953 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3352561.credit mid_row_2_valid (by decide +kernel) (51827 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (265497116787387 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3411409.credit mid_row_2_valid (by decide +kernel) (11327 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (295017495617211 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3418801.credit mid_row_2_valid (by decide +kernel) (11327 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2478110727207 / 400000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3442951.credit mid_row_2_valid (by decide +kernel) (33693 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (16399242821919 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3463321.credit mid_row_2_valid (by decide +kernel) (33693 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (142098625656963 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3485689.credit mid_row_2_valid (by decide +kernel) (38991 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (760829907731667 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
