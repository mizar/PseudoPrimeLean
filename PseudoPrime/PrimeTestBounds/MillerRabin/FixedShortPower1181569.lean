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

/-! # Power credits through 1181569 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1042441 : PowerPoint 1042441 1385 (54288249 / 1000000000) := by
  exact
    power_point 1021 2 1042441 1385 10 20 (54288249 / 1000000000) (692853779 / 100000000)
      (1021000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1048576 : PowerPoint 1048576 1386 (54152121 / 10000000000) := by
  exact
    power_point 2 20 1048576 1386 1 20 (54152121 / 10000000000) (17328679 / 25000000)
      (1024000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1062961 : PowerPoint 1062961 1387 (538373187 / 10000000000) := by
  exact
    power_point 1031 2 1062961 1387 10 20 (538373187 / 10000000000) (346914223 / 50000000)
      (1031000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1067089 : PowerPoint 1067089 1388 (134370231 / 2500000000) := by
  exact
    power_point 1033 2 1067089 1388 10 20 (134370231 / 2500000000) (173505561 / 25000000)
      (1033000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1079521 : PowerPoint 1079521 1389 (534823019 / 10000000000) := by
  exact
    power_point 1039 2 1079521 1389 10 20 (534823019 / 10000000000) (694601397 / 100000000)
      (1039000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1092727 : PowerPoint 1092727 1390 (354697797 / 10000000000) := by
  exact
    power_point 103 3 1092727 1390 7 20 (354697797 / 10000000000) (1810441 / 390625)
      (130666979 / 125000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1100401 : PowerPoint 1100401 1391 (106091021 / 2000000000) := by
  exact
    power_point 1049 2 1100401 1391 10 20 (106091021 / 2000000000) (347779629 / 50000000)
      (1049000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1104601 : PowerPoint 1104601 1391 (529590663 / 10000000000) := by
  exact
    power_point 1051 2 1104601 1391 10 20 (529590663 / 10000000000) (139149947 / 20000000)
      (1051000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1125721 : PowerPoint 1125721 1393 (525313259 / 10000000000) := by
  exact
    power_point 1061 2 1125721 1393 10 20 (525313259 / 10000000000) (696696711 / 100000000)
      (1061000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1129969 : PowerPoint 1129969 1393 (524466629 / 10000000000) := by
  exact
    power_point 1063 2 1129969 1393 10 20 (524466629 / 10000000000) (139377007 / 20000000)
      (1063000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1142761 : PowerPoint 1142761 1394 (521944163 / 10000000000) := by
  exact
    power_point 1069 2 1142761 1394 10 20 (521944163 / 10000000000) (697447889 / 100000000)
      (1069000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1181569 : PowerPoint 1181569 1398 (102906007 / 2000000000) := by
  exact
    power_point 1087 2 1181569 1398 10 20 (102906007 / 2000000000) (349558843 / 50000000)
      (1087000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 1038361
through 1181569. Both endpoint lags are checked at every step. -/
theorem power_0_1181569 :
    PowerBlock midRow0 1038361 1181569 (86108321131315031 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 1038361
  have h :=
    h.step
      (point1042441.credit mid_row_0_valid (by decide +kernel) (5642497 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (306321282117753 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1048576.credit mid_row_0_valid (by decide +kernel) (5261463 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3348132202190553 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1062961.credit mid_row_0_valid (by decide +kernel) (19589681 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (23939087801045559 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1067089.credit mid_row_0_valid (by decide +kernel) (18199933 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (33721204606623651 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1079521.credit mid_row_0_valid (by decide +kernel) (16875057 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (21373186768580367 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1092727.credit mid_row_0_valid (by decide +kernel) (1561349 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6035555505455283 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1100401.credit mid_row_0_valid (by decide +kernel) (7206829 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (27965121255733177 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1104601.credit mid_row_0_valid (by decide +kernel) (7206829 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7945447650992701 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1125721.credit mid_row_0_valid (by decide +kernel) (12192871 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (69968658009518197 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1129969.credit mid_row_0_valid (by decide +kernel) (12192871 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9545426495090007 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1142761.credit mid_row_0_valid (by decide +kernel) (1116873 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (41096432696171523 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1181569.credit mid_row_0_valid (by decide +kernel) (7609771 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (86108321131315031 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 1038361
through 1181569. Both endpoint lags are checked at every step. -/
theorem power_1_1181569 :
    PowerBlock midRow1 1038361 1181569 (85046884522368239 / 50000000000000000000) := by
  have h := PowerBlock.start midRow1 1038361
  have h :=
    h.step
      (point1042441.credit mid_row_1_valid (by decide +kernel) (5158903 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (280067810630847 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1048576.credit mid_row_1_valid (by decide +kernel) (9750369 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6129359374499589 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1062961.credit mid_row_1_valid (by decide +kernel) (4601783 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11084312533684431 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1067089.credit mid_row_1_valid (by decide +kernel) (34708181 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7874029416122121 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1079521.credit mid_row_1_valid (by decide +kernel) (32681803 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3218848635032009 / 4000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1092727.credit mid_row_1_valid (by decide +kernel) (7683423 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (91372388721876749 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1100401.credit mid_row_1_valid (by decide +kernel) (2886239 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (106682590839877699 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1104601.credit mid_row_1_valid (by decide +kernel) (2886239 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (121967843095742269 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1125721.credit mid_row_1_valid (by decide +kernel) (12672157 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (27056309456040319 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1129969.credit mid_row_1_valid (by decide +kernel) (12672157 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (148573794208099101 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1142761.credit mid_row_1_valid (by decide +kernel) (11847277 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (160941028363287403 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1181569.credit mid_row_1_valid (by decide +kernel) (3557709 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (85046884522368239 / 50000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 1038361
through 1181569. Both endpoint lags are checked at every step. -/
theorem power_2_1181569 :
    PowerBlock midRow2 1038361 1181569 (295070656146051789 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 1038361
  have h :=
    h.step
      (point1042441.credit mid_row_2_valid (by decide +kernel) (67926023 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3687584850203727 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1048576.credit mid_row_2_valid (by decide +kernel) (2591247 / 400000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8076777305831889 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1062961.credit mid_row_2_valid (by decide +kernel) (61731881 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4601167252664637 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1067089.credit mid_row_2_valid (by decide +kernel) (918389 / 156250000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6575633525910381 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1079521.credit mid_row_2_valid (by decide +kernel) (55914959 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (135114743594207317 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1092727.credit mid_row_2_valid (by decide +kernel) (26572393 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (153965082110443759 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1100401.credit mid_row_2_valid (by decide +kernel) (1261627 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (180734541420677159 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1104601.credit mid_row_2_valid (by decide +kernel) (1261627 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (207460376596225199 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1125721.credit mid_row_2_valid (by decide +kernel) (45371779 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2891184671116787 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1129969.credit mid_row_2_valid (by decide +kernel) (45371779 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (255090757673205951 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1142761.credit mid_row_2_valid (by decide +kernel) (5369437 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (277511128079175799 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1181569.credit mid_row_2_valid (by decide +kernel) (17063657 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (295070656146051789 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
