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

/-! # Power credits through 229441 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point185761 : PowerPoint 185761 1213 (1125959731 / 10000000000) := by
  exact
    power_point 431 2 185761 1213 9 18 (1125959731 / 10000000000) (606610807 / 100000000)
      (431000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point187489 : PowerPoint 187489 1214 (1121614353 / 10000000000) := by
  exact
    power_point 433 2 187489 1214 9 18 (1121614353 / 10000000000) (60707377 / 10000000)
      (433000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point192721 : PowerPoint 192721 1216 (1108792597 / 10000000000) := by
  exact
    power_point 439 2 192721 1216 9 18 (1108792597 / 10000000000) (608449939 / 100000000)
      (439000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point196249 : PowerPoint 196249 1218 (1100418913 / 10000000000) := by
  exact
    power_point 443 2 196249 1218 9 18 (1100418913 / 10000000000) (24374279 / 4000000)
      (443000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point201601 : PowerPoint 201601 1221 (544055487 / 5000000000) := by
  exact
    power_point 449 2 201601 1221 9 18 (544055487 / 5000000000) (305351143 / 50000000)
      (449000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point205379 : PowerPoint 205379 1223 (35989841 / 500000000) := by
  exact
    power_point 59 3 205379 1223 6 18 (35989841 / 500000000) (203876871 / 50000000) (1132969 / 2500)
      (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point208849 : PowerPoint 208849 1224 (214430927 / 2000000000) := by
  exact
    power_point 457 2 208849 1224 9 18 (214430927 / 2000000000) (612468337 / 100000000)
      (457000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point212521 : PowerPoint 212521 1226 (1064364079 / 10000000000) := by
  exact
    power_point 461 2 212521 1226 9 18 (1064364079 / 10000000000) (306669901 / 50000000)
      (461000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point214369 : PowerPoint 214369 1227 (1060514387 / 10000000000) := by
  exact
    power_point 463 2 214369 1227 9 18 (1060514387 / 10000000000) (613772703 / 100000000)
      (463000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point218089 : PowerPoint 218089 1229 (526452181 / 5000000000) := by
  exact
    power_point 467 2 218089 1229 9 18 (526452181 / 5000000000) (614632923 / 100000000)
      (467000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point226981 : PowerPoint 226981 1233 (86285813 / 1250000000) := by
  exact
    power_point 61 3 226981 1233 6 18 (86285813 / 1250000000) (51385923 / 12500000)
      (476425231 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point229441 : PowerPoint 229441 1234 (128845523 / 1250000000) := by
  exact
    power_point 479 2 229441 1234 9 18 (128845523 / 1250000000) (617170057 / 100000000)
      (479000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 179871
through 229441. Both endpoint lags are checked at every step. -/
theorem power_0_229441 :
    PowerBlock midRow0 179871 229441 (21417771023081089501 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 179871
  have h :=
    h.step
      (point185761.credit mid_row_0_valid (by decide +kernel) (970004501 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1092186007014749231 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point187489.credit mid_row_0_valid (by decide +kernel) (240016667 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (433802112336087007 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point192721.credit mid_row_0_valid (by decide +kernel) (1880501351 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (6423107099998168617 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point196249.credit mid_row_0_valid (by decide +kernel) (184104191 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (8449024437387812447 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point201601.credit mid_row_0_valid (by decide +kernel) (891105421 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2077653522509958511 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point205379.credit mid_row_0_valid (by decide +kernel) (108953213 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2328610886497743023 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point208849.credit mid_row_0_valid (by decide +kernel) (344771151 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (674564718514169477 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point212521.credit mid_row_0_valid (by decide +kernel) (1685241839 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (15285005248142890821 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point214369.credit mid_row_0_valid (by decide +kernel) (833013609 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (17051851081965476187 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point218089.credit mid_row_0_valid (by decide +kernel) (1627791601 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (18765759959085339749 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point226981.credit mid_row_0_valid (by decide +kernel) (97008977 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (19837183760524482277 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point229441.credit mid_row_0_valid (by decide +kernel) (1533413061 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (21417771023081089501 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 179871
through 229441. Both endpoint lags are checked at every step. -/
theorem power_1_229441 :
    PowerBlock midRow1 179871 229441 (5954409622351060229 / 25000000000000000000) := by
  have h := PowerBlock.start midRow1 179871
  have h :=
    h.step
      (point185761.credit mid_row_1_valid (by decide +kernel) (42807831 / 200000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (48199893877453461 / 2000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point187489.credit mid_row_1_valid (by decide +kernel) (2120212133 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4788055053650217999 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point192721.credit mid_row_1_valid (by decide +kernel) (259988737 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7094243748762057911 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point196249.credit mid_row_1_valid (by decide +kernel) (50992439 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9338765520586010191 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point201601.credit mid_row_1_valid (by decide +kernel) (395917021 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (11492773797303452461 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point205379.credit mid_row_1_valid (by decide +kernel) (193967213 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (12888943628320079061 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point208849.credit mid_row_1_valid (by decide +kernel) (383954097 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3736808612987256759 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point212521.credit mid_row_1_valid (by decide +kernel) (1880087129 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (16948331657446866227 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point214369.credit mid_row_1_valid (by decide +kernel) (1860309463 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2365152075903826301 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point218089.credit mid_row_1_valid (by decide +kernel) (910446069 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5209610470515579091 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point226981.credit mid_row_1_valid (by decide +kernel) (1742664213 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5510344867324999429 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point229441.credit mid_row_1_valid (by decide +kernel) (269257 / 1562500) (by decide +kernel)
        (by decide +kernel))
      (by decide) (5954409622351060229 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 179871
through 229441. Both endpoint lags are checked at every step. -/
theorem power_2_229441 :
    PowerBlock midRow2 179871 229441 (3280604499134363323 / 12500000000000000000) := by
  have h := PowerBlock.start midRow2 179871
  have h :=
    h.step
      (point185761.credit mid_row_2_valid (by decide +kernel) (29262077 / 125000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (32947920347421287 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point187489.credit mid_row_2_valid (by decide +kernel) (2320701971 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5238766267502692723 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point192721.credit mid_row_2_valid (by decide +kernel) (2280164643 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3883497971801120297 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point196249.credit mid_row_2_valid (by decide +kernel) (559907571 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5115763733121700943 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point201601.credit mid_row_2_valid (by decide +kernel) (2178873329 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3150595861621053583 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point205379.credit mid_row_2_valid (by decide +kernel) (2138424297 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (883850903454721867 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point208849.credit mid_row_2_valid (by decide +kernel) (529555769 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4103169286043226783 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point212521.credit mid_row_2_valid (by decide +kernel) (415575633 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (18624296023537342167 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point214369.credit mid_row_2_valid (by decide +kernel) (2057738819 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (260081970572190389 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point218089.credit mid_row_2_valid (by decide +kernel) (504384279 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2866353909463566389 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point226981.credit mid_row_2_valid (by decide +kernel) (1937501183 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (47398949597299737 / 195312500000000000) (by decide +kernel)
  have h :=
    h.step
      (point229441.credit mid_row_2_valid (by decide +kernel) (383516197 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3280604499134363323 / 12500000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
