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

/-! # Power credits through 908209 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point776161 : PowerPoint 776161 1356 (615760053 / 10000000000) := by
  exact
    power_point 881 2 776161 1356 10 20 (615760053 / 10000000000) (4238161 / 625000)
      (881000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point779689 : PowerPoint 779689 1356 (614570797 / 10000000000) := by
  exact
    power_point 883 2 779689 1356 10 20 (614570797 / 10000000000) (339166259 / 50000000)
      (883000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point786769 : PowerPoint 786769 1357 (122441397 / 2000000000) := by
  exact
    power_point 887 2 786769 1357 10 20 (122441397 / 2000000000) (42424031 / 6250000)
      (887000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point822649 : PowerPoint 822649 1362 (600674083 / 10000000000) := by
  exact
    power_point 907 2 822649 1362 10 20 (600674083 / 10000000000) (681014243 / 100000000)
      (907000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point823543 : PowerPoint 823543 1362 (34308333 / 2000000000) := by
  exact
    power_point 7 7 823543 1362 3 20 (34308333 / 2000000000) (48647753 / 25000000) (9074927 / 10000)
      (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point829921 : PowerPoint 829921 1362 (598423083 / 10000000000) := by
  exact
    power_point 911 2 829921 1362 10 20 (598423083 / 10000000000) (681454287 / 100000000)
      (911000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point844561 : PowerPoint 844561 1364 (11879497 / 200000000) := by
  exact
    power_point 919 2 844561 1364 10 20 (11879497 / 200000000) (68232861 / 10000000)
      (919000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point863041 : PowerPoint 863041 1366 (73564141 / 1250000000) := by
  exact
    power_point 929 2 863041 1366 10 20 (73564141 / 1250000000) (683410871 / 100000000)
      (929000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point877969 : PowerPoint 877969 1368 (116844111 / 2000000000) := by
  exact
    power_point 937 2 877969 1368 10 20 (116844111 / 2000000000) (342134163 / 50000000)
      (937000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point885481 : PowerPoint 885481 1369 (582099307 / 10000000000) := by
  exact
    power_point 941 2 885481 1369 10 20 (582099307 / 10000000000) (684694311 / 100000000)
      (941000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point896809 : PowerPoint 896809 1370 (289474089 / 5000000000) := by
  exact
    power_point 947 2 896809 1370 10 20 (289474089 / 5000000000) (685329907 / 100000000)
      (947000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point908209 : PowerPoint 908209 1371 (575833357 / 10000000000) := by
  exact
    power_point 953 2 908209 1371 10 20 (575833357 / 10000000000) (42872593 / 6250000)
      (953000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 769129
through 908209. Both endpoint lags are checked at every step. -/
theorem power_0_908209 :
    PowerBlock midRow0 769129 908209 (508509962681146947 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 769129
  have h :=
    h.step
      (point776161.credit mid_row_0_valid (by decide +kernel) (25683309 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (15814755711055377 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point779689.credit mid_row_0_valid (by decide +kernel) (25683309 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (631979347855653 / 500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point786769.credit mid_row_0_valid (by decide +kernel) (98635681 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (37356264489912477 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point822649.credit mid_row_0_valid (by decide +kernel) (3188557 / 400000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (733323160160213 / 312500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point823543.credit mid_row_0_valid (by decide +kernel) (3188557 / 400000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (49667534133890657 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point829921.credit mid_row_0_valid (by decide +kernel) (3188557 / 400000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (14802016171299203 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point844561.credit mid_row_0_valid (by decide +kernel) (72855449 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (33931462781744171 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point863041.credit mid_row_0_valid (by decide +kernel) (33194527 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (189192728825971311 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point877969.credit mid_row_0_valid (by decide +kernel) (15076293 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (206808489353576541 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point885481.credit mid_row_0_valid (by decide +kernel) (28701803 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (111757894494763531 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point896809.credit mid_row_0_valid (by decide +kernel) (1706061 / 312500000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (23931932350963679 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point908209.credit mid_row_0_valid (by decide +kernel) (51874931 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (508509962681146947 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 769129
through 908209. Both endpoint lags are checked at every step. -/
theorem power_1_908209 :
    PowerBlock midRow1 769129 908209 (38206050128997989 / 5000000000000000000) := by
  have h := PowerBlock.start midRow1 769129
  have h :=
    h.step
      (point776161.credit mid_row_1_valid (by decide +kernel) (148695337 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (91560648591972861 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point779689.credit mid_row_1_valid (by decide +kernel) (148695337 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3658889207244929 / 2000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point786769.credit mid_row_1_valid (by decide +kernel) (7174943 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (5415909295875671 / 2000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point822649.credit mid_row_1_valid (by decide +kernel) (232877 / 19531250)
        (by decide +kernel) (by decide +kernel))
      (by decide) (171207826074150271 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point823543.credit mid_row_1_valid (by decide +kernel) (232877 / 19531250)
        (by decide +kernel) (by decide +kernel))
      (by decide) (181434541804122751 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point829921.credit mid_row_1_valid (by decide +kernel) (232877 / 19531250)
        (by decide +kernel) (by decide +kernel))
      (by decide) (217110438712869247 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point844561.credit mid_row_1_valid (by decide +kernel) (6894401 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (249871245111388047 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point863041.credit mid_row_1_valid (by decide +kernel) (101823959 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (279833613419604923 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point877969.credit mid_row_1_valid (by decide +kernel) (5860341 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (307223466791678963 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point885481.credit mid_row_1_valid (by decide +kernel) (2809189 / 312500000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (333387098313791331 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point896809.credit mid_row_1_valid (by decide +kernel) (10765803 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (358318466440019067 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point908209.credit mid_row_1_valid (by decide +kernel) (41230739 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (38206050128997989 / 5000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 769129
through 908209. Both endpoint lags are checked at every step. -/
theorem power_2_908209 :
    PowerBlock midRow2 769129 908209 (1088909480162663971 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 769129
  have h :=
    h.step
      (point776161.credit mid_row_2_valid (by decide +kernel) (25703051 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (15826912046021703 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point779689.credit mid_row_2_valid (by decide +kernel) (25703051 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (632465131688467 / 250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point786769.credit mid_row_2_valid (by decide +kernel) (99625017 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (37496831525167429 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point822649.credit mid_row_2_valid (by decide +kernel) (84608889 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (59576631109890233 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point823543.credit mid_row_2_valid (by decide +kernel) (84608889 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (252820474132421117 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point829921.credit mid_row_2_valid (by decide +kernel) (84608889 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (18965774146062869 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point844561.credit mid_row_2_valid (by decide +kernel) (79024707 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (175195537411812427 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point863041.credit mid_row_2_valid (by decide +kernel) (73677053 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (196875493873238319 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point877969.credit mid_row_2_valid (by decide +kernel) (3428127 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (216903316458743169 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point885481.credit mid_row_2_valid (by decide +kernel) (16522903 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (236139257230599611 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point896809.credit mid_row_2_valid (by decide +kernel) (63677631 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (25457228145400277 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point908209.credit mid_row_2_valid (by decide +kernel) (122640263 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1088909480162663971 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
