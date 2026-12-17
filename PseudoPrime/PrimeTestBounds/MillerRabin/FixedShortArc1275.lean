/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06

/-! # Moving comparisons on row 9 from knot 1275 through 1285 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1275 : ArcPoint 1275 (5778627 / 5000) (11739708619 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1276 : ArcPoint 1276 (1161399 / 1000) (29496385383 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1277 : ArcPoint 1277 (1167101 / 1000) (2964423663 / 5000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1278 : ArcPoint 1278 (5864157 / 5000) (59585657969 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1279 : ArcPoint 1279 (736619 / 625) (59884332323 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1280 : ArcPoint 1280 (5921891 / 5000) (15046125947 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1281 : ArcPoint 1281 (11901949 / 10000) (15121544967 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1282 : ArcPoint 1282 (5980203 / 5000) (60789368107 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1283 : ArcPoint 1283 (2403831 / 2000) (30547038041 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1284 : ArcPoint 1284 (12078197 / 10000) (61400311413 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1285 : ArcPoint 1285 (6068767 / 5000) (12341616351 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1275 :
    midRow9.midSum true 1210 65 = 22170722854925546563851838006154223388155494084 := by
  decide +kernel

private theorem right1275 :
    midRow9.midSum false 1276 823 = -10112466823467725322292913937057939546106913144 := by
  decide +kernel

private theorem cell1275 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5778627 / 5000 : ℚ) : ℝ) ((1161399 / 1000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1275 point1276 64 823 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1275, right1275]
    decide +kernel

private theorem left1276 :
    midRow9.midSum true 1210 66 = 22488518870919750583089077087766184433178057760 := by
  exact ShortRow.mid_forward left1275 (k := 1275) (by decide) (by decide +kernel)

private theorem right1276 :
    midRow9.midSum false 1277 822 = -10006516068669750209574124209334987936267107840 := by
  exact ShortRow.mid_backward (k := 1276) (i := 822) right1275 (by decide +kernel)

private theorem cell1276 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1161399 / 1000 : ℚ) : ℝ) ((1167101 / 1000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1276 point1277 65 822 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1276, right1276]
    decide +kernel

private theorem left1277 :
    midRow9.midSum true 1210 67 = 22805298386640768197169519882303688938959598816 := by
  exact ShortRow.mid_forward left1276 (k := 1276) (by decide) (by decide +kernel)

private theorem right1277 :
    midRow9.midSum false 1278 821 = -9900900267314895583297550147634787864243790612 := by
  exact ShortRow.mid_backward (k := 1277) (i := 821) right1276 (by decide +kernel)

private theorem cell1277 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1167101 / 1000 : ℚ) : ℝ) ((5864157 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1277 point1278 66 821 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1277, right1277]
    decide +kernel

private theorem left1278 :
    midRow9.midSum true 1210 68 = 23121024194113771882911940273615106879810838360 := by
  exact ShortRow.mid_forward left1277 (k := 1277) (by decide) (by decide +kernel)

private theorem right1278 :
    midRow9.midSum false 1279 820 = -9795635659582733813510514534370203453224679680 := by
  exact ShortRow.mid_backward (k := 1278) (i := 820) right1277 (by decide +kernel)

private theorem cell1278 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5864157 / 5000 : ℚ) : ℝ) ((736619 / 625 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1278 point1279 67 820 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1278, right1278]
    decide +kernel

private theorem left1279 :
    midRow9.midSum true 1210 69 = 23435694310698904314803562977937620318787412100 := by
  exact ShortRow.mid_forward left1278 (k := 1278) (by decide) (by decide +kernel)

private theorem right1279 :
    midRow9.midSum false 1280 819 = -9690726900703829017240832105224825957325158500 := by
  exact ShortRow.mid_backward (k := 1279) (i := 819) right1278 (by decide +kernel)

private theorem cell1279 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((736619 / 625 : ℚ) : ℝ) ((5921891 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1279 point1280 68 819 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1279, right1279]
    decide +kernel

private theorem left1280 :
    midRow9.midSum true 1210 70 = 23749278353497026645376859742154687897491718812 := by
  exact ShortRow.mid_forward left1279 (k := 1279) (by decide) (by decide +kernel)

private theorem right1280 :
    midRow9.midSum false 1281 818 = -9586180202473169315032566189953309761492569188 := by
  exact ShortRow.mid_backward (k := 1280) (i := 818) right1279 (by decide +kernel)

private theorem cell1280 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5921891 / 5000 : ℚ) : ℝ) ((11901949 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1280 point1281 69 818 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1280, right1280]
    decide +kernel

private theorem left1281 :
    midRow9.midSum true 1210 71 = 24061757527123800635129324429160115960299200768 := by
  exact ShortRow.mid_forward left1280 (k := 1280) (by decide) (by decide +kernel)

private theorem right1281 :
    midRow9.midSum false 1282 817 = -9482001830018867448290333469032100173697072228 := by
  exact ShortRow.mid_backward (k := 1281) (i := 817) right1280 (by decide +kernel)

private theorem cell1281 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11901949 / 10000 : ℚ) : ℝ) ((5980203 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1281 point1282 70 817 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1281, right1281]
    decide +kernel

private theorem left1282 :
    midRow9.midSum true 1210 72 = 24373112875059737868053801282721775288833619048 := by
  exact ShortRow.mid_forward left1281 (k := 1281) (by decide) (by decide +kernel)

private theorem right1282 :
    midRow9.midSum false 1283 816 = -9378198102180752883912802068476272550278358988 := by
  exact ShortRow.mid_backward (k := 1282) (i := 816) right1281 (by decide +kernel)

private theorem cell1282 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5980203 / 5000 : ℚ) : ℝ) ((2403831 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1282 point1283 71 816 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1282, right1282]
    decide +kernel

private theorem left1283 :
    midRow9.midSum true 1210 73 = 24683325278507049270658667446839124658161280032 := by
  exact ShortRow.mid_forward left1282 (k := 1282) (by decide) (by decide +kernel)

private theorem right1283 :
    midRow9.midSum false 1284 815 = -9274774363484444777068353133766016413613698956 := by
  exact ShortRow.mid_backward (k := 1283) (i := 815) right1282 (by decide +kernel)

private theorem cell1283 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2403831 / 2000 : ℚ) : ℝ) ((12078197 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1283 point1284 72 815 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1283, right1283]
    decide +kernel

private theorem left1284 :
    midRow9.midSum true 1210 74 = 24992370399715373061969632974633710318371191696 := by
  exact ShortRow.mid_forward left1283 (k := 1283) (by decide) (by decide +kernel)

private theorem right1284 :
    midRow9.midSum false 1285 814 = -9171739734352234575046499950963921335594417932 := by
  exact ShortRow.mid_backward (k := 1284) (i := 814) right1283 (by decide +kernel)

private theorem cell1284 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12078197 / 10000 : ℚ) : ℝ) ((6068767 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_9_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_9_prefix le_rfl)) point1284 point1285 73 814 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1284, right1284]
    decide +kernel

/-- The two endpoint tests on each cell of row 9 give the continuous
comparison from 1155.7254 through 1213.7534. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1275_through_1285 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1155.7254 1213.7534 := by
  have h := cell1275 hrh
  have h := h.join (cell1276 hrh)
  have h := h.join (cell1277 hrh)
  have h := h.join (cell1278 hrh)
  have h := h.join (cell1279 hrh)
  have h := h.join (cell1280 hrh)
  have h := h.join (cell1281 hrh)
  have h := h.join (cell1282 hrh)
  have h := h.join (cell1283 hrh)
  have h := h.join (cell1284 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
