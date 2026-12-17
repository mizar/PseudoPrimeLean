/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06

/-! # Moving comparisons on row 6 from knot 1245 through 1255 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1245 : ArcPoint 1245 (9980097 / 10000) (25261152123 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1246 : ArcPoint 1246 (10028963 / 10000) (1015510967 / 2000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1247 : ArcPoint 1247 (10078073 / 10000) (10206012369 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1248 : ArcPoint 1248 (2531857 / 2500) (10257170219 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1249 : ArcPoint 1249 (10177029 / 10000) (51542922493 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1250 : ArcPoint 1250 (5113439 / 5000) (51801282467 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1251 : ArcPoint 1251 (411079 / 400) (13015234369 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1252 : ArcPoint 1252 (5163661 / 5000) (52321894011 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1253 : ArcPoint 1253 (10377921 / 10000) (13146039649 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1254 : ArcPoint 1254 (2607193 / 2500) (13211934447 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1255 : ArcPoint 1255 (2619969 / 2500) (1659769943 / 3125000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1245 :
    midRow6.midSum true 1210 35 = 2568735456838709513161455571229627206144491568 := by
  decide +kernel

private theorem right1245 :
    midRow6.midSum false 1246 853 = -2180671821447692234252526379439300131889950824 := by
  decide +kernel

private theorem cell1245 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9980097 / 10000 : ℚ) : ℝ) ((10028963 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1245 point1246 34 853 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1245, right1245]
    decide +kernel

private theorem left1246 :
    midRow6.midSum true 1210 36 = 2637119892629869434628270672094935051321826348 := by
  exact ShortRow.mid_forward left1245 (k := 1245) (by decide) (by decide +kernel)

private theorem right1246 :
    midRow6.midSum false 1247 852 = -2157872324822271145611088327225166729707704156 := by
  exact ShortRow.mid_backward (k := 1246) (i := 852) right1245 (by decide +kernel)

private theorem cell1246 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10028963 / 10000 : ℚ) : ℝ) ((10078073 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1246 point1247 35 852 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1246, right1246]
    decide +kernel

private theorem left1247 :
    midRow6.midSum true 1210 37 = 2705286043389350117388303395953805230749269628 := by
  exact ShortRow.mid_forward left1246 (k := 1246) (by decide) (by decide +kernel)

private theorem right1247 :
    midRow6.midSum false 1248 851 = -2135145100022516774175850177492697505398204312 := by
  exact ShortRow.mid_backward (k := 1247) (i := 851) right1246 (by decide +kernel)

private theorem cell1247 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10078073 / 10000 : ℚ) : ℝ) ((2531857 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1247 point1248 36 851 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1247, right1247]
    decide +kernel

private theorem left1248 :
    midRow6.midSum true 1210 38 = 2773227705181339479126156610250391813586237524 := by
  exact ShortRow.mid_forward left1247 (k := 1247) (by decide) (by decide +kernel)

private theorem right1248 :
    midRow6.midSum false 1249 850 = -2112492703859817752053664932916513734263302552 := by
  exact ShortRow.mid_backward (k := 1248) (i := 850) right1247 (by decide +kernel)

private theorem cell1248 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2531857 / 2500 : ℚ) : ℝ) ((10177029 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1248 point1249 37 850 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1248, right1248]
    decide +kernel

private theorem left1249 :
    midRow6.midSum true 1210 39 = 2840943149135042287764748499454795448445202552 := by
  exact ShortRow.mid_forward left1248 (k := 1248) (by decide) (by decide +kernel)

private theorem right1249 :
    midRow6.midSum false 1250 849 = -2089916221434522853105680093723504691143852752 := by
  exact ShortRow.mid_backward (k := 1249) (i := 849) right1248 (by decide +kernel)

private theorem cell1249 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10177029 / 10000 : ℚ) : ℝ) ((5113439 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1249 point1250 38 849 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1249, right1249]
    decide +kernel

private theorem left1250 :
    midRow6.midSum true 1210 40 = 2908426888570553799690077962482072834021902864 := by
  exact ShortRow.mid_forward left1249 (k := 1249) (by decide) (by decide +kernel)

private theorem right1250 :
    midRow6.midSum false 1251 848 = -2067416663105216633922883582975168687401076828 := by
  exact ShortRow.mid_backward (k := 1250) (i := 848) right1249 (by decide +kernel)

private theorem cell1250 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5113439 / 5000 : ℚ) : ℝ) ((411079 / 400 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1250 point1251 39 848 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1250, right1250]
    decide +kernel

private theorem left1251 :
    midRow6.midSum true 1210 41 = 2975673418935811938594302296888225021293746916 := by
  exact ShortRow.mid_forward left1250 (k := 1250) (by decide) (by decide +kernel)

private theorem right1251 :
    midRow6.midSum false 1252 847 = -2044996177053824457893279716179481621113007660 := by
  exact ShortRow.mid_backward (k := 1251) (i := 847) right1250 (by decide +kernel)

private theorem cell1251 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((411079 / 400 : ℚ) : ℝ) ((5163661 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1251 point1252 40 847 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1251, right1251]
    decide +kernel

private theorem left1252 :
    midRow6.midSum true 1210 42 = 3042680091061634247207205780197350402465461028 := by
  exact ShortRow.mid_forward left1251 (k := 1251) (by decide) (by decide +kernel)

private theorem right1252 :
    midRow6.midSum false 1253 846 = -2022655972472994950715805476998544847755281536 := by
  exact ShortRow.mid_backward (k := 1252) (i := 846) right1251 (by decide +kernel)

private theorem cell1252 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5163661 / 5000 : ℚ) : ℝ) ((10377921 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1252 point1253 41 846 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1252, right1252]
    decide +kernel

private theorem left1253 :
    midRow6.midSum true 1210 43 = 3109441841637571486574479445531013923854136036 := by
  exact ShortRow.mid_forward left1252 (k := 1252) (by decide) (by decide +kernel)

private theorem right1253 :
    midRow6.midSum false 1254 845 = -2000397277484002744747738831543319900783442456 := by
  exact ShortRow.mid_backward (k := 1253) (i := 845) right1252 (by decide +kernel)

private theorem cell1253 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10377921 / 10000 : ℚ) : ℝ) ((2607193 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1253 point1254 42 845 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1253, right1253]
    decide +kernel

private theorem left1254 :
    midRow6.midSum true 1210 44 = 3175953880348330091645153334009778695343734196 := by
  exact ShortRow.mid_forward left1253 (k := 1253) (by decide) (by decide +kernel)

private theorem right1254 :
    midRow6.midSum false 1255 844 = -1978221825983271924345188461480377510402147348 := by
  exact ShortRow.mid_backward (k := 1254) (i := 844) right1253 (by decide +kernel)

private theorem cell1254 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2607193 / 2500 : ℚ) : ℝ) ((2619969 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_6_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_6_prefix le_rfl)) point1254 point1255 43 844 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1254, right1254]
    decide +kernel

/-- The two endpoint tests on each cell of row 6 give the continuous
comparison from 998.0097 through 1047.9876. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1245_through_1255 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 998.0097 1047.9876 := by
  have h := cell1245 hrh
  have h := h.join (cell1246 hrh)
  have h := h.join (cell1247 hrh)
  have h := h.join (cell1248 hrh)
  have h := h.join (cell1249 hrh)
  have h := h.join (cell1250 hrh)
  have h := h.join (cell1251 hrh)
  have h := h.join (cell1252 hrh)
  have h := h.join (cell1253 hrh)
  have h := h.join (cell1254 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
