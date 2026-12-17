/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix05
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow05

/-! # Moving comparisons on row 5 from knot 1235 through 1245 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1235 : ArcPoint 1235 (4752289 / 5000) (48058302393 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1236 : ArcPoint 1236 (9551073 / 10000) (12074798909 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1237 : ArcPoint 1237 (9597799 / 10000) (48541296361 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1238 : ArcPoint 1238 (4822379 / 5000) (24392305311 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1239 : ArcPoint 1239 (605747 / 625) (98058289 / 200000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1240 : ArcPoint 1240 (486969 / 500) (4927490411 / 10000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1241 : ArcPoint 1241 (4893523 / 5000) (9904379119 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1242 : ArcPoint 1242 (9834949 / 10000) (49770125129 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1243 : ArcPoint 1243 (9883091 / 10000) (1250489973 / 2500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1244 : ArcPoint 1244 (9931473 / 10000) (50270323203 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1245 : ArcPoint 1245 (9980097 / 10000) (25261152123 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1235 :
    midRow5.midSum true 1210 25 = 194464493860708893386000186494670565456420960 := by decide +kernel

private theorem right1235 :
    midRow5.midSum false 1236 863 = -231399374622859515961394334671601381547743540 := by
  decide +kernel

private theorem cell1235 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4752289 / 5000 : ℚ) : ℝ) ((9551073 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1235 point1236 24 863 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1235, right1235]
    decide +kernel

private theorem left1236 :
    midRow5.midSum true 1210 26 = 201694848604303969095444106039664851372975904 := by
  exact ShortRow.mid_forward left1235 (k := 1235) (by decide) (by decide +kernel)

private theorem right1236 :
    midRow5.midSum false 1237 862 = -228988693289441917170255279857708898842123924 := by
  exact ShortRow.mid_backward (k := 1236) (i := 862) right1235 (by decide +kernel)

private theorem cell1236 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9551073 / 10000 : ℚ) : ℝ) ((9597799 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1236 point1237 25 862 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1236, right1236]
    decide +kernel

private theorem left1237 :
    midRow5.midSum true 1210 27 = 208902269438977723681648197532826609400698616 := by
  exact ShortRow.mid_forward left1236 (k := 1236) (by decide) (by decide +kernel)

private theorem right1237 :
    midRow5.midSum false 1238 861 = -226585661539069687750185612769554968633535348 := by
  exact ShortRow.mid_backward (k := 1237) (i := 861) right1236 (by decide +kernel)

private theorem cell1237 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9597799 / 10000 : ℚ) : ℝ) ((4822379 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1237 point1238 26 861 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1237, right1237]
    decide +kernel

private theorem left1238 :
    midRow5.midSum true 1210 28 = 216086286175103484400558885021143470258649544 := by
  exact ShortRow.mid_forward left1237 (k := 1237) (by decide) (by decide +kernel)

private theorem right1238 :
    midRow5.midSum false 1239 860 = -224190436159280144977386691853656933107315816 := by
  exact ShortRow.mid_backward (k := 1238) (i := 860) right1237 (by decide +kernel)

private theorem cell1238 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4822379 / 5000 : ℚ) : ℝ) ((605747 / 625 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1238 point1239 27 860 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1238, right1238]
    decide +kernel

private theorem left1239 :
    midRow5.midSum true 1210 29 = 223246430778253707697075828598236725267654432 := by
  exact ShortRow.mid_forward left1238 (k := 1238) (by decide) (by decide +kernel)

private theorem right1239 :
    midRow5.midSum false 1240 859 = -221803173220308722210456363699757191908112036 := by
  exact ShortRow.mid_backward (k := 1239) (i := 859) right1238 (by decide +kernel)

private theorem cell1239 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((605747 / 625 : ℚ) : ℝ) ((486969 / 500 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1239 point1240 28 859 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1239, right1239]
    decide +kernel

private theorem left1240 :
    midRow5.midSum true 1210 30 = 230382237498815721661690263641734133077160876 := by
  exact ShortRow.mid_forward left1239 (k := 1239) (by decide) (by decide +kernel)

private theorem right1240 :
    midRow5.midSum false 1241 858 = -219424028029701657393233931799181116192546356 := by
  exact ShortRow.mid_backward (k := 1240) (i := 858) right1239 (by decide +kernel)

private theorem cell1240 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((486969 / 500 : ℚ) : ℝ) ((4893523 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1240 point1241 29 858 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1240, right1240]
    decide +kernel

private theorem left1241 :
    midRow5.midSum true 1210 31 = 237493242974257053413259464644296584502241300 := by
  exact ShortRow.mid_forward left1240 (k := 1240) (by decide) (by decide +kernel)

private theorem right1241 :
    midRow5.midSum false 1242 857 = -217053155092174800608963867799201789437685384 := by
  exact ShortRow.mid_backward (k := 1241) (i := 857) right1240 (by decide +kernel)

private theorem cell1241 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4893523 / 5000 : ℚ) : ℝ) ((9834949 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1241 point1242 30 857 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1241, right1241]
    decide +kernel

private theorem left1242 :
    midRow5.midSum true 1210 32 = 244578986338553512204956609254339175550708320 := by
  exact ShortRow.mid_forward left1241 (k := 1241) (by decide) (by decide +kernel)

private theorem right1242 :
    midRow5.midSum false 1243 856 = -214690708077462128399238114088487463016994480 := by
  exact ShortRow.mid_backward (k := 1242) (i := 856) right1241 (by decide +kernel)

private theorem cell1242 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9834949 / 10000 : ℚ) : ℝ) ((9883091 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1242 point1243 31 856 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1242, right1242]
    decide +kernel

private theorem left1243 :
    midRow5.midSum true 1210 33 = 251639009344291552102850829771200133502855508 := by
  exact ShortRow.mid_forward left1242 (k := 1242) (by decide) (by decide +kernel)

private theorem right1243 :
    midRow5.midSum false 1244 855 = -212336839782680692833926534682911774819694016 := by
  exact ShortRow.mid_backward (k := 1243) (i := 855) right1242 (by decide +kernel)

private theorem cell1243 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9883091 / 10000 : ℚ) : ℝ) ((9931473 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1243 point1244 32 855 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1243, right1243]
    decide +kernel

private theorem left1244 :
    midRow5.midSum true 1210 34 = 258672856467722267125139765448298894783884232 := by
  exact ShortRow.mid_forward left1243 (k := 1243) (by decide) (by decide +kernel)

private theorem right1244 :
    midRow5.midSum false 1245 854 = -209991702095301342885412494215090416853742896 := by
  exact ShortRow.mid_backward (k := 1244) (i := 854) right1243 (by decide +kernel)

private theorem cell1244 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9931473 / 10000 : ℚ) : ℝ) ((9980097 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_5_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_5_prefix le_rfl)) point1244 point1245 33 854 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1244, right1244]
    decide +kernel

/-- The two endpoint tests on each cell of row 5 give the continuous
comparison from 950.4578 through 998.0097. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1235_through_1245 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 950.4578 998.0097 := by
  have h := cell1235 hrh
  have h := h.join (cell1236 hrh)
  have h := h.join (cell1237 hrh)
  have h := h.join (cell1238 hrh)
  have h := h.join (cell1239 hrh)
  have h := h.join (cell1240 hrh)
  have h := h.join (cell1241 hrh)
  have h := h.join (cell1242 hrh)
  have h := h.join (cell1243 hrh)
  have h := h.join (cell1244 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
