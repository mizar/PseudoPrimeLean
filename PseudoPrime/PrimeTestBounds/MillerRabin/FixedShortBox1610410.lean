/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow21

/-! # Fixed cuts from 1610410 to 1680912 on row 24 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1429 :
    midRow24.midSum true 1210 219 = 95284879307953799430319113513673360990689351020 := by
  decide +kernel

private theorem right1429 :
    midRow24.midSum false 1430 669 = -13820836918385107425756654948918353413584727800 := by
  decide +kernel

private theorem cell1610410 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((49380727 / 20000 : ℚ) : ℝ) ((247262943 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1610410 21 (634509653 / 500000) (1269019307 / 1000000) (714599967 / 50000000)
      (1429199939 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1610410 (151) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1429 218 669 (49380727 / 20000) (247262943 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1429, right1429]
  decide +kernel

private theorem cell1615154 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((247262943 / 100000 : ℚ) : ℝ) ((123809373 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1615154 21 (1270887091 / 1000000) (317721773 / 250000) (357373521 / 25000000)
      (1429494089 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1615154 (217) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1429 218 669 (247262943 / 100000) (123809373 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1429, right1429]
  decide +kernel

private theorem cell1619858 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((123809373 / 50000 : ℚ) : ℝ) ((12398877 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1619858 21 (636368211 / 500000) (1272736423 / 1000000) (714892451 / 50000000)
      (1429784907 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1619858 (206) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1429 218 669 (123809373 / 50000) (12398877 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1429, right1429]
  decide +kernel

private theorem left1430 :
    midRow24.midSum true 1210 220 = 95744577598260446779109564177622722846096808220 := by
  exact ShortRow.mid_forward left1429 (k := 1429) (by decide) (by decide +kernel)

private theorem right1430 :
    midRow24.midSum false 1431 668 = -13667589302599695696205989133024087439810828588 := by
  exact ShortRow.mid_backward (k := 1430) (i := 668) right1429 (by decide +kernel)

private theorem cell1624608 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12398877 / 5000 : ℚ) : ℝ) ((62084273 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1624608 21 (637300557 / 500000) (254920223 / 200000) (1430077709 / 100000000)
      (715038857 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1624608 (208) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1430 219 668 (12398877 / 5000) (62084273 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1430, right1430]
  decide +kernel

private theorem cell1629376 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((62084273 / 25000 : ℚ) : ℝ) ((12435739 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1629376 21 (319117533 / 250000) (1276470133 / 1000000) (286074153 / 20000000)
      (143037077 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1629376 (21) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1430 219 668 (62084273 / 25000) (12435739 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1430, right1430]
  decide +kernel

private theorem cell1634392 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12435739 / 5000 : ℚ) : ℝ) ((124548919 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1634392 21 (159804177 / 125000) (1278433417 / 1000000) (71533907 / 5000000)
      (286135629 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1634392 (-44) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1430 219 668 (12435739 / 5000) (124548919 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1430, right1430]
  decide +kernel

private theorem cell1639486 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((124548919 / 50000 : ℚ) : ℝ) ((124730079 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1639486 21 (320106037 / 250000) (1280424149 / 1000000) (1430989331 / 100000000)
      (178873667 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1639486 (152) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1430 219 668 (124548919 / 50000) (124730079 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1430, right1430]
  decide +kernel

private theorem left1431 :
    midRow24.midSum true 1210 221 = 96202570069726146764361087601049613209843907740 := by
  exact ShortRow.mid_forward left1430 (k := 1430) (by decide) (by decide +kernel)

private theorem right1431 :
    midRow24.midSum false 1432 667 = -13514912001077185617089263121147827289232491572 := by
  exact ShortRow.mid_backward (k := 1431) (i := 667) right1430 (by decide +kernel)

private theorem cell1644313 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((124730079 / 50000 : ℚ) : ℝ) ((31227173 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1644313 21 (256461537 / 200000) (641153843 / 500000) (35782083 / 2500000)
      (57251333 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1644313 (177) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1431 220 667 (124730079 / 50000) (31227173 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1431, right1431]
  decide +kernel

private theorem cell1649078 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((31227173 / 12500 : ℚ) : ℝ) ((250157859 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1649078 21 (1284164319 / 1000000) (8026027 / 6250) (89473293 / 6250000)
      (1431572693 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1649078 (315) := (fixedShort_ticks_13 psiTick_after_12).2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1431 220 667 (31227173 / 12500) (250157859 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1431, right1431]
  decide +kernel

private theorem cell1653627 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((250157859 / 100000 : ℚ) : ℝ) ((50102283 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1653627 21 (128593429 / 100000) (1285934291 / 1000000) (1431848159 / 100000000)
      (357962041 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1653627 (133) := (fixedShort_ticks_13 psiTick_after_12).2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1431 220 667 (250157859 / 100000) (50102283 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1431, right1431]
  decide +kernel

private theorem left1432 :
    midRow24.midSum true 1210 222 = 96658822972437193322911316334705587728277432032 := by
  exact ShortRow.mid_forward left1431 (k := 1431) (by decide) (by decide +kernel)

private theorem right1432 :
    midRow24.midSum false 1433 666 = -13362814581350701726154946802339390945667169528 := by
  exact ShortRow.mid_backward (k := 1432) (i := 666) right1431 (by decide +kernel)

private theorem cell1658357 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((50102283 / 20000 : ℚ) : ℝ) ((125430211 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1658357 21 (1287772107 / 1000000) (321943027 / 250000) (1432133789 / 100000000)
      (716066897 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1658357 (125) := (fixedShort_ticks_13 psiTick_after_12).2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1432 221 666 (50102283 / 20000) (125430211 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1432, right1432]
  decide +kernel

private theorem cell1663032 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((125430211 / 50000 : ℚ) : ℝ) ((6280033 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1663032 21 (64479299 / 50000) (1289585981 / 1000000) (716207649 / 50000000)
      (1432415303 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1663032 (146) := (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1432 221 666 (125430211 / 50000) (6280033 / 2500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1432, right1432]
  decide +kernel

private theorem cell1667606 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6280033 / 2500 : ℚ) : ℝ) ((25153259 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1667606 21 (1291358199 / 1000000) (6456791 / 5000) (35817249 / 2500000)
      (286537993 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1667606 (177) := (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1432 221 666 (6280033 / 2500) (25153259 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1432, right1432]
  decide +kernel

private theorem cell1672056 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((25153259 / 10000 : ℚ) : ℝ) ((125931589 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1672056 21 (1293080043 / 1000000) (323270011 / 250000) (716478227 / 50000000)
      (1432956459 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1672056 (106) := (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1432 221 666 (25153259 / 10000) (125931589 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1432, right1432]
  decide +kernel

private theorem left1433 :
    midRow24.midSum true 1210 223 = 97113307359036553106601220504324366128835919356 := by
  exact ShortRow.mid_forward left1432 (k := 1432) (by decide) (by decide +kernel)

private theorem right1433 :
    midRow24.midSum false 1434 665 = -13211306692539255123601902599094573667596887596 := by
  exact ShortRow.mid_backward (k := 1433) (i := 665) right1432 (by decide +kernel)

private theorem cell1676503 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((125931589 / 50000 : ℚ) : ℝ) ((63047629 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1676503 21 (1294798439 / 1000000) (32369961 / 25000) (1433222061 / 100000000)
      (716611033 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1676503 (54) := (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1433 222 665 (125931589 / 50000) (63047629 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1433, right1433]
  decide +kernel

private theorem cell1680912 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((63047629 / 25000 : ℚ) : ℝ) ((252523 / 100 : ℚ) : ℝ) := by
  have h :=
    cut_window 1680912 21 (1296499903 / 1000000) (20257811 / 15625) (44796397 / 3125000)
      (1433484709 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1680912 (-95) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1433 222 665 (63047629 / 25000) (252523 / 100) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1433, right1433]
  decide +kernel

/-- The fixed cuts on row 24 cover the closed interval from
2469.03635 to 2525.23. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1610410 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2469.03635 2525.23 := by
  have h := cell1610410 hrh
  have h := h.join (cell1615154 hrh)
  have h := h.join (cell1619858 hrh)
  have h := h.join (cell1624608 hrh)
  have h := h.join (cell1629376 hrh)
  have h := h.join (cell1634392 hrh)
  have h := h.join (cell1639486 hrh)
  have h := h.join (cell1644313 hrh)
  have h := h.join (cell1649078 hrh)
  have h := h.join (cell1653627 hrh)
  have h := h.join (cell1658357 hrh)
  have h := h.join (cell1663032 hrh)
  have h := h.join (cell1667606 hrh)
  have h := h.join (cell1672056 hrh)
  have h := h.join (cell1676503 hrh)
  have h := h.join (cell1680912 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
