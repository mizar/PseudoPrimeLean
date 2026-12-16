/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks01
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks02
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks03
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks04
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks05
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks06
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks07
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks08
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks09
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks10
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks11
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks12
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks13
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks14
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks15
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks16
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks17
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks18
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks19
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks20
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks21
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks22
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks23
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks24
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks26
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks27
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks28
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks29
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks30
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks31
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks32
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks33
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks34
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks35
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks36

/-! # Prefix ticks linking the corrected boundary blocks -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Block 1 extends the certified lower tick to 1037987.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_01 : PsiTick 1037987 1037939193586537744 := by
  exact (fixedShort_ticks_01 psiTick_million).1

/-- Block 2 extends the certified lower tick to 1075248.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_02 : PsiTick 1075248 1074849497122725428 := by
  exact (fixedShort_ticks_02 psiTick_after_01).1

/-- Block 3 extends the certified lower tick to 1122315.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_03 : PsiTick 1122315 1122292870195515552 := by
  exact (fixedShort_ticks_03 psiTick_after_02).1

/-- Block 4 extends the certified lower tick to 1160391.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_04 : PsiTick 1160391 1160265509858327634 := by
  exact (fixedShort_ticks_04 psiTick_after_03).1

/-- Block 5 extends the certified lower tick to 1218204.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_05 : PsiTick 1218204 1218534937010015490 := by
  exact (fixedShort_ticks_05 psiTick_after_04).1

/-- Block 6 extends the certified lower tick to 1268697.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_06 : PsiTick 1268697 1268898758982495259 := by
  exact (fixedShort_ticks_06 psiTick_after_05).1

/-- Block 7 extends the certified lower tick to 1325038.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_07 : PsiTick 1325038 1325176886722372620 := by
  exact (fixedShort_ticks_07 psiTick_after_06).1

/-- Block 8 extends the certified lower tick to 1385265.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_08 : PsiTick 1385265 1385134887645981200 := by
  exact (fixedShort_ticks_08 psiTick_after_07).1

/-- Block 9 extends the certified lower tick to 1436634.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_09 : PsiTick 1436634 1436700391873994395 := by
  exact (fixedShort_ticks_09 psiTick_after_08).1

/-- Block 10 extends the certified lower tick to 1508804.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_10 : PsiTick 1508804 1509337161589494501 := by
  exact (fixedShort_ticks_10 psiTick_after_09).1

/-- Block 11 extends the certified lower tick to 1571047.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_11 : PsiTick 1571047 1571141496501463908 := by
  exact (fixedShort_ticks_11 psiTick_after_10).1

/-- Block 12 extends the certified lower tick to 1644313.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_12 : PsiTick 1644313 1644087165520233812 := by
  exact (fixedShort_ticks_12 psiTick_after_11).1

/-- Block 13 extends the certified lower tick to 1711680.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_13 : PsiTick 1711680 1711688914178444801 := by
  exact (fixedShort_ticks_13 psiTick_after_12).1

/-- Block 14 extends the certified lower tick to 1781438.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_14 : PsiTick 1781438 1781020204318105842 := by
  exact (fixedShort_ticks_14 psiTick_after_13).1

/-- Block 15 extends the certified lower tick to 1862659.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_15 : PsiTick 1862659 1862575314373264618 := by
  exact (fixedShort_ticks_15 psiTick_after_14).1

/-- Block 16 extends the certified lower tick to 1938543.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_16 : PsiTick 1938543 1938705119090867102 := by
  exact (fixedShort_ticks_16 psiTick_after_15).1

/-- Block 17 extends the certified lower tick to 2038536.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_17 : PsiTick 2038536 2038979329301109804 := by
  exact (fixedShort_ticks_17 psiTick_after_16).1

/-- Block 18 extends the certified lower tick to 2124410.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_18 : PsiTick 2124410 2124544729348409531 := by
  exact (fixedShort_ticks_18 psiTick_after_17).1

/-- Block 19 extends the certified lower tick to 2235216.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_19 : PsiTick 2235216 2235295464398857598 := by
  exact (fixedShort_ticks_19 psiTick_after_18).1

/-- Block 20 extends the certified lower tick to 2331929.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_20 : PsiTick 2331929 2331689594491100944 := by
  exact (fixedShort_ticks_20 psiTick_after_19).1

/-- Block 21 extends the certified lower tick to 2442434.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_21 : PsiTick 2442434 2441911387976275610 := by
  exact (fixedShort_ticks_21 psiTick_after_20).1

/-- Block 22 extends the certified lower tick to 2547524.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_22 : PsiTick 2547524 2546936612088884084 := by
  exact (fixedShort_ticks_22 psiTick_after_21).1

/-- Block 23 extends the certified lower tick to 2656726.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_23 : PsiTick 2656726 2656828492958450698 := by
  exact (fixedShort_ticks_23 psiTick_after_22).1

/-- Block 24 extends the certified lower tick to 2789333.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_24 : PsiTick 2789333 2789039134045520585 := by
  exact (fixedShort_ticks_24 psiTick_after_23).1

/-- Block 25 extends the certified lower tick to 2911775.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_25 : PsiTick 2911775 2911906364024138067 := by
  exact (fixedShort_ticks_25 psiTick_after_24).1

/-- Block 26 extends the certified lower tick to 3060919.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_26 : PsiTick 3060919 3060344452773379773 := by
  exact (fixedShort_ticks_26 psiTick_after_25).1

/-- Block 27 extends the certified lower tick to 3184825.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_27 : PsiTick 3184825 3184763043616905872 := by
  exact (fixedShort_ticks_27 psiTick_after_26).1

/-- Block 28 extends the certified lower tick to 3361557.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_28 : PsiTick 3361557 3361614193102945868 := by
  exact (fixedShort_ticks_28 psiTick_after_27).1

/-- Block 29 extends the certified lower tick to 3514225.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_29 : PsiTick 3514225 3514073304123554501 := by
  exact (fixedShort_ticks_29 psiTick_after_28).1

/-- Block 30 extends the certified lower tick to 3691932.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_30 : PsiTick 3691932 3691723078652116544 := by
  exact (fixedShort_ticks_30 psiTick_after_29).1

/-- Block 31 extends the certified lower tick to 3853436.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_31 : PsiTick 3853436 3853543253070571792 := by
  exact (fixedShort_ticks_31 psiTick_after_30).1

/-- Block 32 extends the certified lower tick to 4055245.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_32 : PsiTick 4055245 4055380954490094392 := by
  exact (fixedShort_ticks_32 psiTick_after_31).1

/-- Block 33 extends the certified lower tick to 4240331.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_33 : PsiTick 4240331 4240134373074206076 := by
  exact (fixedShort_ticks_33 psiTick_after_32).1

/-- Block 34 extends the certified lower tick to 4451742.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_34 : PsiTick 4451742 4451733977272645091 := by
  exact (fixedShort_ticks_34 psiTick_after_33).1

/-- Block 35 extends the certified lower tick to 4661893.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_35 : PsiTick 4661893 4661373364605027074 := by
  exact (fixedShort_ticks_35 psiTick_after_34).1

/-- Block 36 extends the certified lower tick to 4836374.
Take the outgoing component to initialize the next comparison. -/
theorem psiTick_after_36 : PsiTick 4836374 4836095240067304528 := by
  exact (fixedShort_ticks_36 psiTick_after_35).1

end PseudoPrime.PrimeTestBounds.MillerRabin
