/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeShort
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientProof
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedControlLookup
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Exact negative costs of the first 1024 spline cells

Of the initial cells, 1001 lie in runs with uniform coefficient and curvature signs.
Only 23 cells need direct evaluation, including the joins at subdivided parents.
-/

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the local controls at cell 0 through the final right join. -/
private theorem prefix_cost_0 :
    refinedNegIntBlock 0 3 (refinedLocalControls (checkedCoeffTable 0 7) 0) =
      (29477894929179057913856, 0, 6729721161580300734662967296) := by
  decide +kernel

/-- Transfer the direct integer check at cell 0 to the rational costs. -/
private theorem negative_exception_0 :
    refinedNegBudgetSums 0 3 =
      refinedNegDecode (29477894929179057913856, 0, 6729721161580300734662967296) := by
  exact (checked_neg_budget 0 3).trans (congrArg refinedNegDecode prefix_cost_0)

/-- Recover the ordinary costs starting at cell 3 by signed endpoint differences. -/
private theorem negative_ordinary_3 :
    refinedNegBudgetSums 3 3 =
      refinedNegDecode (16243390881410750119936, 0, 18551181953640773481974988800) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Check the local controls at cell 6 through the final right join. -/
private theorem prefix_cost_6 :
    refinedNegIntBlock 6 4 (refinedLocalControls (checkedCoeffTable 3 8) 3) =
      (80426412359315124829418, 0, 23688357593032055359140834304) := by
  decide +kernel

/-- Transfer the direct integer check at cell 6 to the rational costs. -/
private theorem negative_exception_6 :
    refinedNegBudgetSums 6 4 =
      refinedNegDecode (80426412359315124829418, 0, 23688357593032055359140834304) := by
  exact (checked_neg_budget 6 4).trans (congrArg refinedNegDecode prefix_cost_6)

/-- Recover the ordinary costs starting at cell 10 by signed endpoint differences. -/
private theorem negative_ordinary_10 :
    refinedNegBudgetSums 10 1 =
      refinedNegDecode (2681280996407282614272, 0, 25298629637608903987597148160) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Check the local controls at cell 11 through the final right join. -/
private theorem prefix_cost_11 :
    refinedNegIntBlock 11 1 (refinedLocalControls (checkedCoeffTable 8 5) 8) =
      (1015259577541853233152, 0, 37122057861287571283909804032) := by
  decide +kernel

/-- Transfer the direct integer check at cell 11 to the rational costs. -/
private theorem negative_exception_11 :
    refinedNegBudgetSums 11 1 =
      refinedNegDecode (1015259577541853233152, 0, 37122057861287571283909804032) := by
  exact (checked_neg_budget 11 1).trans (congrArg refinedNegDecode prefix_cost_11)

/-- Recover the ordinary costs starting at cell 12 by signed endpoint differences. -/
private theorem negative_ordinary_12 :
    refinedNegBudgetSums 12 13 =
      refinedNegDecode (154986818880194237693952, 0, 1108608149660841234102812147712) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Check the local controls at cell 25 through the final right join. -/
private theorem prefix_cost_25 :
    refinedNegIntBlock 25 4 (refinedLocalControls (checkedCoeffTable 22 8) 22) =
      (171667818693897460275328, 105013774013327077212928, 94241095589128909238160081664) := by
  decide +kernel

/-- Transfer the direct integer check at cell 25 to the rational costs. -/
private theorem negative_exception_25 :
    refinedNegBudgetSums 25 4 =
      refinedNegDecode
        (171667818693897460275328, 105013774013327077212928, 94241095589128909238160081664) := by
  exact (checked_neg_budget 25 4).trans (congrArg refinedNegDecode prefix_cost_25)

/-- Recover the ordinary costs starting at cell 29 by signed endpoint differences. -/
private theorem negative_ordinary_29 :
    refinedNegBudgetSums 29 103 =
      refinedNegDecode (1072542191571164983918592, 0, 523466150213459783186638935425024) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Check the local controls at cell 132 through the final right join. -/
private theorem prefix_cost_132 :
    refinedNegIntBlock 132 1 (refinedLocalControls (checkedCoeffTable 129 5) 129) =
      (159210972958405394432, 0, 14284508340866806075816075591680) := by
  decide +kernel

/-- Transfer the direct integer check at cell 132 to the rational costs. -/
private theorem negative_exception_132 :
    refinedNegBudgetSums 132 1 =
      refinedNegDecode (159210972958405394432, 0, 14284508340866806075816075591680) := by
  exact (checked_neg_budget 132 1).trans (congrArg refinedNegDecode prefix_cost_132)

/-- Recover the ordinary costs starting at cell 133 by signed endpoint differences. -/
private theorem negative_ordinary_133 :
    refinedNegBudgetSums 133 191 =
      refinedNegDecode (2783236162206107176435712, 0, 3987831988178289438800815933358080) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Check the local controls at cell 324 through the final right join. -/
private theorem prefix_cost_324 :
    refinedNegIntBlock 324 1 (refinedLocalControls (checkedCoeffTable 321 5) 321) =
      (151815170472259534848, 0, 5849802217126434185031295434752) := by
  decide +kernel

/-- Transfer the direct integer check at cell 324 to the rational costs. -/
private theorem negative_exception_324 :
    refinedNegBudgetSums 324 1 =
      refinedNegDecode (151815170472259534848, 0, 5849802217126434185031295434752) := by
  exact (checked_neg_budget 324 1).trans (congrArg refinedNegDecode prefix_cost_324)

/-- Recover the ordinary costs starting at cell 325 by signed endpoint differences. -/
private theorem negative_ordinary_325 :
    refinedNegBudgetSums 325 15 =
      refinedNegDecode (34058307794773912338432, 0, 49031185596699238020541015130112) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Check the local controls at cell 340 through the final right join. -/
private theorem prefix_cost_340 :
    refinedNegIntBlock 340 4 (refinedLocalControls (checkedCoeffTable 337 8) 337) =
      (2381160758272035206430144, 4050570304334891206052480, 1931145271574738341503799532160) := by
  decide +kernel

/-- Transfer the direct integer check at cell 340 to the rational costs. -/
private theorem negative_exception_340 :
    refinedNegBudgetSums 340 4 =
      refinedNegDecode
        (2381160758272035206430144, 4050570304334891206052480,
          1931145271574738341503799532160) := by
  exact (checked_neg_budget 340 4).trans (congrArg refinedNegDecode prefix_cost_340)

/-- Recover the ordinary costs starting at cell 344 by signed endpoint differences. -/
private theorem negative_ordinary_344 :
    refinedNegBudgetSums 344 576 =
      refinedNegDecode (7037848476263127480926208, 0, 37039858058388655397656742288424960) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Check the local controls at cell 920 through the final right join. -/
private theorem prefix_cost_920 :
    refinedNegIntBlock 920 1 (refinedLocalControls (checkedCoeffTable 917 5) 917) =
      (20239473060736843776, 0, 6162592719277968412633057984512) := by
  decide +kernel

/-- Transfer the direct integer check at cell 920 to the rational costs. -/
private theorem negative_exception_920 :
    refinedNegBudgetSums 920 1 =
      refinedNegDecode (20239473060736843776, 0, 6162592719277968412633057984512) := by
  exact (checked_neg_budget 920 1).trans (congrArg refinedNegDecode prefix_cost_920)

/-- Recover the ordinary costs starting at cell 921 by signed endpoint differences. -/
private theorem negative_ordinary_921 :
    refinedNegBudgetSums 921 11 =
      refinedNegDecode (2552475676526985265152, 0, 38502310377465526742171756003328) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Check the local controls at cell 932 through the final right join. -/
private theorem prefix_cost_932 :
    refinedNegIntBlock 932 4 (refinedLocalControls (checkedCoeffTable 929 8) 929) =
      (2960655917371460706908892, 45642249199834631531184, 1459697048422733220138570459552) := by
  decide +kernel

/-- Transfer the direct integer check at cell 932 to the rational costs. -/
private theorem negative_exception_932 :
    refinedNegBudgetSums 932 4 =
      refinedNegDecode
        (2960655917371460706908892, 45642249199834631531184, 1459697048422733220138570459552) := by
  exact (checked_neg_budget 932 4).trans (congrArg refinedNegDecode prefix_cost_932)

/-- Recover the ordinary costs starting at cell 936 by signed endpoint differences. -/
private theorem negative_ordinary_936 :
    refinedNegBudgetSums 936 88 =
      refinedNegDecode (63100883891688193818624, 0, 582073383258548338956839719796736) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Exact curvature, jump and mass costs for the first 1024 negative-side cells. -/
public theorem negative_prefix_1024 :
    refinedNegBudgetSums 0 1024 =
      refinedNegDecode
        (16791985314981321814494726, 4201226327548052914796592,
          42251765060803843523347060705112864) := by
  exact
    (refined_neg_budget_join (start := 0) (m := 133) (n := 891)
          (refined_neg_budget_join (start := 0) (m := 11) (n := 122)
            (refined_neg_budget_join (start := 0) (m := 6) (n := 5)
              (refined_neg_budget_join (start := 0) (m := 3) (n := 3) negative_exception_0
                negative_ordinary_3)
              (refined_neg_budget_join (start := 6) (m := 4) (n := 1) negative_exception_6
                negative_ordinary_10))
            (refined_neg_budget_join (start := 11) (m := 14) (n := 108)
              (refined_neg_budget_join (start := 11) (m := 1) (n := 13) negative_exception_11
                negative_ordinary_12)
              (refined_neg_budget_join (start := 25) (m := 4) (n := 104) negative_exception_25
                (refined_neg_budget_join (start := 29) (m := 103) (n := 1) negative_ordinary_29
                  negative_exception_132))))
          (refined_neg_budget_join (start := 133) (m := 211) (n := 680)
            (refined_neg_budget_join (start := 133) (m := 192) (n := 19)
              (refined_neg_budget_join (start := 133) (m := 191) (n := 1) negative_ordinary_133
                negative_exception_324)
              (refined_neg_budget_join (start := 325) (m := 15) (n := 4) negative_ordinary_325
                negative_exception_340))
            (refined_neg_budget_join (start := 344) (m := 577) (n := 103)
              (refined_neg_budget_join (start := 344) (m := 576) (n := 1) negative_ordinary_344
                negative_exception_920)
              (refined_neg_budget_join (start := 921) (m := 11) (n := 92) negative_ordinary_921
                (refined_neg_budget_join (start := 932) (m := 4) (n := 88) negative_exception_932
                  negative_ordinary_936))))).trans
      (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
