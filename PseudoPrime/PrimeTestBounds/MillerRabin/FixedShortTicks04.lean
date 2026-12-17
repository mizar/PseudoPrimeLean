/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 49 through 64 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1122315, the weighted sieve and higher powers
give a lower tick at 1160391 and the corrected bounds at cutoffs 49 through 64.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_04 (h : PsiTick 1122315 1122292870195515552) :
    PsiTick 1160391 1160265509858327634 ∧
      CorrectedBoundary 1125188 156 ∧
      CorrectedBoundary 1127852 139 ∧
      CorrectedBoundary 1130463 84 ∧
      CorrectedBoundary 1133056 (-7) ∧
      CorrectedBoundary 1135663 (-34) ∧
      CorrectedBoundary 1138212 16 ∧
      CorrectedBoundary 1140621 91 ∧
      CorrectedBoundary 1142865 122 ∧
      CorrectedBoundary 1144991 153 ∧
      CorrectedBoundary 1147000 231 ∧
      CorrectedBoundary 1149004 278 ∧
      CorrectedBoundary 1151043 214 ∧
      CorrectedBoundary 1153240 180 ∧
      CorrectedBoundary 1155565 317 ∧
      CorrectedBoundary 1157828 124 ∧ CorrectedBoundary 1160391 118 := by
  have h :=
    h.step 1125188 1125023584029970999 2730713834455447 0 (.zero (by decide)) (by decide +kernel)
  have h49 : CorrectedBoundary 1125188 156 :=
    h.boundary 1060748792127523 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1125188)
  have d := d.addTrial 1061 2 (by decide +kernel)
  have h :=
    h.step 1127852 1127706004027694064 2675453030619720 6966967103345 (d.extend (by decide))
      (by decide +kernel)
  have h50 : CorrectedBoundary 1127852 139 :=
    h.boundary 1062003766471663 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1127852)
  have d := d.addTrial 1063 2 (by decide +kernel)
  have h :=
    h.step 1130463 1130374932397484856 2661959519509072 6968850281720 (d.extend (by decide))
      (by decide +kernel)
  have h51 : CorrectedBoundary 1130463 84 :=
    h.boundary 1063232335851388 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1133056 1133065215661589602 2690283264104746 0 (.zero (by decide)) (by decide +kernel)
  have h52 : CorrectedBoundary 1133056 (-7) :=
    h.boundary 1064451501948304 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1135663 1135700171075521990 2634955413932388 0 (.zero (by decide)) (by decide +kernel)
  have h53 : CorrectedBoundary 1135663 (-34) :=
    h.boundary 1065675372709720 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1138212 1138196112069201969 2495940993679979 0 (.zero (by decide)) (by decide +kernel)
  have h54 : CorrectedBoundary 1138212 16 :=
    h.boundary 1066870188917095 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1140621 1140525098585450439 2328986516248470 0 (.zero (by decide)) (by decide +kernel)
  have h55 : CorrectedBoundary 1140621 91 :=
    h.boundary 1067998595504694 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1140621)
  have d := d.addTrial 1069 2 (by decide +kernel)
  have h :=
    h.step 1142865 1142735862076550938 2203789012805694 6974478294805 (d.extend (by decide))
      (by decide +kernel)
  have h56 : CorrectedBoundary 1142865 122 :=
    h.boundary 1069048642485457 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1144991 1144828357541453650 2092495464902712 0 (.zero (by decide)) (by decide +kernel)
  have h57 : CorrectedBoundary 1144991 153 :=
    h.boundary 1070042522519549 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1147000 1146753704199479123 1925346658025473 0 (.zero (by decide)) (by decide +kernel)
  have h58 : CorrectedBoundary 1147000 231 :=
    h.boundary 1070980858839223 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1149004 1148707192902116101 1953488702636978 0 (.zero (by decide)) (by decide +kernel)
  have h59 : CorrectedBoundary 1149004 278 :=
    h.boundary 1071916041488324 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1151043 1150814443799473762 2107250897357661 0 (.zero (by decide)) (by decide +kernel)
  have h60 : CorrectedBoundary 1151043 214 :=
    h.boundary 1072866720520307 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1153240 1153047581148281753 2233137348807991 0 (.zero (by decide)) (by decide +kernel)
  have h61 : CorrectedBoundary 1153240 180 :=
    h.boundary 1073890124733438 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1155565 1155225193337723364 2177612189441611 0 (.zero (by decide)) (by decide +kernel)
  have h62 : CorrectedBoundary 1155565 317 :=
    h.boundary 1074972092661014 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1157828 1157696294811350577 2471101473627213 0 (.zero (by decide)) (by decide +kernel)
  have h63 : CorrectedBoundary 1157828 124 :=
    h.boundary 1076024163297460 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1160391 1160265509858327634 2569215046977057 0 (.zero (by decide)) (by decide +kernel)
  have h64 : CorrectedBoundary 1160391 118 :=
    h.boundary 1077214463326593 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact ⟨h, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
