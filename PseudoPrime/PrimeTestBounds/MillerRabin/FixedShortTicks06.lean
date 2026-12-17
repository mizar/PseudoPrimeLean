/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 81 through 96 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1218204, the weighted sieve and higher powers
give a lower tick at 1268697 and the corrected bounds at cutoffs 81 through 96.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_06 (h : PsiTick 1218204 1218534937010015490) :
    PsiTick 1268697 1268898758982495259 ∧
      CorrectedBoundary 1222126 (-199) ∧
      CorrectedBoundary 1225906 (-169) ∧
      CorrectedBoundary 1229611 (-203) ∧
      CorrectedBoundary 1233302 (-81) ∧
      CorrectedBoundary 1236800 139 ∧
      CorrectedBoundary 1239992 70 ∧
      CorrectedBoundary 1243192 171 ∧
      CorrectedBoundary 1246207 206 ∧
      CorrectedBoundary 1249107 (-31) ∧
      CorrectedBoundary 1252184 21 ∧
      CorrectedBoundary 1255112 65 ∧
      CorrectedBoundary 1257899 33 ∧
      CorrectedBoundary 1260626 (-65) ∧
      CorrectedBoundary 1263361 (-113) ∧
      CorrectedBoundary 1266045 (-137) ∧ CorrectedBoundary 1268697 (-178) := by
  have h :=
    h.step 1222126 1222346869195427408 3811932185411918 0 (.zero (by decide)) (by decide +kernel)
  have h81 : CorrectedBoundary 1222126 (-199) :=
    h.boundary 1105498530075912 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1222126)
  have d := d.addTrial 107 3 (by decide +kernel)
  have h :=
    h.step 1225906 1226094251839469710 3742709815485754 4672828556548 (d.extend (by decide))
      (by decide +kernel)
  have h82 : CorrectedBoundary 1225906 (-169) :=
    h.boundary 1107206846077101 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1229611 1229837777526278592 3743525686808882 0 (.zero (by decide)) (by decide +kernel)
  have h83 : CorrectedBoundary 1229611 (-203) :=
    h.boundary 1108878712934828 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1229611)
  have d := d.addTrial 1109 2 (by decide +kernel)
  have h :=
    h.step 1233302 1233392780116414305 3547991378511103 7011211624610 (d.extend (by decide))
      (by decide +kernel)
  have h84 : CorrectedBoundary 1233302 (-81) :=
    h.boundary 1110541759683084 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1236800 1236646957931365948 3254177814951643 0 (.zero (by decide)) (by decide +kernel)
  have h85 : CorrectedBoundary 1236800 139 :=
    h.boundary 1112115101956627 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1239992 1239915792254123634 3268834322757686 0 (.zero (by decide)) (by decide +kernel)
  have h86 : CorrectedBoundary 1239992 70 :=
    h.boundary 1113549280454170 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1243192 1243002805934912353 3087013680788719 0 (.zero (by decide)) (by decide +kernel)
  have h87 : CorrectedBoundary 1243192 171 :=
    h.boundary 1114985201695520 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1246207 1245978088887497966 2975282952585613 0 (.zero (by decide)) (by decide +kernel)
  have h88 : CorrectedBoundary 1246207 206 :=
    h.boundary 1116336418827227 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1246207)
  have d := d.addTrial 1117 2 (by decide +kernel)
  have h :=
    h.step 1249107 1249143371288747267 3158264005638964 7018395610337 (d.extend (by decide))
      (by decide +kernel)
  have h89 : CorrectedBoundary 1249107 (-31) :=
    h.boundary 1117635003030954 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1252184 1252161783790068143 3018412501320876 0 (.zero (by decide)) (by decide +kernel)
  have h90 : CorrectedBoundary 1252184 21 :=
    h.boundary 1119010276985872 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1255112 1255040312167446440 2878528377378297 0 (.zero (by decide)) (by decide +kernel)
  have h91 : CorrectedBoundary 1255112 65 :=
    h.boundary 1120317812051562 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1257899 1257863118448989355 2822806281542915 0 (.zero (by decide)) (by decide +kernel)
  have h92 : CorrectedBoundary 1257899 33 :=
    h.boundary 1121560965797223 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1260626 1260700404134667037 2837285685677682 0 (.zero (by decide)) (by decide +kernel)
  have h93 : CorrectedBoundary 1260626 (-65) :=
    h.boundary 1122776469293867 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1260626)
  have d := d.addTrial 1123 2 (by decide +kernel)
  have h :=
    h.step 1263361 1263488974664213164 2781546770597792 7023758948335 (d.extend (by decide))
      (by decide +kernel)
  have h94 : CorrectedBoundary 1263361 (-113) :=
    h.boundary 1123993772224740 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1266045 1266200698685505881 2711724021292717 0 (.zero (by decide)) (by decide +kernel)
  have h95 : CorrectedBoundary 1266045 (-137) :=
    h.boundary 1125187095553447 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1268697 1268898758982495259 2698060296989378 0 (.zero (by decide)) (by decide +kernel)
  have h96 : CorrectedBoundary 1268697 (-178) :=
    h.boundary 1126364949738761 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact ⟨h, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
