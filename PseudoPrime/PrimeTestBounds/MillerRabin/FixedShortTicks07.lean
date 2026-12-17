/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 97 through 112 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1268697, the weighted sieve and higher powers
give a lower tick at 1325038 and the corrected bounds at cutoffs 97 through 112.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_07 (h : PsiTick 1268697 1268898758982495259) :
    PsiTick 1325038 1325176886722372620 ∧
      CorrectedBoundary 1271515 (-309) ∧
      CorrectedBoundary 1274607 (-246) ∧
      CorrectedBoundary 1277750 (-109) ∧
      CorrectedBoundary 1280854 (-87) ∧
      CorrectedBoundary 1284045 (-125) ∧
      CorrectedBoundary 1287391 (-177) ∧
      CorrectedBoundary 1290905 (-241) ∧
      CorrectedBoundary 1294599 (-99) ∧
      CorrectedBoundary 1298229 (-141) ∧
      CorrectedBoundary 1302000 (-68) ∧
      CorrectedBoundary 1305772 (-45) ∧
      CorrectedBoundary 1309593 33 ∧
      CorrectedBoundary 1313392 (-33) ∧
      CorrectedBoundary 1317326 31 ∧
      CorrectedBoundary 1321236 159 ∧ CorrectedBoundary 1325038 (-120) := by
  have h :=
    h.step 1271515 1271864281657332733 2965522674837474 0 (.zero (by decide)) (by decide +kernel)
  have h97 : CorrectedBoundary 1271515 (-309) :=
    h.boundary 1127615182586684 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1274607 1274886514026493144 3022232369160411 0 (.zero (by decide)) (by decide +kernel)
  have h98 : CorrectedBoundary 1274607 (-246) :=
    h.boundary 1128985385202130 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1274607)
  have d := d.addTrial 1129 2 (by decide +kernel)
  have h :=
    h.step 1277750 1277874133564081990 2980590450196634 7029087392212 (d.extend (by decide))
      (by decide +kernel)
  have h99 : CorrectedBoundary 1277750 (-109) :=
    h.boundary 1130376485955012 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1280854 1280953668291875584 3079534727793594 0 (.zero (by decide)) (by decide +kernel)
  have h100 : CorrectedBoundary 1280854 (-87) :=
    h.boundary 1131748647006040 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1284045 1284188446608679283 3234778316803699 0 (.zero (by decide)) (by decide +kernel)
  have h101 : CorrectedBoundary 1284045 (-125) :=
    h.boundary 1133157535385085 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1287391 1287592622500576712 3404175891897429 0 (.zero (by decide)) (by decide +kernel)
  have h102 : CorrectedBoundary 1287391 (-177) :=
    h.boundary 1134632980306848 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1290905 1291180325383259309 3587702882682597 0 (.zero (by decide)) (by decide +kernel)
  have h103 : CorrectedBoundary 1290905 (-241) :=
    h.boundary 1136180443415570 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1294599 1294712467250978228 3532141867718919 0 (.zero (by decide)) (by decide +kernel)
  have h104 : CorrectedBoundary 1294599 (-99) :=
    h.boundary 1137804904190521 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1294599)
  have d := d.addTrial 109 3 (by decide +kernel)
  have h :=
    h.step 1298229 1298390762051678523 3673603453080859 4691347619436 (d.extend (by decide))
      (by decide +kernel)
  have h105 : CorrectedBoundary 1298229 (-141) :=
    h.boundary 1139398964366741 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1302000 1302079197600497720 3688435548819197 0 (.zero (by decide)) (by decide +kernel)
  have h106 : CorrectedBoundary 1302000 (-68) :=
    h.boundary 1141052584239658 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1305772 1305824696260283891 3745498659786171 0 (.zero (by decide)) (by decide +kernel)
  have h107 : CorrectedBoundary 1305772 (-45) :=
    h.boundary 1142704248701299 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1309593 1309556887620021748 3732191359737857 0 (.zero (by decide)) (by decide +kernel)
  have h108 : CorrectedBoundary 1309593 33 :=
    h.boundary 1144374501638340 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1313392 1313430703941675067 3873816321653319 0 (.zero (by decide)) (by decide +kernel)
  have h109 : CorrectedBoundary 1313392 (-33) :=
    h.boundary 1146033594621031 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1317326 1317291267135359268 3860563193684201 0 (.zero (by decide)) (by decide +kernel)
  have h110 : CorrectedBoundary 1317326 31 :=
    h.boundary 1147748230231700 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1321236 1321053975148786303 3762708013427035 0 (.zero (by decide)) (by decide +kernel)
  have h111 : CorrectedBoundary 1321236 159 :=
    h.boundary 1149450303405936 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1321236)
  have d := d.addTrial 1151 2 (by decide +kernel)
  have h :=
    h.step 1325038 1325176886722372620 4115863194102268 7048379484049 (d.extend (by decide))
      (by decide +kernel)
  have h112 : CorrectedBoundary 1325038 (-120) :=
    h.boundary 1151103383714947 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
