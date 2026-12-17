/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 65 through 80 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1160391, the weighted sieve and higher powers
give a lower tick at 1218204 and the corrected bounds at cutoffs 65 through 80.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_05 (h : PsiTick 1160391 1160265509858327634) :
    PsiTick 1218204 1218534937010015490 ∧
      CorrectedBoundary 1163052 (-108) ∧
      CorrectedBoundary 1166055 (-186) ∧
      CorrectedBoundary 1169240 (-134) ∧
      CorrectedBoundary 1172461 (-140) ∧
      CorrectedBoundary 1175776 (-60) ∧
      CorrectedBoundary 1179084 (-194) ∧
      CorrectedBoundary 1182615 (-360) ∧
      CorrectedBoundary 1186400 (-467) ∧
      CorrectedBoundary 1190368 (-464) ∧
      CorrectedBoundary 1194390 (-547) ∧
      CorrectedBoundary 1198550 (-523) ∧
      CorrectedBoundary 1202719 (-371) ∧
      CorrectedBoundary 1206743 (-245) ∧
      CorrectedBoundary 1210639 (-64) ∧
      CorrectedBoundary 1214335 (-231) ∧ CorrectedBoundary 1218204 (-299) := by
  have h :=
    h.step 1163052 1163170322059290876 2904812200963242 0 (.zero (by decide)) (by decide +kernel)
  have h65 : CorrectedBoundary 1163052 (-108) :=
    h.boundary 1078449349761036 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1166055 1166257206397411286 3086884338120410 0 (.zero (by decide)) (by decide +kernel)
  have h66 : CorrectedBoundary 1166055 (-186) :=
    h.boundary 1079840728996643 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1169240 1169386594461613919 3129388064202633 0 (.zero (by decide)) (by decide +kernel)
  have h67 : CorrectedBoundary 1169240 (-134) :=
    h.boundary 1081314477846293 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1172461 1172614404319911326 3227809858297407 0 (.zero (by decide)) (by decide +kernel)
  have h68 : CorrectedBoundary 1172461 (-140) :=
    h.boundary 1082802844473545 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1175776 1175842867738054877 3228463418143551 0 (.zero (by decide)) (by decide +kernel)
  have h69 : CorrectedBoundary 1175776 (-60) :=
    h.boundary 1084332513576901 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1179084 1179295638600346088 3452770862291211 0 (.zero (by decide)) (by decide +kernel)
  have h70 : CorrectedBoundary 1179084 (-194) :=
    h.boundary 1085856804555739 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1179084)
  have d := d.addTrial 1087 2 (by decide +kernel)
  have h :=
    h.step 1182615 1183007777986330311 3705148217348509 6991168635714 (d.extend (by decide))
      (by decide +kernel)
  have h71 : CorrectedBoundary 1182615 (-360) :=
    h.boundary 1087481494095417 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1186400 1186909541120476682 3901763134146371 0 (.zero (by decide)) (by decide +kernel)
  have h72 : CorrectedBoundary 1186400 (-467) :=
    h.boundary 1089220363379239 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1186400)
  have d := d.addTrial 1091 2 (by decide +kernel)
  have h :=
    h.step 1190368 1190875165406589083 3958629436133552 6994849978849 (d.extend (by decide))
      (by decide +kernel)
  have h73 : CorrectedBoundary 1190368 (-464) :=
    h.boundary 1091040329227110 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1194390 1194988647912587641 4113482505998558 0 (.zero (by decide)) (by decide +kernel)
  have h74 : CorrectedBoundary 1194390 (-547) :=
    h.boundary 1092881969839379 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1194390)
  have d := d.addTrial 1093 2 (by decide +kernel)
  have h :=
    h.step 1198486 1199068152123425817 4072507529382251 6996681455925 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1198550 1199124138453402941 55986329977124 0 (.zero (by decide)) (by decide +kernel)
  have h75 : CorrectedBoundary 1198550 (-523) :=
    h.boundary 1094783540248939 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1202646 1203113668188726613 3989529735323672 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1202719 1203127668248418161 14000059691548 0 (.zero (by decide)) (by decide +kernel)
  have h76 : CorrectedBoundary 1202719 (-371) :=
    h.boundary 1096685916751009 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1202719)
  have d := d.addTrial 1097 2 (by decide +kernel)
  have h :=
    h.step 1206743 1207013157094209609 3878488511518698 7000334272750 (d.extend (by decide))
      (by decide +kernel)
  have h77 : CorrectedBoundary 1206743 (-245) :=
    h.boundary 1098519003021796 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1210639 1210710497736888913 3697340642679304 0 (.zero (by decide)) (by decide +kernel)
  have h78 : CorrectedBoundary 1210639 (-64) :=
    h.boundary 1100290870633762 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1214335 1214590762119480745 3880264382591832 0 (.zero (by decide)) (by decide +kernel)
  have h79 : CorrectedBoundary 1214335 (-231) :=
    h.boundary 1101969146573533 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1214335)
  have d := d.addTrial 1103 2 (by decide +kernel)
  have h :=
    h.step 1218204 1218534937010015490 3937169102380074 7005788154671 (d.extend (by decide))
      (by decide +kernel)
  have h80 : CorrectedBoundary 1218204 (-299) :=
    h.boundary 1103723244296323 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact ⟨h, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
