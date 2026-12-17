/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow82TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 82 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow82 30689 30781 = 20621640370673958599950360144298086366241634 ∧
    directGain lowRow82 30781 30893 = 29659330505486949409980056710969972212571044 ∧
    directGain lowRow82 30893 31019 = 22713709054901376726614566298708663802318024 ∧
    directGain lowRow82 31019 31123 = 22616698806937437914216048124906420942634968 ∧
    directGain lowRow82 31123 31237 = 31531242582568568975664430312901638749047586 ∧
    directGain lowRow82 31237 31387 = 35869509674536840769008990173243724055557872 ∧
    directGain lowRow82 31387 31547 = 31171433881670555132914978061123074805334060 ∧
    directGain lowRow82 31547 31699 = 28783943159529436121183900077393347714390978 ∧
    directGain lowRow82 31699 31817 = 24239851646831307361450820046075910298318010 ∧
    directGain lowRow82 31817 31907 = 15358713225399789937168125460039136447663184 ∧
    directGain lowRow82 31907 32009 = 15295199457614684024036965842314632584320682 ∧
    directGain lowRow82 32009 32089 = 21786119495329609272129086948821762969861164 ∧
    directGain lowRow82 32089 32191 = 21711570909953992849613440603165933312529760 ∧
    directGain lowRow82 32191 32297 = 17308843736355843492143035282963964442174798 ∧
    directGain lowRow82 32297 32377 = 28025998430274999450130538036799938240314350 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 30689) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 30781) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 30893) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31019) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31123) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31237) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31387) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31547) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31699) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31817) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31907) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32009) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32089) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32191) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32297) _]
  decide +kernel

/-- Update the triple score by adding bases above 30689 through 30781. -/
theorem low_82_triple_30781 :
    directScore lowRow82 3 30781 = 55578807591694056067190235537774558574916859868 := by
  exact direct_score_update (by decide)
    low_82_triple_30689 gains0.1 (by decide)

/-- Update the triple score by adding bases above 30781 through 30893. -/
theorem low_82_triple_30893 :
    directScore lowRow82 3 30893 = 55697444913716003864830155764618438463767144044 := by
  exact direct_score_update (by decide)
    low_82_triple_30781 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 30893 through 31019. -/
theorem low_82_triple_31019 :
    directScore lowRow82 3 31019 = 55788299749935609371736614029813273118976416140 := by
  exact direct_score_update (by decide)
    low_82_triple_30893 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31019 through 31123. -/
theorem low_82_triple_31123 :
    directScore lowRow82 3 31123 = 55878766545163359123393478222312898802746956012 := by
  exact direct_score_update (by decide)
    low_82_triple_31019 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31123 through 31237. -/
theorem low_82_triple_31237 :
    directScore lowRow82 3 31237 = 56004891515493633399296135943564505357743146356 := by
  exact direct_score_update (by decide)
    low_82_triple_31123 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31237 through 31387. -/
theorem low_82_triple_31387 :
    directScore lowRow82 3 31387 = 56148369554191780762372171904257480253965377844 := by
  exact direct_score_update (by decide)
    low_82_triple_31237 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31387 through 31547. -/
theorem low_82_triple_31547 :
    directScore lowRow82 3 31547 = 56273055289718462982903831816501972553186714084 := by
  exact direct_score_update (by decide)
    low_82_triple_31387 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31547 through 31699. -/
theorem low_82_triple_31699 :
    directScore lowRow82 3 31699 = 56388191062356580727388567416811545944044277996 := by
  exact direct_score_update (by decide)
    low_82_triple_31547 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31699 through 31817. -/
theorem low_82_triple_31817 :
    directScore lowRow82 3 31817 = 56485150468943905956834370696995849585237550036 := by
  exact direct_score_update (by decide)
    low_82_triple_31699 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31817 through 31907. -/
theorem low_82_triple_31907 :
    directScore lowRow82 3 31907 = 56546585321845505116583043198836006131028202772 := by
  exact direct_score_update (by decide)
    low_82_triple_31817 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 31907 through 32009. -/
theorem low_82_triple_32009 :
    directScore lowRow82 3 32009 = 56607766119675963852679191062205264661365485500 := by
  exact direct_score_update (by decide)
    low_82_triple_31907 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 32009 through 32089. -/
theorem low_82_triple_32089 :
    directScore lowRow82 3 32089 = 56694910597657282289767707410000551713244930156 := by
  exact direct_score_update (by decide)
    low_82_triple_32009 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 32089 through 32191. -/
theorem low_82_triple_32191 :
    directScore lowRow82 3 32191 = 56781756881297098261166161172413215446495049196 := by
  exact direct_score_update (by decide)
    low_82_triple_32089 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 32191 through 32297. -/
theorem low_82_triple_32297 :
    directScore lowRow82 3 32297 = 56850992256242521635134733313545071304263748388 := by
  exact direct_score_update (by decide)
    low_82_triple_32191 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 32297 through 32377. -/
theorem low_82_triple_32377 :
    directScore lowRow82 3 32377 = 56963096249963621632935255465692271057225005788 := by
  exact direct_score_update (by decide)
    low_82_triple_32297 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow82 32377 32507 = 30058251326945728246949930280064519619564250 ∧
    directGain lowRow82 32507 32653 = 34173732161310016333088220809152699973376918 ∧
    directGain lowRow82 32653 32803 = 29721004533041757609026676663302181154485018 ∧
    directGain lowRow82 32803 32957 = 27451734586016252370478180233910818730323390 ∧
    directGain lowRow82 32957 33091 = 33618795928596817229499653847320569924076190 ∧
    directGain lowRow82 33091 33247 = 29255370137723311201152671493477624208926120 ∧
    directGain lowRow82 33247 33391 = 29081023732601338392320214184974545928752970 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32377) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32507) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32653) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32803) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 32957) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 33091) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 33247) _]
  decide +kernel

/-- Update the triple score by adding bases above 32377 through 32507. -/
theorem low_82_triple_32507 :
    directScore lowRow82 3 32507 = 57083329255271404545923055186812529135703262788 := by
  exact direct_score_update (by decide)
    low_82_triple_32377 gains15.1 (by decide)

/-- Update the triple score by adding bases above 32507 through 32653. -/
theorem low_82_triple_32653 :
    directScore lowRow82 3 32653 = 57220024183916644611255408070049139935596770460 := by
  exact direct_score_update (by decide)
    low_82_triple_32507 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 32653 through 32803. -/
theorem low_82_triple_32803 :
    directScore lowRow82 3 32803 = 57338908202048811641691514776702348660214710532 := by
  exact direct_score_update (by decide)
    low_82_triple_32653 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 32803 through 32957. -/
theorem low_82_triple_32957 :
    directScore lowRow82 3 32957 = 57448715140392876651173427497637991935136004092 := by
  exact direct_score_update (by decide)
    low_82_triple_32803 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 32957 through 33091. -/
theorem low_82_triple_33091 :
    directScore lowRow82 3 33091 = 57583190324107263920091426113027274214832308852 := by
  exact direct_score_update (by decide)
    low_82_triple_32957 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 33091 through 33247. -/
theorem low_82_triple_33247 :
    directScore lowRow82 3 33247 = 57700211804658157164896036799001184711668013332 := by
  exact direct_score_update (by decide)
    low_82_triple_33091 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 33247 through 33391. -/
theorem low_82_triple_33391 :
    directScore lowRow82 3 33391 = 57816535899588562518465317655741082895383025212 := by
  exact direct_score_update (by decide)
    low_82_triple_33247 gains15.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
