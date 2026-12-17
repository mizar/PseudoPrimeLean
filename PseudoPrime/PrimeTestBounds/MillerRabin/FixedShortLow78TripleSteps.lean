/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow78TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 78 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow78 85313 85523 = 21249372323087753647573823681250090229635387 ∧
    directGain lowRow78 85523 85733 = 23541554510065237122462940540976988613455391 ∧
    directGain lowRow78 85733 85933 = 18777731410507182209569758379987630547727485 ∧
    directGain lowRow78 85933 86161 = 18718022427865214240854270535022054648210734 ∧
    directGain lowRow78 86161 86353 = 24503682787236059927480233513468355298863234 ∧
    directGain lowRow78 86353 86599 = 27921278623843007985635958789383888660420548 ∧
    directGain lowRow78 86599 86869 = 23175366088281272379025555689381348357258392 ∧
    directGain lowRow78 86869 87119 = 21940363585970369818469038900232814737108868 ∧
    directGain lowRow78 87119 87337 = 24174213781916378892903670854182683611679297 ∧
    directGain lowRow78 87337 87587 = 26383890006549439003681394405896477763280181 ∧
    directGain lowRow78 87587 87853 = 29734042218842248502103272732447164133544070 ∧
    directGain lowRow78 87853 88129 = 26203937637550582569328117079666545668863159 ∧
    directGain lowRow78 88129 88427 = 21552087393607677719796063090295396451973895 ∧
    directGain lowRow78 88427 88643 = 14697834350793550733137071968650428151404819 ∧
    directGain lowRow78 88643 88793 = 14662800163093209226688138464518897638739983 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 85313) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 85523) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 85733) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 85933) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 86161) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 86353) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 86599) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 86869) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 87119) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 87337) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 87587) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 87853) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 88129) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 88427) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 88643) _]
  decide +kernel

/-- Update the triple score by adding bases above 85313 through 85523. -/
theorem low_78_triple_85523 :
    directScore lowRow78 3 85523 = 73154235645896842021539880326487869453643927834 := by
  exact direct_score_update (by decide)
    low_78_triple_85313 gains0.1 (by decide)

/-- Update the triple score by adding bases above 85523 through 85733. -/
theorem low_78_triple_85733 :
    directScore lowRow78 3 85733 = 73248401863937102970029732088651777408097749398 := by
  exact direct_score_update (by decide)
    low_78_triple_85523 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 85733 through 85933. -/
theorem low_78_triple_85933 :
    directScore lowRow78 3 85933 = 73323512789579131698868011122171727930288659338 := by
  exact direct_score_update (by decide)
    low_78_triple_85733 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 85933 through 86161. -/
theorem low_78_triple_86161 :
    directScore lowRow78 3 86161 = 73398384879290592555831428204311816148881502274 := by
  exact direct_score_update (by decide)
    low_78_triple_85933 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 86161 through 86353. -/
theorem low_78_triple_86353 :
    directScore lowRow78 3 86353 = 73496399610439536795541349138365689570076955210 := by
  exact direct_score_update (by decide)
    low_78_triple_86161 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 86353 through 86599. -/
theorem low_78_triple_86599 :
    directScore lowRow78 3 86599 = 73608084724934908827483892973523225124718637402 := by
  exact direct_score_update (by decide)
    low_78_triple_86353 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 86599 through 86869. -/
theorem low_78_triple_86869 :
    directScore lowRow78 3 86869 = 73700786189288033916999995196280750518147670970 := by
  exact direct_score_update (by decide)
    low_78_triple_86599 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 86869 through 87119. -/
theorem low_78_triple_87119 :
    directScore lowRow78 3 87119 = 73788547643631915396273871351881681777096106442 := by
  exact direct_score_update (by decide)
    low_78_triple_86869 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 87119 through 87337. -/
theorem low_78_triple_87337 :
    directScore lowRow78 3 87337 = 73885244498759580911845486035298412511542823630 := by
  exact direct_score_update (by decide)
    low_78_triple_87119 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 87337 through 87587. -/
theorem low_78_triple_87587 :
    directScore lowRow78 3 87587 = 73990780058785778667860211612921998422595944354 := by
  exact direct_score_update (by decide)
    low_78_triple_87337 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 87587 through 87853. -/
theorem low_78_triple_87853 :
    directScore lowRow78 3 87853 = 74109716227661147661868624703851787079130120634 := by
  exact direct_score_update (by decide)
    low_78_triple_87587 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 87853 through 88129. -/
theorem low_78_triple_88129 :
    directScore lowRow78 3 88129 = 74214531978211349992145937172170453261805573270 := by
  exact direct_score_update (by decide)
    low_78_triple_87853 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 88129 through 88427. -/
theorem low_78_triple_88427 :
    directScore lowRow78 3 88427 = 74300740327785780703025121424531634847613468850 := by
  exact direct_score_update (by decide)
    low_78_triple_88129 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 88427 through 88643. -/
theorem low_78_triple_88643 :
    directScore lowRow78 3 88643 = 74359531665188954905957669712406236560219088126 := by
  exact direct_score_update (by decide)
    low_78_triple_88427 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 88643 through 88793. -/
theorem low_78_triple_88793 :
    directScore lowRow78 3 88793 = 74418182865841327742864422266264312150774048058 := by
  exact direct_score_update (by decide)
    low_78_triple_88643 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow78 88793 88937 = 19137557578497741553400080710747725115808454 ∧
    directGain lowRow78 88937 89137 = 23575585166393682042325098620177904766746960 ∧
    directGain lowRow78 89137 89387 = 21265711293826643345524891807208321249870439 ∧
    directGain lowRow78 89387 89603 = 25661759787261753605024057957395891671877088 ∧
    directGain lowRow78 89603 89867 = 25578043709302448518862412610891062238796448 ∧
    directGain lowRow78 89867 90127 = 31025563052929304263172069889314248475928576 ∧
    directGain lowRow78 90127 90439 = 30903970618385628878270962421202666078601952 ∧
    directGain lowRow78 90439 90749 = 27475370811495715324759189668867619037331936 ∧
    directGain lowRow78 90749 91033 = 25172551722905954281807469657934912361728768 ∧
    directGain lowRow78 91033 91309 = 28345578524824315991646329071152462847220992 ∧
    directGain lowRow78 91309 91591 = 27153600817554085100618662836825481446705664 ∧
    directGain lowRow78 91591 91873 = 22717059241702576048304976625332514423756416 ∧
    directGain lowRow78 91873 92119 = 21562183918822986288879243540553010934514720 ∧
    directGain lowRow78 92119 92357 = 23641238615006394784069643887925321632717568 ∧
    directGain lowRow78 92357 92593 = 25714900167862454054521244715614206461912640 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 88793) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 88937) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 89137) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 89387) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 89603) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 89867) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 90127) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 90439) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 90749) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 91033) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 91309) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 91591) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 91873) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 92119) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 92357) _]
  decide +kernel

/-- Update the triple score by adding bases above 88793 through 88937. -/
theorem low_78_triple_88937 :
    directScore lowRow78 3 88937 = 74494733096155318709078022589107303051237281874 := by
  exact direct_score_update (by decide)
    low_78_triple_88793 gains15.1 (by decide)

/-- Update the triple score by adding bases above 88937 through 89137. -/
theorem low_78_triple_89137 :
    directScore lowRow78 3 89137 = 74589035436820893437247322983588014670304269714 := by
  exact direct_score_update (by decide)
    low_78_triple_88937 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 89137 through 89387. -/
theorem low_78_triple_89387 :
    directScore lowRow78 3 89387 = 74674098281996200010629422550816847955303751470 := by
  exact direct_score_update (by decide)
    low_78_triple_89137 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 89387 through 89603. -/
theorem low_78_triple_89603 :
    directScore lowRow78 3 89603 = 74776745321145247025049518782646431521991259822 := by
  exact direct_score_update (by decide)
    low_78_triple_89387 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 89603 through 89867. -/
theorem low_78_triple_89867 :
    directScore lowRow78 3 89867 = 74879057495982456819124968433089995770946445614 := by
  exact direct_score_update (by decide)
    low_78_triple_89603 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 89867 through 90127. -/
theorem low_78_triple_90127 :
    directScore lowRow78 3 90127 = 75003159748194174036177656712647252764850159918 := by
  exact direct_score_update (by decide)
    low_78_triple_89867 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 90127 through 90439. -/
theorem low_78_triple_90439 :
    directScore lowRow78 3 90439 = 75126775630667716551690740562332063429164567726 := by
  exact direct_score_update (by decide)
    low_78_triple_90127 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 90439 through 90749. -/
theorem low_78_triple_90749 :
    directScore lowRow78 3 90749 = 75236677113913699412989777321007533905313895470 := by
  exact direct_score_update (by decide)
    low_78_triple_90439 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 90749 through 91033. -/
theorem low_78_triple_91033 :
    directScore lowRow78 3 91033 = 75337367320805323230117007199639273554760810542 := by
  exact direct_score_update (by decide)
    low_78_triple_90749 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 91033 through 91309. -/
theorem low_78_triple_91309 :
    directScore lowRow78 3 91309 = 75450749634904620494083592515923883406149694510 := by
  exact direct_score_update (by decide)
    low_78_triple_91033 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 91309 through 91591. -/
theorem low_78_triple_91591 :
    directScore lowRow78 3 91591 = 75559364038174836834486067167271185331936517166 := by
  exact direct_score_update (by decide)
    low_78_triple_91309 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 91591 through 91873. -/
theorem low_78_triple_91873 :
    directScore lowRow78 3 91873 = 75650232275141647138679287073772515389631542830 := by
  exact direct_score_update (by decide)
    low_78_triple_91591 gains15.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 91873 through 92119. -/
theorem low_78_triple_92119 :
    directScore lowRow78 3 92119 = 75736481010816939083834804047934727433369601710 := by
  exact direct_score_update (by decide)
    low_78_triple_91873 gains15.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 92119 through 92357. -/
theorem low_78_triple_92357 :
    directScore lowRow78 3 92357 = 75831045965276964662971082623486428719900471982 := by
  exact direct_score_update (by decide)
    low_78_triple_92119 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 92357 through 92593. -/
theorem low_78_triple_92593 :
    directScore lowRow78 3 92593 = 75933905565948414479189167602348885545748122542 := by
  exact direct_score_update (by decide)
    low_78_triple_92357 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains30 :
    directGain lowRow78 92593 92867 = 33089242925675447320096049596897001299804864 ∧
    directGain lowRow78 92867 93199 = 29762126297587102475190296222984610583892800 ∧
    directGain lowRow78 93199 93529 = 32808249438835781134863628896987288583591776 ∧
    directGain lowRow78 93529 93871 = 23181490264254589103025799297447990902210368 ∧
    directGain lowRow78 93871 94121 = 28334968745927696553838406737652154446716928 ∧
    directGain lowRow78 94121 94421 = 24042160694060352829243584132095322556592864 ∧
    directGain lowRow78 94421 94651 = 25004638617390428930768818074787136018368320 ∧
    directGain lowRow78 94651 94933 = 23875503652500165001477621169511177761280608 ∧
    directGain lowRow78 94933 95191 = 24824927973996402811630217302730348948263744 ∧
    directGain lowRow78 95191 95443 = 25773740679334498219938492995341859667430208 ∧
    directGain lowRow78 95443 95731 = 26706709917667420175211696875074776824906912 ∧
    directGain lowRow78 95731 96017 = 28648548507248533210218906754793404372601888 ∧
    directGain lowRow78 96017 96323 = 23436662432000398412918548863410160001723392 ∧
    directGain lowRow78 96323 96557 = 21325542529851735030277819272933045767032512 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 92593) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 92867) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 93199) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 93529) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 93871) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 94121) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 94421) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 94651) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 94933) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 95191) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 95443) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 95731) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 96017) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 96323) _]
  decide +kernel

/-- Update the triple score by adding bases above 92593 through 92867. -/
theorem low_78_triple_92867 :
    directScore lowRow78 3 92867 = 76066262537651116268469551800736473550947341998 := by
  exact direct_score_update (by decide)
    low_78_triple_92593 gains30.1 (by decide)

/-- Update the triple score by adding bases above 92867 through 93199. -/
theorem low_78_triple_93199 :
    directScore lowRow78 3 93199 = 76185311042841464678370312985628411993282913198 := by
  exact direct_score_update (by decide)
    low_78_triple_92867 gains30.2.1 (by decide)

/-- Update the triple score by adding bases above 93199 through 93529. -/
theorem low_78_triple_93529 :
    directScore lowRow78 3 93529 = 76316544040596807802909767501216361147617280302 := by
  exact direct_score_update (by decide)
    low_78_triple_93199 gains30.2.2.1 (by decide)

/-- Update the triple score by adding bases above 93529 through 93871. -/
theorem low_78_triple_93871 :
    directScore lowRow78 3 93871 = 76409270001653826159321870698406153111226121774 := by
  exact direct_score_update (by decide)
    low_78_triple_93529 gains30.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 93871 through 94121. -/
theorem low_78_triple_94121 :
    directScore lowRow78 3 94121 = 76522609876637536945537224325356761729012989486 := by
  exact direct_score_update (by decide)
    low_78_triple_93871 gains30.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 94121 through 94421. -/
theorem low_78_triple_94421 :
    directScore lowRow78 3 94421 = 76618778519413778356854198661885143019239360942 := by
  exact direct_score_update (by decide)
    low_78_triple_94121 gains30.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 94421 through 94651. -/
theorem low_78_triple_94651 :
    directScore lowRow78 3 94651 = 76718797073883340072577273934184291563312834222 := by
  exact direct_score_update (by decide)
    low_78_triple_94421 gains30.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 94651 through 94933. -/
theorem low_78_triple_94933 :
    directScore lowRow78 3 94933 = 76814299088493340732583184418862336274357956654 := by
  exact direct_score_update (by decide)
    low_78_triple_94651 gains30.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 94933 through 95191. -/
theorem low_78_triple_95191 :
    directScore lowRow78 3 95191 = 76913598800389326343829705288073257670151011630 := by
  exact direct_score_update (by decide)
    low_78_triple_94933 gains30.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 95191 through 95443. -/
theorem low_78_triple_95443 :
    directScore lowRow78 3 95443 = 77016693763106664336709459260054625108820732462 := by
  exact direct_score_update (by decide)
    low_78_triple_95191 gains30.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 95443 through 95731. -/
theorem low_78_triple_95731 :
    directScore lowRow78 3 95731 = 77123520602777334017410306047554924216120360110 := by
  exact direct_score_update (by decide)
    low_78_triple_95443 gains30.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 95731 through 96017. -/
theorem low_78_triple_96017 :
    directScore lowRow78 3 96017 = 77238114796806328150251181674574097833610767662 := by
  exact direct_score_update (by decide)
    low_78_triple_95731 gains30.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 96017 through 96323. -/
theorem low_78_triple_96323 :
    directScore lowRow78 3 96323 = 77331861446534329743902855870027738473617661230 := by
  exact direct_score_update (by decide)
    low_78_triple_96017 gains30.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 96323 through 96557. -/
theorem low_78_triple_96557 :
    directScore lowRow78 3 96557 = 77417163616653736684023967147119470656685791278 := by
  exact direct_score_update (by decide)
    low_78_triple_96323 gains30.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
