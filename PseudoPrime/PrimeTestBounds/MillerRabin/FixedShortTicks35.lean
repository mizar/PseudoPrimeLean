/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 545 through 560 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Keep the sixteen consecutive sieve updates and their boundary proofs together.
set_option linter.longDeclaration.maxLines 232 in
/-- Starting with a lower tick at 4451742, the weighted sieve and higher powers
give a lower tick at 4661893 and the corrected bounds at cutoffs 545 through 560.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_35 (h : PsiTick 4451742 4451733977272645091) :
    PsiTick 4661893 4661373364605027074 ∧
      CorrectedBoundary 4466719 20 ∧
      CorrectedBoundary 4481580 (-49) ∧
      CorrectedBoundary 4496461 (-161) ∧
      CorrectedBoundary 4511407 (-113) ∧
      CorrectedBoundary 4526038 94 ∧
      CorrectedBoundary 4539986 192 ∧
      CorrectedBoundary 4553451 183 ∧
      CorrectedBoundary 4566630 72 ∧
      CorrectedBoundary 4579708 66 ∧
      CorrectedBoundary 4592435 54 ∧
      CorrectedBoundary 4604801 79 ∧
      CorrectedBoundary 4616710 94 ∧
      CorrectedBoundary 4628170 92 ∧
      CorrectedBoundary 4639207 75 ∧
      CorrectedBoundary 4650268 50 ∧ CorrectedBoundary 4661893 241 := by
  have h :=
    h.step 4455838 4455836859203963155 4102881931318064 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4455838)
  have d := d.addTrial 2111 2 (by decide +kernel)
  have h :=
    h.step 4459934 4459947641952412944 4103127840886561 7654907563228 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4464030 4464035702978672966 4088061026260022 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4464030)
  have d := d.addTrial 2113 2 (by decide +kernel)
  have h :=
    h.step 4466719 4466676998633734192 2633639791043657 7655864017569 (d.extend (by decide))
      (by decide +kernel)
  have h545 : CorrectedBoundary 4466719 20 :=
    h.boundary 2113461378875895 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4470816 4470872653113560518 4195654479826326 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4474912 4474900113616584055 4027460503023537 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4479008 4479142217394513316 4242103777929261 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4481580 4481684542281137992 2542324886624676 0 (.zero (by decide)) (by decide +kernel)
  have h546 : CorrectedBoundary 4481580 (-49) :=
    h.boundary 2116974492052278 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4485676 4485942378975203149 4257836694065157 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4489772 4490261729578921005 4319350603717856 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4493868 4494229033060215723 3967303481294718 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4496461 4496802543463477567 2573510403261844 0 (.zero (by decide)) (by decide +kernel)
  have h547 : CorrectedBoundary 4496461 (-161) :=
    h.boundary 2120486264987350 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4500558 4500846827401594736 4044283938117169 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4504654 4505013914540968502 4167087139373766 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4508750 4509028030897360635 4014116356392133 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4511407 4511648064250026538 2620033352665903 0 (.zero (by decide)) (by decide +kernel)
  have h548 : CorrectedBoundary 4511407 (-113) :=
    h.boundary 2124007532943328 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4515504 4515585969068486601 3937904818460063 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4519600 4519600721097767162 4014752029280561 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4523696 4523631032775193190 4030311677426028 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4526038 4525837847922349651 2206815147156461 0 (.zero (by decide)) (by decide +kernel)
  have h549 : CorrectedBoundary 4526038 94 :=
    h.boundary 2127448706784725 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4530134 4530006465571745992 4168617649396341 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4530134)
  have d := d.addTrial 2129 2 (by decide +kernel)
  have h :=
    h.step 4534230 4534045053428035074 4030924448796995 7663407492087 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4538326 4537907611637912171 3862558209877097 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4539986 4539578390986156035 1670779348243864 0 (.zero (by decide)) (by decide +kernel)
  have h550 : CorrectedBoundary 4539986 192 :=
    h.boundary 2130724290000937 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4539986)
  have d := d.addTrial 2131 2 (by decide +kernel)
  have h :=
    h.step 4544082 4543663534347130808 4077479014583754 7664346391019 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4548178 4547894551208897090 4231016861766282 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4552274 4551773215503867500 3878664294970410 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4553451 4553061040844655687 1287825340788187 0 (.zero (by decide)) (by decide +kernel)
  have h551 : CorrectedBoundary 4553451 183 :=
    h.boundary 2133881674320298 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4557548 4557353949646449955 4292908801794268 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4561644 4561294468268618234 3940518622168279 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4565740 4565603218096328072 4308749827709838 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4566630 4566477266285864574 874048189536502 0 (.zero (by decide)) (by decide +kernel)
  have h552 : CorrectedBoundary 4566630 72 :=
    h.boundary 2136967477525102 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4566630)
  have d := d.addTrial 2137 2 (by decide +kernel)
  have h :=
    h.step 4570726 4570640640518505757 4155707074933876 7667157707307 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4574822 4574535891379723952 3895250861218195 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4578918 4578784106961143988 4248215581420036 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4579708 4579566296261132710 782189299988722 0 (.zero (by decide)) (by decide +kernel)
  have h553 : CorrectedBoundary 4579708 66 :=
    h.boundary 2140025233496091 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4583804 4583692106977125095 4125810715992385 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4583804)
  have d := d.addTrial 2141 2 (by decide +kernel)
  have h :=
    h.step 4587900 4587795148912958799 4095372908399296 7669027434408 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4591996 4591906107513490533 4110958600531734 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4592435 4592320283876820808 414176363330275 0 (.zero (by decide)) (by decide +kernel)
  have h554 : CorrectedBoundary 4592435 54 :=
    h.boundary 2142996733548607 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4592435)
  have d := d.addTrial 2143 2 (by decide +kernel)
  have h :=
    h.step 4596532 4596607916622067010 4279962784293371 7669960952831 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4600628 4600519939315749801 3912022693682791 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4604724 4604539584430711820 4019645114962019 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4604801 4604631640040300921 92055609589101 0 (.zero (by decide)) (by decide +kernel)
  have h555 : CorrectedBoundary 4604801 79 :=
    h.boundary 2145880005964918 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4608898 4608804952711837230 4173312671536309 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4612994 4613131943199982705 4326990488145475 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4616710 4616507795349976725 3375852149994020 0 (.zero (by decide)) (by decide +kernel)
  have h556 : CorrectedBoundary 4616710 94 :=
    h.boundary 2148653066458147 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4620806 4620850607590920538 4342812240943813 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4624902 4624963481020931301 4112873430010763 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4628170 4627971551820426452 3008070799495151 0 (.zero (by decide)) (by decide +kernel)
  have h557 : CorrectedBoundary 4628170 92 :=
    h.boundary 2151318200545888 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4632266 4632146234340488975 4174682520062523 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4632266)
  have d := d.addTrial 2153 2 (by decide +kernel)
  have h :=
    h.step 4636362 4636236743205868069 4082834250285423 7674615093671 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4639207 4639045745173362681 2809001967494612 0 (.zero (by decide)) (by decide +kernel)
  have h558 : CorrectedBoundary 4639207 75 :=
    h.boundary 2153881844484511 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4643304 4643113621270783967 4067876097421286 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4647400 4647289200500108814 4175579229324847 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4650268 4650160047116720988 2870846616612174 0 (.zero (by decide)) (by decide +kernel)
  have h559 : CorrectedBoundary 4650268 50 :=
    h.boundary 2156448005401475 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4654364 4654090383265932704 3930336149211716 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4654364)
  have d := d.addTrial 167 3 (by decide +kernel)
  have h :=
    h.step 4658460 4657872525081503480 3777023823771157 5117991799619 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4661893 4661373364605027074 3500839523523594 0 (.zero (by decide)) (by decide +kernel)
  have h560 : CorrectedBoundary 4661893 241 :=
    h.boundary 2159141727631606 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h545, h546, h547, h548, h549, h550, h551, h552, h553, h554, h555, h556, h557, h558, h559,
      h560⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
