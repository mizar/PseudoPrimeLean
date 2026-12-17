/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow77TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 77 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow77 65617 65761 = 21298681016819388451046581772545000436745015 ∧
    directGain lowRow77 65761 65951 = 21234026212196619916298598654405557774713730 ∧
    directGain lowRow77 65951 66137 = 22486422789957569870703674000228190786144523 ∧
    directGain lowRow77 66137 66337 = 14502334332850261568355507408629293469497135 ∧
    directGain lowRow77 66337 66467 = 18400733238081943905569632415778395012658687 ∧
    directGain lowRow77 66467 66629 = 19660467503727696536351192459876967987959123 ∧
    directGain lowRow77 66629 66797 = 18294726176197151643191909343631281635156250 ∧
    directGain lowRow77 66797 66959 = 20845710760429511186573302602449149099123029 ∧
    directGain lowRow77 66959 67153 = 22078621463275261249887942374808970299823223 ∧
    directGain lowRow77 67153 67349 = 24598212358622216303039393383066015416142801 ∧
    directGain lowRow77 67349 67567 = 29657587341982357312348586021253665995799809 ∧
    directGain lowRow77 67567 67829 = 32098306774175264230288714275003396480880597 ∧
    directGain lowRow77 67829 68113 = 33224437840072701454502747259066962189202629 ∧
    directGain lowRow77 68113 68399 = 24158703411045424410198547667349159047610992 ∧
    directGain lowRow77 68399 68611 = 24051200304570584044575048900680930400474699 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 65617) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 65761) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 65951) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 66137) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 66337) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 66467) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 66629) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 66797) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 66959) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 67153) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 67349) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 67567) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 67829) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 68113) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 68399) _]
  decide +kernel

/-- Update the triple score by adding bases above 65617 through 65761. -/
theorem low_77_triple_65761 :
    directScore lowRow77 3 65761 = 63485592289999729293414575886008004673604745946 := by
  exact direct_score_update (by decide)
    low_77_triple_65617 gains0.1 (by decide)

/-- Update the triple score by adding bases above 65761 through 65951. -/
theorem low_77_triple_65951 :
    directScore lowRow77 3 65951 = 63570528394848515773079770280625626904703600866 := by
  exact direct_score_update (by decide)
    low_77_triple_65761 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 65951 through 66137. -/
theorem low_77_triple_66137 :
    directScore lowRow77 3 66137 = 63660474086008346052562584976626539667848178958 := by
  exact direct_score_update (by decide)
    low_77_triple_65951 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 66137 through 66337. -/
theorem low_77_triple_66337 :
    directScore lowRow77 3 66337 = 63718483423339747098836007006261056841726167498 := by
  exact direct_score_update (by decide)
    low_77_triple_66137 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 66337 through 66467. -/
theorem low_77_triple_66467 :
    directScore lowRow77 3 66467 = 63792086356292074874458285535924170421776802246 := by
  exact direct_score_update (by decide)
    low_77_triple_66337 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 66467 through 66629. -/
theorem low_77_triple_66629 :
    directScore lowRow77 3 66629 = 63870728226306985660603690305763678293728638738 := by
  exact direct_score_update (by decide)
    low_77_triple_66467 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 66629 through 66797. -/
theorem low_77_triple_66797 :
    directScore lowRow77 3 66797 = 63943907131011774267176457943138203420269263738 := by
  exact direct_score_update (by decide)
    low_77_triple_66629 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 66797 through 66959. -/
theorem low_77_triple_66959 :
    directScore lowRow77 3 66959 = 64027289974053492311922751153548000016665755854 := by
  exact direct_score_update (by decide)
    low_77_triple_66797 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 66959 through 67153. -/
theorem low_77_triple_67153 :
    directScore lowRow77 3 67153 = 64115604459906593356922302923047235897865048746 := by
  exact direct_score_update (by decide)
    low_77_triple_66959 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 67153 through 67349. -/
theorem low_77_triple_67349 :
    directScore lowRow77 3 67349 = 64213997309341082222134460496579499959529619950 := by
  exact direct_score_update (by decide)
    low_77_triple_67153 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 67349 through 67567. -/
theorem low_77_triple_67567 :
    directScore lowRow77 3 67567 = 64332627658709011651383854840664514623512819186 := by
  exact direct_score_update (by decide)
    low_77_triple_67349 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 67567 through 67829. -/
theorem low_77_triple_67829 :
    directScore lowRow77 3 67829 = 64461020885805712708305009697764528209436341574 := by
  exact direct_score_update (by decide)
    low_77_triple_67567 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 67829 through 68113. -/
theorem low_77_triple_68113 :
    directScore lowRow77 3 68113 = 64593918637166003514123020686800796058193152090 := by
  exact direct_score_update (by decide)
    low_77_triple_67829 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 68113 through 68399. -/
theorem low_77_triple_68399 :
    directScore lowRow77 3 68399 = 64690553450810185211763814877470192694383596058 := by
  exact direct_score_update (by decide)
    low_77_triple_68113 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 68399 through 68611. -/
theorem low_77_triple_68611 :
    directScore lowRow77 3 68611 = 64786758252028467547942115073072916415985494854 := by
  exact direct_score_update (by decide)
    low_77_triple_68399 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow77 68611 68821 = 25218434053259372237001912595175560144680115 ∧
    directGain lowRow77 68821 69073 = 26372227706151221873588349910649535067554253 ∧
    directGain lowRow77 69073 69313 = 23760336246020264068488265500302409912108492 ∧
    directGain lowRow77 69313 69499 = 26156727672949356485080106866533559679369301 ∧
    directGain lowRow77 69499 69763 = 17362647226502063981065529383631591387182907 ∧
    directGain lowRow77 69763 69911 = 16074912038268321697471650007769229235863093 ∧
    directGain lowRow77 69911 70061 = 16031252251995108538678207833623629425435649 ∧
    directGain lowRow77 70061 70207 = 20908808976344936308702304335709461540018501 ∧
    directGain lowRow77 70207 70393 = 20850383447269946969445738353450926542323979 ∧
    directGain lowRow77 70393 70589 = 22000537935174235666397875183222915659293933 ∧
    directGain lowRow77 70589 70783 = 18276202425793155670005531930083392378149840 ∧
    directGain lowRow77 70783 70957 = 21853636554395912854287596057801961759207809 ∧
    directGain lowRow77 70957 71153 = 21789987708913983409598312828332601639086393 ∧
    directGain lowRow77 71153 71353 = 25326534947685456749143615254017488484039989 ∧
    directGain lowRow77 71353 71569 = 27646467023550740172211456836159816913595984 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 68611) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 68821) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 69073) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 69313) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 69499) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 69763) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 69911) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 70061) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 70207) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 70393) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 70589) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 70783) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 70957) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 71153) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 71353) _]
  decide +kernel

/-- Update the triple score by adding bases above 68611 through 68821. -/
theorem low_77_triple_68821 :
    directScore lowRow77 3 68821 = 64887631988241505036890122723453618656564215314 := by
  exact direct_score_update (by decide)
    low_77_triple_68611 gains15.1 (by decide)

/-- Update the triple score by adding bases above 68821 through 69073. -/
theorem low_77_triple_69073 :
    directScore lowRow77 3 69073 = 64993120899066109924384476123096216796834432326 := by
  exact direct_score_update (by decide)
    low_77_triple_68821 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 69073 through 69313. -/
theorem low_77_triple_69313 :
    directScore lowRow77 3 69313 = 65088162244050190980658429185097426436482866294 := by
  exact direct_score_update (by decide)
    low_77_triple_69073 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 69313 through 69499. -/
theorem low_77_triple_69499 :
    directScore lowRow77 3 69499 = 65192789154741988406598749612563560675200343498 := by
  exact direct_score_update (by decide)
    low_77_triple_69313 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 69499 through 69763. -/
theorem low_77_triple_69763 :
    directScore lowRow77 3 69763 = 65262239743647996662523011730098087040749075126 := by
  exact direct_score_update (by decide)
    low_77_triple_69499 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 69763 through 69911. -/
theorem low_77_triple_69911 :
    directScore lowRow77 3 69911 = 65326539391801069949312898330129163957692527498 := by
  exact direct_score_update (by decide)
    low_77_triple_69763 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 69911 through 70061. -/
theorem low_77_triple_70061 :
    directScore lowRow77 3 70061 = 65390664400809050383467611161463658475394270094 := by
  exact direct_score_update (by decide)
    low_77_triple_69911 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 70061 through 70207. -/
theorem low_77_triple_70207 :
    directScore lowRow77 3 70207 = 65474299636714430128702420378806496321554344098 := by
  exact direct_score_update (by decide)
    low_77_triple_70061 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 70207 through 70393. -/
theorem low_77_triple_70393 :
    directScore lowRow77 3 70393 = 65557701170503509916580203332220300027723640014 := by
  exact direct_score_update (by decide)
    low_77_triple_70207 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 70393 through 70589. -/
theorem low_77_triple_70589 :
    directScore lowRow77 3 70589 = 65645703322244206859245794832953191690360815746 := by
  exact direct_score_update (by decide)
    low_77_triple_70393 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 70589 through 70783. -/
theorem low_77_triple_70783 :
    directScore lowRow77 3 70783 = 65718808131947379481925816960673525259873415106 := by
  exact direct_score_update (by decide)
    low_77_triple_70589 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 70783 through 70957. -/
theorem low_77_triple_70957 :
    directScore lowRow77 3 70957 = 65806222678164963133342967344904733106910246342 := by
  exact direct_score_update (by decide)
    low_77_triple_70783 gains15.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 70957 through 71153. -/
theorem low_77_triple_71153 :
    directScore lowRow77 3 71153 = 65893382629000619066981360596218063513466591914 := by
  exact direct_score_update (by decide)
    low_77_triple_70957 gains15.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 71153 through 71353. -/
theorem low_77_triple_71353 :
    directScore lowRow77 3 71353 = 65994688768791360893977935057234133467402751870 := by
  exact direct_score_update (by decide)
    low_77_triple_71153 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 71353 through 71569. -/
theorem low_77_triple_71569 :
    directScore lowRow77 3 71569 = 66105274636885563854666780884578772735057135806 := by
  exact direct_score_update (by decide)
    low_77_triple_71353 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains30 :
    directGain lowRow77 71569 71837 = 23932914359054069872322231647012077315364619 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 71569) _]
  decide +kernel

/-- Update the triple score by adding bases above 71569 through 71837. -/
theorem low_77_triple_71837 :
    directScore lowRow77 3 71837 = 66201006294321780134156069811166821044318594282 := by
  exact direct_score_update (by decide)
    low_77_triple_71569 gains30 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
