/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow12TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 12 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow12 17509 17623 = 36685724176626401554340445252363949972135144 ∧
    directGain lowRow12 17623 17737 = 33117656638491827826695330754724194113337448 ∧
    directGain lowRow12 17737 17839 = 32893529404312381826265570361119542590320124 ∧
    directGain lowRow12 17839 17939 = 35933936838297549892600700584176289993338460 ∧
    directGain lowRow12 17939 18059 = 42189943301169127114934991597103261256280109 ∧
    directGain lowRow12 18059 18191 = 45085037436162013820015267424997888068136740 ∧
    directGain lowRow12 18191 18329 = 54277609001497775845682124671690062013236216 ∧
    directGain lowRow12 18329 18503 = 56896044903386879635945570928663473039194442 ∧
    directGain lowRow12 18503 18679 = 43797839513956256743329640173325850290382219 ∧
    directGain lowRow12 18679 18803 = 40256237886409535330076572076697819375021556 ∧
    directGain lowRow12 18803 18959 = 30673368397304129103304046756584737595561411 ∧
    directGain lowRow12 18959 19051 = 24373897853017489229091872258417298289037735 ∧
    directGain lowRow12 19051 19121 = 18197679951194073117081632939733580873216116 ∧
    directGain lowRow12 19121 19183 = 18112775054355350616348027721570462784410783 ∧
    directGain lowRow12 19183 19249 = 21049336961915020530158362235165721936208316 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17509) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17623) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17737) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17839) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17939) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 18059) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 18191) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 18329) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 18503) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 18679) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 18803) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 18959) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19051) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19121) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19183) _]
  decide +kernel

/-- Update the triple score by adding bases above 17509 through 17623. -/
theorem low_12_triple_17623 :
    directScore lowRow12 3 17623 = 47445050530682946382266479292502220711729354243 := by
  exact direct_score_update (by decide)
    low_12_triple_17509 gains0.1 (by decide)

/-- Update the triple score by adding bases above 17623 through 17737. -/
theorem low_12_triple_17737 :
    directScore lowRow12 3 17737 = 47577521157236913693573260615521117488182704035 := by
  exact direct_score_update (by decide)
    low_12_triple_17623 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 17737 through 17839. -/
theorem low_12_triple_17839 :
    directScore lowRow12 3 17839 = 47709095274854163220878322896965595658543984531 := by
  exact direct_score_update (by decide)
    low_12_triple_17737 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 17839 through 17939. -/
theorem low_12_triple_17939 :
    directScore lowRow12 3 17939 = 47852831022207353420448725699302300818517338371 := by
  exact direct_score_update (by decide)
    low_12_triple_17839 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 17939 through 18059. -/
theorem low_12_triple_18059 :
    directScore lowRow12 3 18059 = 48021590795412029928908465665690713863542458807 := by
  exact direct_score_update (by decide)
    low_12_triple_17939 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 18059 through 18191. -/
theorem low_12_triple_18191 :
    directScore lowRow12 3 18191 = 48201930945156677984188526735390705415815005767 := by
  exact direct_score_update (by decide)
    low_12_triple_18059 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 18191 through 18329. -/
theorem low_12_triple_18329 :
    directScore lowRow12 3 18329 = 48419041381162669087571255234077465663867950631 := by
  exact direct_score_update (by decide)
    low_12_triple_18191 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 18329 through 18503. -/
theorem low_12_triple_18503 :
    directScore lowRow12 3 18503 = 48646625560776216606115037517792119556024728399 := by
  exact direct_score_update (by decide)
    low_12_triple_18329 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 18503 through 18679. -/
theorem low_12_triple_18679 :
    directScore lowRow12 3 18679 = 48821816918832041633088356078485422957186257275 := by
  exact direct_score_update (by decide)
    low_12_triple_18503 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 18679 through 18803. -/
theorem low_12_triple_18803 :
    directScore lowRow12 3 18803 = 48982841870377679774408662366792214234686343499 := by
  exact direct_score_update (by decide)
    low_12_triple_18679 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 18803 through 18959. -/
theorem low_12_triple_18959 :
    directScore lowRow12 3 18959 = 49105535343966896290821878553818553185068589143 := by
  exact direct_score_update (by decide)
    low_12_triple_18803 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 18959 through 19051. -/
theorem low_12_triple_19051 :
    directScore lowRow12 3 19051 = 49203030935378966247738246042852222378224740083 := by
  exact direct_score_update (by decide)
    low_12_triple_18959 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19051 through 19121. -/
theorem low_12_triple_19121 :
    directScore lowRow12 3 19121 = 49275821655183742540206572574611156701717604547 := by
  exact direct_score_update (by decide)
    low_12_triple_19051 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19121 through 19183. -/
theorem low_12_triple_19183 :
    directScore lowRow12 3 19183 = 49348272755401163942671964685497438552855247679 := by
  exact direct_score_update (by decide)
    low_12_triple_19121 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19183 through 19249. -/
theorem low_12_triple_19249 :
    directScore lowRow12 3 19249 = 49432470103248824024792598134438101440600080943 := by
  exact direct_score_update (by decide)
    low_12_triple_19183 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow12 19249 19319 = 20966153487808232129045259935162555398791268 ∧
    directGain lowRow12 19319 19391 = 17876356358567834619414724158641964608466052 ∧
    directGain lowRow12 19391 19447 = 26727779941692860894944204593560775664131261 ∧
    directGain lowRow12 19447 19531 = 29592102643343290905349476847783747774884883 ∧
    directGain lowRow12 19531 19609 = 29431717902128600930654923236661368772017643 ∧
    directGain lowRow12 19609 19727 = 23368293259985427962958827917718485667390319 ∧
    directGain lowRow12 19727 19801 = 23269219683268916896831299652348024112800595 ∧
    directGain lowRow12 19801 19867 = 20267385146553092596709385553788330306316564 ∧
    directGain lowRow12 19867 19949 = 20174784522739146046941816776056774252052193 ∧
    directGain lowRow12 19949 20011 = 22965172878133370851668370019962545856969293 ∧
    directGain lowRow12 20011 20089 = 22873770422486957392181041253879157146223204 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19249) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19319) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19391) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19447) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19531) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19609) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19727) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19801) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19867) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 19949) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20011) _]
  decide +kernel

/-- Update the triple score by adding bases above 19249 through 19319. -/
theorem low_12_triple_19319 :
    directScore lowRow12 3 19319 = 49516334717200056953308779174178751662195246015 := by
  exact direct_score_update (by decide)
    low_12_triple_19249 gains15.1 (by decide)

/-- Update the triple score by adding bases above 19319 through 19391. -/
theorem low_12_triple_19391 :
    directScore lowRow12 3 19391 = 49587840142634328291786438070813319520629110223 := by
  exact direct_score_update (by decide)
    low_12_triple_19319 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 19391 through 19447. -/
theorem low_12_triple_19447 :
    directScore lowRow12 3 19447 = 49694751262401099735366214889187562623285635267 := by
  exact direct_score_update (by decide)
    low_12_triple_19391 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19447 through 19531. -/
theorem low_12_triple_19531 :
    directScore lowRow12 3 19531 = 49813119672974472898987612796578697614385174799 := by
  exact direct_score_update (by decide)
    low_12_triple_19447 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19531 through 19609. -/
theorem low_12_triple_19609 :
    directScore lowRow12 3 19609 = 49930846544582987302710232489525343089473245371 := by
  exact direct_score_update (by decide)
    low_12_triple_19531 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19609 through 19727. -/
theorem low_12_triple_19727 :
    directScore lowRow12 3 19727 = 50024319717622929014562067801196217032142806647 := by
  exact direct_score_update (by decide)
    low_12_triple_19609 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19727 through 19801. -/
theorem low_12_triple_19801 :
    directScore lowRow12 3 19801 = 50117396596356004682149392999805609128594009027 := by
  exact direct_score_update (by decide)
    low_12_triple_19727 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19801 through 19867. -/
theorem low_12_triple_19867 :
    directScore lowRow12 3 19867 = 50198466136942217052536230542020762449819275283 := by
  exact direct_score_update (by decide)
    low_12_triple_19801 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19867 through 19949. -/
theorem low_12_triple_19949 :
    directScore lowRow12 3 19949 = 50279165275033173636723997809124989546827484055 := by
  exact direct_score_update (by decide)
    low_12_triple_19867 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 19949 through 20011. -/
theorem low_12_triple_20011 :
    directScore lowRow12 3 20011 = 50371025966545707120130671289204839730255361227 := by
  exact direct_score_update (by decide)
    low_12_triple_19949 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 20011 through 20089. -/
theorem low_12_triple_20089 :
    directScore lowRow12 3 20089 = 50462521048235654949699395454220356358840254043 := by
  exact direct_score_update (by decide)
    low_12_triple_20011 gains15.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
