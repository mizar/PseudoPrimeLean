/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow84TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 84 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow84 51329 51431 = 16301217111834240477121075606932944324402482 ∧
    directGain lowRow84 51431 51563 = 20326476492925460409515007326260939462586384 ∧
    directGain lowRow84 51563 51721 = 22955385808767787450522965235114376877714874 ∧
    directGain lowRow84 51721 51929 = 25543348270683033734629931982219341886214974 ∧
    directGain lowRow84 51929 52127 = 22755376101256398807849578423506309178994470 ∧
    directGain lowRow84 52127 52321 = 25316874800090876054621341952805736543712202 ∧
    directGain lowRow84 52321 52543 = 21213051241470537990797615408445317028556880 ∧
    directGain lowRow84 52543 52727 = 23762903888586112031978531226198145405775718 ∧
    directGain lowRow84 52727 52919 = 22344813608135109574307264709076176593799022 ∧
    directGain lowRow84 52919 53117 = 26171232950684301580663794749819271103101488 ∧
    directGain lowRow84 53117 53327 = 26053841069299426903491659954905248961077984 ∧
    directGain lowRow84 53327 53551 = 22038356901715114229853841008151489932188828 ∧
    directGain lowRow84 53551 53731 = 24520011055562772510402642500121182354545024 ∧
    directGain lowRow84 53731 53959 = 28253208774632548572997737949467075647639324 ∧
    directGain lowRow84 53959 54193 = 24277675998805611919529038031729582974717608 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 51329) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 51431) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 51563) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 51721) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 51929) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 52127) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 52321) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 52543) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 52727) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 52919) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 53117) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 53327) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 53551) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 53731) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 53959) _]
  decide +kernel

/-- Update the triple score by adding bases above 51329 through 51431. -/
theorem low_84_triple_51431 :
    directScore lowRow84 3 51431 = 51617669775603070680178332580326617539119371873 := by
  exact direct_score_update (by decide)
    low_84_triple_51329 gains0.1 (by decide)

/-- Update the triple score by adding bases above 51431 through 51563. -/
theorem low_84_triple_51563 :
    directScore lowRow84 3 51563 = 51698975681574772521816392609631661296969717409 := by
  exact direct_score_update (by decide)
    low_84_triple_51431 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 51563 through 51721. -/
theorem low_84_triple_51721 :
    directScore lowRow84 3 51721 = 51790797224809843671618484470572118804480576905 := by
  exact direct_score_update (by decide)
    low_84_triple_51563 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 51721 through 51929. -/
theorem low_84_triple_51929 :
    directScore lowRow84 3 51929 = 51892970617892575806557004198500996172025436801 := by
  exact direct_score_update (by decide)
    low_84_triple_51721 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 51929 through 52127. -/
theorem low_84_triple_52127 :
    directScore lowRow84 3 52127 = 51983992122297601401788402512195021408741414681 := by
  exact direct_score_update (by decide)
    low_84_triple_51929 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 52127 through 52321. -/
theorem low_84_triple_52321 :
    directScore lowRow84 3 52321 = 52085259621497964906006887880006244354916263489 := by
  exact direct_score_update (by decide)
    low_84_triple_52127 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 52321 through 52543. -/
theorem low_84_triple_52543 :
    directScore lowRow84 3 52543 = 52170111826463847057970078341640025623030491009 := by
  exact direct_score_update (by decide)
    low_84_triple_52321 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 52543 through 52727. -/
theorem low_84_triple_52727 :
    directScore lowRow84 3 52727 = 52265163442018191506097992466544818204653593881 := by
  exact direct_score_update (by decide)
    low_84_triple_52543 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 52727 through 52919. -/
theorem low_84_triple_52919 :
    directScore lowRow84 3 52919 = 52354542696450731944395221525381122911028789969 := by
  exact direct_score_update (by decide)
    low_84_triple_52727 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 52919 through 53117. -/
theorem low_84_triple_53117 :
    directScore lowRow84 3 53117 = 52459227628253469150717876704380399995441195921 := by
  exact direct_score_update (by decide)
    low_84_triple_52919 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 53117 through 53327. -/
theorem low_84_triple_53327 :
    directScore lowRow84 3 53327 = 52563442992530666858331843344200020991285507857 := by
  exact direct_score_update (by decide)
    low_84_triple_53117 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 53327 through 53551. -/
theorem low_84_triple_53551 :
    directScore lowRow84 3 53551 = 52651596420137527315251258708232626951014263169 := by
  exact direct_score_update (by decide)
    low_84_triple_53327 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 53551 through 53731. -/
theorem low_84_triple_53731 :
    directScore lowRow84 3 53731 = 52749676464359778405292869278233111680432443265 := by
  exact direct_score_update (by decide)
    low_84_triple_53551 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 53731 through 53959. -/
theorem low_84_triple_53959 :
    directScore lowRow84 3 53959 = 52862689299458308599584860230030979983023000561 := by
  exact direct_score_update (by decide)
    low_84_triple_53731 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 53959 through 54193. -/
theorem low_84_triple_54193 :
    directScore lowRow84 3 54193 = 52959800003453531047262976382157898314921870993 := by
  exact direct_score_update (by decide)
    low_84_triple_53959 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow84 54193 54413 = 24144543629494925186191447036804798207275128 ∧
    directGain lowRow84 54413 54617 = 27841531852573899425861801052898698121083680 ∧
    directGain lowRow84 54617 54851 = 25190333625077222709402648800913480110931832 ∧
    directGain lowRow84 54851 55079 = 26302668744573993759574124119409728029009248 ∧
    directGain lowRow84 55079 55291 = 21191472613837379814295853703836998657560776 ∧
    directGain lowRow84 55291 55487 = 19858090324875210450125523615476265514307600 ∧
    directGain lowRow84 55487 55663 = 19767901717127114953407509850626763722346648 ∧
    directGain lowRow84 55663 55837 = 24618529294185930718753887600441627499999320 ∧
    directGain lowRow84 55837 56041 = 23293864296921056378613907677447246656486416 ∧
    directGain lowRow84 56041 56249 = 23184679321008065065364794020171199870607848 ∧
    directGain lowRow84 56249 56453 = 20646586368631771922838515330503713973822208 ∧
    directGain lowRow84 56453 56633 = 24196897768204792205700774642064421324468248 ∧
    directGain lowRow84 56633 56843 = 25289475482844114131334521695604445118173304 ∧
    directGain lowRow84 56843 57073 = 27570535693844195409094395531220198437714272 ∧
    directGain lowRow84 57073 57301 = 29815332828366121856129774556684144104880664 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 54193) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 54413) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 54617) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 54851) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 55079) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 55291) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 55487) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 55663) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 55837) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 56041) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 56249) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 56453) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 56633) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 56843) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 57073) _]
  decide +kernel

/-- Update the triple score by adding bases above 54193 through 54413. -/
theorem low_84_triple_54413 :
    directScore lowRow84 3 54413 = 53056378177971510748007742170305117507750971505 := by
  exact direct_score_update (by decide)
    low_84_triple_54193 gains15.1 (by decide)

/-- Update the triple score by adding bases above 54413 through 54617. -/
theorem low_84_triple_54617 :
    directScore lowRow84 3 54617 = 53167744305381806345711189374516712300235306225 := by
  exact direct_score_update (by decide)
    low_84_triple_54413 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 54617 through 54851. -/
theorem low_84_triple_54851 :
    directScore lowRow84 3 54851 = 53268505639882115236548799969720366220679033553 := by
  exact direct_score_update (by decide)
    low_84_triple_54617 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 54851 through 55079. -/
theorem low_84_triple_55079 :
    directScore lowRow84 3 55079 = 53373716314860411211587096466198005132795070545 := by
  exact direct_score_update (by decide)
    low_84_triple_54851 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 55079 through 55291. -/
theorem low_84_triple_55291 :
    directScore lowRow84 3 55291 = 53458482205315760730844279881013353127425313649 := by
  exact direct_score_update (by decide)
    low_84_triple_55079 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 55291 through 55487. -/
theorem low_84_triple_55487 :
    directScore lowRow84 3 55487 = 53537914566615261572644781975475258189482544049 := by
  exact direct_score_update (by decide)
    low_84_triple_55291 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 55487 through 55663. -/
theorem low_84_triple_55663 :
    directScore lowRow84 3 55663 = 53616986173483770032458412014877765244371930641 := by
  exact direct_score_update (by decide)
    low_84_triple_55487 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 55663 through 55837. -/
theorem low_84_triple_55837 :
    directScore lowRow84 3 55837 = 53715460290660513755333427565279531754371927921 := by
  exact direct_score_update (by decide)
    low_84_triple_55663 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 55837 through 56041. -/
theorem low_84_triple_56041 :
    directScore lowRow84 3 56041 = 53808635747848197980847883195989320740997873585 := by
  exact direct_score_update (by decide)
    low_84_triple_55837 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 56041 through 56249. -/
theorem low_84_triple_56249 :
    directScore lowRow84 3 56249 = 53901374465132230241109342372070005540480304977 := by
  exact direct_score_update (by decide)
    low_84_triple_56041 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 56249 through 56453. -/
theorem low_84_triple_56453 :
    directScore lowRow84 3 56453 = 53983960810606757328800696433392020396375593809 := by
  exact direct_score_update (by decide)
    low_84_triple_56249 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 56453 through 56633. -/
theorem low_84_triple_56633 :
    directScore lowRow84 3 56633 = 54080748401679576497623499531960278081673466801 := by
  exact direct_score_update (by decide)
    low_84_triple_56453 gains15.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 56633 through 56843. -/
theorem low_84_triple_56843 :
    directScore lowRow84 3 56843 = 54181906303610952954148837618742695862146160017 := by
  exact direct_score_update (by decide)
    low_84_triple_56633 gains15.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 56843 through 57073. -/
theorem low_84_triple_57073 :
    directScore lowRow84 3 57073 = 54292188446386329735785215200867576655897017105 := by
  exact direct_score_update (by decide)
    low_84_triple_56843 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 57073 through 57301. -/
theorem low_84_triple_57301 :
    directScore lowRow84 3 57301 = 54411449777699794223209734299094313232316539761 := by
  exact direct_score_update (by decide)
    low_84_triple_57073 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains30 :
    directGain lowRow84 57301 57571 = 24907637475545023233886743670808829623270464 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 57301) _]
  decide +kernel

/-- Update the triple score by adding bases above 57301 through 57571. -/
theorem low_84_triple_57571 :
    directScore lowRow84 3 57571 = 54511080327601974316145281273777548550809621617 := by
  exact direct_score_update (by decide)
    low_84_triple_57301 gains30 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
