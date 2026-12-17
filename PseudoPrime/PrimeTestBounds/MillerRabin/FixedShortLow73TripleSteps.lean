/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow73TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 73 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow73 33529 33647 = 37761845933789815892349987799302519522583416 ∧
    directGain lowRow73 33647 33857 = 39619809840482345212809241762705674558583757 ∧
    directGain lowRow73 33857 34061 = 37290930691656716897287309659888297708770201 ∧
    directGain lowRow73 34061 34261 = 32893557416069202122935897450986017052815840 ∧
    directGain lowRow73 34261 34439 = 38850505404927343356861759950476673852479816 ∧
    directGain lowRow73 34439 34631 = 40625825987163714923696337905627531558961368 ∧
    directGain lowRow73 34631 34849 = 44373225848945670564849101572391169625401730 ∧
    directGain lowRow73 34849 35089 = 40013614712567602263555674206226004009403337 ∧
    directGain lowRow73 35089 35311 = 39727861012269440040992449183938059655667929 ∧
    directGain lowRow73 35311 35521 = 39437511978990739062447921574798569009254602 ∧
    directGain lowRow73 35521 35731 = 31351006433755522742059861278631459452286304 ∧
    directGain lowRow73 35731 35899 = 33062552974490202198163296846993485864160150 ∧
    directGain lowRow73 35899 36083 = 36736792245546984793987913362860161963303383 ∧
    directGain lowRow73 36083 36277 = 32660337509536598430234101601363994949934786 ∧
    directGain lowRow73 36277 36457 = 26743522760736489501336377229969287740402578 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 33529) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 33647) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 33857) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 34061) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 34261) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 34439) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 34631) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 34849) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 35089) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 35311) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 35521) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 35731) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 35899) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 36083) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 36277) _]
  decide +kernel

/-- Update the triple score by adding bases above 33529 through 33647. -/
theorem low_73_triple_33647 :
    directScore lowRow73 3 33647 = 53687274895338198533528280599161720729042625060 := by
  exact direct_score_update (by decide)
    low_73_triple_33529 gains0.1 (by decide)

/-- Update the triple score by adding bases above 33647 through 33857. -/
theorem low_73_triple_33857 :
    directScore lowRow73 3 33857 = 53845754134700127914379517566212543427276960088 := by
  exact direct_score_update (by decide)
    low_73_triple_33647 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 33857 through 34061. -/
theorem low_73_triple_34061 :
    directScore lowRow73 3 34061 = 53994917857466754781968666804852096618112040892 := by
  exact direct_score_update (by decide)
    low_73_triple_33857 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 34061 through 34261. -/
theorem low_73_triple_34261 :
    directScore lowRow73 3 34261 = 54126492087131031590460410394656040686323304252 := by
  exact direct_score_update (by decide)
    low_73_triple_34061 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 34261 through 34439. -/
theorem low_73_triple_34439 :
    directScore lowRow73 3 34439 = 54281894108750740963887857434457947381733223516 := by
  exact direct_score_update (by decide)
    low_73_triple_34261 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 34439 through 34631. -/
theorem low_73_triple_34631 :
    directScore lowRow73 3 34631 = 54444397412699395823582642786080457507969068988 := by
  exact direct_score_update (by decide)
    low_73_triple_34439 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 34631 through 34849. -/
theorem low_73_triple_34849 :
    directScore lowRow73 3 34849 = 54621890316095178505842039192370022186470675908 := by
  exact direct_score_update (by decide)
    low_73_triple_34631 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 34849 through 35089. -/
theorem low_73_triple_35089 :
    directScore lowRow73 3 35089 = 54781944774945448914896261889194926202508289256 := by
  exact direct_score_update (by decide)
    low_73_triple_34849 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 35089 through 35311. -/
theorem low_73_triple_35311 :
    directScore lowRow73 3 35311 = 54940856218994526675060231685930678441130960972 := by
  exact direct_score_update (by decide)
    low_73_triple_35089 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 35311 through 35521. -/
theorem low_73_triple_35521 :
    directScore lowRow73 3 35521 = 55098606266910489631310023372229872717167979380 := by
  exact direct_score_update (by decide)
    low_73_triple_35311 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 35521 through 35731. -/
theorem low_73_triple_35731 :
    directScore lowRow73 3 35731 = 55224010292645511722278262817344398554977124596 := by
  exact direct_score_update (by decide)
    low_73_triple_35521 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 35731 through 35899. -/
theorem low_73_triple_35899 :
    directScore lowRow73 3 35899 = 55356260504543472531070916004732372498433765196 := by
  exact direct_score_update (by decide)
    low_73_triple_35731 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 35899 through 36083. -/
theorem low_73_triple_36083 :
    directScore lowRow73 3 36083 = 55503207673525660470246867658183813146286978728 := by
  exact direct_score_update (by decide)
    low_73_triple_35899 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 36083 through 36277. -/
theorem low_73_triple_36277 :
    directScore lowRow73 3 36277 = 55633849023563806863967804064589269126086717872 := by
  exact direct_score_update (by decide)
    low_73_triple_36083 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 36277 through 36457. -/
theorem low_73_triple_36457 :
    directScore lowRow73 3 36457 = 55740823114606752821973149573509146277048328184 := by
  exact direct_score_update (by decide)
    low_73_triple_36277 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow73 36457 36607 = 34185999887749141829854203535648592660371670 ∧
    directGain lowRow73 36607 36793 = 39640701363465284544289985050621204144773843 ∧
    directGain lowRow73 36793 37003 = 39391130580468021626442784026707480496893802 ∧
    directGain lowRow73 37003 37223 = 37254286169866922142757480290198325779323599 ∧
    directGain lowRow73 37223 37423 = 33288986976781671166075544174095148135026437 ∧
    directGain lowRow73 37423 37607 = 40425919077441702828108160246082995832854576 ∧
    directGain lowRow73 37607 37831 = 31043651560831502562062778301253936415729653 ∧
    directGain lowRow73 37831 38011 = 30828775722054333179926359843392263641151809 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 36457) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 36607) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 36793) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 37003) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 37223) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 37423) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 37607) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 37831) _]
  decide +kernel

/-- Update the triple score by adding bases above 36457 through 36607. -/
theorem low_73_triple_36607 :
    directScore lowRow73 3 36607 = 55877567114157749389292566387651740647689814864 := by
  exact direct_score_update (by decide)
    low_73_triple_36457 gains15.1 (by decide)

/-- Update the triple score by adding bases above 36607 through 36793. -/
theorem low_73_triple_36793 :
    directScore lowRow73 3 36793 = 56036129919611610527469726327854225464268910236 := by
  exact direct_score_update (by decide)
    low_73_triple_36607 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 36793 through 37003. -/
theorem low_73_triple_37003 :
    directScore lowRow73 3 37003 = 56193694441933482613975497463961055386256485444 := by
  exact direct_score_update (by decide)
    low_73_triple_36793 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 37003 through 37223. -/
theorem low_73_triple_37223 :
    directScore lowRow73 3 37223 = 56342711586612950302546527385121848689373779840 := by
  exact direct_score_update (by decide)
    low_73_triple_37003 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 37223 through 37423. -/
theorem low_73_triple_37423 :
    directScore lowRow73 3 37423 = 56475867534520076987210829561818229281913885588 := by
  exact direct_score_update (by decide)
    low_73_triple_37223 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 37423 through 37607. -/
theorem low_73_triple_37607 :
    directScore lowRow73 3 37607 = 56637571210829843798523262202802561265245303892 := by
  exact direct_score_update (by decide)
    low_73_triple_37423 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 37607 through 37831. -/
theorem low_73_triple_37831 :
    directScore lowRow73 3 37831 = 56761745817073169808771513316007577010908222504 := by
  exact direct_score_update (by decide)
    low_73_triple_37607 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 37831 through 38011. -/
theorem low_73_triple_38011 :
    directScore lowRow73 3 38011 = 56885060919961387141491218755381146065472829740 := by
  exact direct_score_update (by decide)
    low_73_triple_37831 gains15.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
