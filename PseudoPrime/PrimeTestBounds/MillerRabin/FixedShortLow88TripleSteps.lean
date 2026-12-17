/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow88TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 88 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow88 96799 97039 = 23899336958265759007075246796047068772165668 ∧
    directGain lowRow88 97039 97283 = 19291071003419751354292815697688739350922132 ∧
    directGain lowRow88 97283 97501 = 20368108690972225424422167866103518644813176 ∧
    directGain lowRow88 97501 97711 = 20319946708943956597582134745600414512998052 ∧
    directGain lowRow88 97711 97931 = 21385075088811249275823109967728254928803516 ∧
    directGain lowRow88 97931 98143 = 17966008232388628429281078312881583448699572 ∧
    directGain lowRow88 98143 98347 = 16795507087100736072117566054324941478924232 ∧
    directGain lowRow88 98347 98543 = 21227981123177217885856041374198238098533920 ∧
    directGain lowRow88 98543 98773 = 20058720075003898337908398324217435469427924 ∧
    directGain lowRow88 98773 98981 = 24449636993275277144154638073359214371778834 ∧
    directGain lowRow88 98981 99251 = 27706416401955586420288840502006755946112300 ∧
    directGain lowRow88 99251 99551 = 25401182040273241428905544572969111662494318 ∧
    directGain lowRow88 99551 99829 = 29713639859843394137315726511803705899676580 ∧
    directGain lowRow88 99829 100153 = 27415516172968338808037088274063445586362394 ∧
    directGain lowRow88 100153 100447 = 27308205419633024978526844289981614128106086 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 96799) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 97039) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 97283) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 97501) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 97711) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 97931) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 98143) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 98347) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 98543) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 98773) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 98981) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 99251) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 99551) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 99829) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 100153) _]
  decide +kernel

/-- Update the triple score by adding bases above 96799 through 97039. -/
theorem low_88_triple_97039 :
    directScore lowRow88 3 97039 = 78836631443668995873357344817776753240476424317 := by
  exact direct_score_update (by decide)
    low_88_triple_96799 gains0.1 (by decide)

/-- Update the triple score by adding bases above 97039 through 97283. -/
theorem low_88_triple_97283 :
    directScore lowRow88 3 97283 = 78913795727682674878774516080567508197880112845 := by
  exact direct_score_update (by decide)
    low_88_triple_97039 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 97283 through 97501. -/
theorem low_88_triple_97501 :
    directScore lowRow88 3 97501 = 78995268162446563780472204752031922272459365549 := by
  exact direct_score_update (by decide)
    low_88_triple_97283 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 97501 through 97711. -/
theorem low_88_triple_97711 :
    directScore lowRow88 3 97711 = 79076547949282339606862533291014323930511357757 := by
  exact direct_score_update (by decide)
    low_88_triple_97501 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 97711 through 97931. -/
theorem low_88_triple_97931 :
    directScore lowRow88 3 97931 = 79162088249637584603965825730885236950226571821 := by
  exact direct_score_update (by decide)
    low_88_triple_97711 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 97931 through 98143. -/
theorem low_88_triple_98143 :
    directScore lowRow88 3 98143 = 79233952282567139117682950044136763284021370109 := by
  exact direct_score_update (by decide)
    low_88_triple_97931 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 98143 through 98347. -/
theorem low_88_triple_98347 :
    directScore lowRow88 3 98347 = 79301134310915542061971420308354063049937067037 := by
  exact direct_score_update (by decide)
    low_88_triple_98143 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 98347 through 98543. -/
theorem low_88_triple_98543 :
    directScore lowRow88 3 98543 = 79386046235408250933514844473850856002331202717 := by
  exact direct_score_update (by decide)
    low_88_triple_98347 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 98543 through 98773. -/
theorem low_88_triple_98773 :
    directScore lowRow88 3 98773 = 79466281115708266526866478067147725744208914413 := by
  exact direct_score_update (by decide)
    low_88_triple_98543 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 98773 through 98981. -/
theorem low_88_triple_98981 :
    directScore lowRow88 3 98981 = 79564079663681367635443096619441162601696029749 := by
  exact direct_score_update (by decide)
    low_88_triple_98773 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 98981 through 99251. -/
theorem low_88_triple_99251 :
    directScore lowRow88 3 99251 = 79674905329289189981124251981449189625480478949 := by
  exact direct_score_update (by decide)
    low_88_triple_98981 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 99251 through 99551. -/
theorem low_88_triple_99551 :
    directScore lowRow88 3 99551 = 79776510057450282946839874159741066072130456221 := by
  exact direct_score_update (by decide)
    low_88_triple_99251 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 99551 through 99829. -/
theorem low_88_triple_99829 :
    directScore lowRow88 3 99829 = 79895364616889656523389137065788280895729162541 := by
  exact direct_score_update (by decide)
    low_88_triple_99551 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 99829 through 100153. -/
theorem low_88_triple_100153 :
    directScore lowRow88 3 100153 = 80005026681581529878621285418884534678074612117 := by
  exact direct_score_update (by decide)
    low_88_triple_99829 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 100153 through 100447. -/
theorem low_88_triple_100447 :
    directScore lowRow88 3 100447 = 80114259503260061978535392796044461134587036461 := by
  exact direct_score_update (by decide)
    low_88_triple_100153 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow88 100447 100747 = 28302980916180500003969523307995267320000778 ∧
    directGain lowRow88 100747 101051 = 24941677535394291056615294801454568572324204 ∧
    directGain lowRow88 101051 101323 = 28101257069785205463131085635154956063782386 ∧
    directGain lowRow88 101323 101627 = 32310350516243061418230276027065645690353866 ∧
    directGain lowRow88 101627 101987 = 34324605706554417866611543290300703133487216 ∧
    directGain lowRow88 101987 102367 = 41655347262751163071161582048049719414298926 ∧
    directGain lowRow88 102367 102811 = 38257877543775901977590590200225819200880774 ∧
    directGain lowRow88 102811 103237 = 33828738449572361776171592835901533823790610 ∧
    directGain lowRow88 103237 103619 = 31551831532603494088207723357902813395348016 ∧
    directGain lowRow88 103619 103969 = 27231794866483286972074220020268925066732780 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 100447) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 100747) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 101051) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 101323) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 101627) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 101987) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 102367) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 102811) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 103237) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 103619) _]
  decide +kernel

/-- Update the triple score by adding bases above 100447 through 100747. -/
theorem low_88_triple_100747 :
    directScore lowRow88 3 100747 = 80227471426924783978551270889276442203867039573 := by
  exact direct_score_update (by decide)
    low_88_triple_100447 gains15.1 (by decide)

/-- Update the triple score by adding bases above 100747 through 101051. -/
theorem low_88_triple_101051 :
    directScore lowRow88 3 101051 = 80327238137066361142777732068482260478156336389 := by
  exact direct_score_update (by decide)
    low_88_triple_100747 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 101051 through 101323. -/
theorem low_88_triple_101323 :
    directScore lowRow88 3 101323 = 80439643165345501964630256411022880302411465933 := by
  exact direct_score_update (by decide)
    low_88_triple_101051 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 101323 through 101627. -/
theorem low_88_triple_101627 :
    directScore lowRow88 3 101627 = 80568884567410474210303177515131142885172881397 := by
  exact direct_score_update (by decide)
    low_88_triple_101323 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 101627 through 101987. -/
theorem low_88_triple_101987 :
    directScore lowRow88 3 101987 = 80706182990236691881769623688292345697706830261 := by
  exact direct_score_update (by decide)
    low_88_triple_101627 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 101987 through 102367. -/
theorem low_88_triple_102367 :
    directScore lowRow88 3 102367 = 80872804379287696534054270016484544575364025965 := by
  exact direct_score_update (by decide)
    low_88_triple_101987 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 102367 through 102811. -/
theorem low_88_triple_102811 :
    directScore lowRow88 3 102811 = 81025835889462800141964632377285447852167549061 := by
  exact direct_score_update (by decide)
    low_88_triple_102367 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 102811 through 103237. -/
theorem low_88_triple_103237 :
    directScore lowRow88 3 103237 = 81161150843261089589069318748629053987462711501 := by
  exact direct_score_update (by decide)
    low_88_triple_102811 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 103237 through 103619. -/
theorem low_88_triple_103619 :
    directScore lowRow88 3 103619 = 81287358169391503565422149642060665241044103565 := by
  exact direct_score_update (by decide)
    low_88_triple_103237 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 103619 through 103969. -/
theorem low_88_triple_103969 :
    directScore lowRow88 3 103969 = 81396285348857436713310446522141740941311034685 := by
  exact direct_score_update (by decide)
    low_88_triple_103619 gains15.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
