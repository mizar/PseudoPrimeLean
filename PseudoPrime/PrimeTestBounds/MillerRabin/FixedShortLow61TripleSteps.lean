/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow61TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 61 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow61 10687 10789 = 51810511654580562730010003414704816013468739 ∧
    directGain lowRow61 10789 10891 = 51190582149868762966911764452068744876659597 ∧
    directGain lowRow61 10891 11003 = 50663203833967814069969680433065282873905308 ∧
    directGain lowRow61 11003 11093 = 40991944314452039704801326184808899908945022 ∧
    directGain lowRow61 11093 11177 = 45170806485348186558771210589139459949158197 ∧
    directGain lowRow61 11177 11287 = 44699988610852299601487057086158148981166686 ∧
    directGain lowRow61 11287 11383 = 39876957726830659443359404157315129894599157 ∧
    directGain lowRow61 11383 11471 = 39495178857921475809914475336382174703687470 ∧
    directGain lowRow61 11471 11551 = 39179664152336386144649233394705264778143559 ∧
    directGain lowRow61 11551 11633 = 30194262224158946121630813024815367966857223 ∧
    directGain lowRow61 11633 11701 = 25674584933029245236207369126791893642256630 ∧
    directGain lowRow61 11701 11743 = 17042413213631952796379115293500327934266265 ∧
    directGain lowRow61 11743 11789 = 16950370464492813395585017056694564115532305 ∧
    directGain lowRow61 11789 11833 = 29554525943311512832838390780836256909401155 ∧
    directGain lowRow61 11833 11897 = 21002855010112140187091878842754475051530009 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10687) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10789) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10891) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11003) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11093) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11177) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11287) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11383) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11471) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11551) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11633) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11701) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11743) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11789) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11833) _]
  decide +kernel

/-- Update the triple score by adding bases above 10687 through 10789. -/
theorem low_61_triple_10789 :
    directScore lowRow61 3 10789 = 43920223291263546357448486068513257033508079471 := by
  exact direct_score_update (by decide)
    low_61_triple_10687 gains0.1 (by decide)

/-- Update the triple score by adding bases above 10789 through 10891. -/
theorem low_61_triple_10891 :
    directScore lowRow61 3 10891 = 44124985619863021409316133126321532013014717859 := by
  exact direct_score_update (by decide)
    low_61_triple_10789 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 10891 through 11003. -/
theorem low_61_triple_11003 :
    directScore lowRow61 3 11003 = 44327638435198892665596011848053793144510339091 := by
  exact direct_score_update (by decide)
    low_61_triple_10891 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11003 through 11093. -/
theorem low_61_triple_11093 :
    directScore lowRow61 3 11093 = 44491606212456700824415217152793028744146119179 := by
  exact direct_score_update (by decide)
    low_61_triple_11003 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11093 through 11177. -/
theorem low_61_triple_11177 :
    directScore lowRow61 3 11177 = 44672289438398093570650301995149586583942751967 := by
  exact direct_score_update (by decide)
    low_61_triple_11093 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11177 through 11287. -/
theorem low_61_triple_11287 :
    directScore lowRow61 3 11287 = 44851089392841502769056250223494219179867418711 := by
  exact direct_score_update (by decide)
    low_61_triple_11177 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11287 through 11383. -/
theorem low_61_triple_11383 :
    directScore lowRow61 3 11383 = 45010597223748825406829687840123479699445815339 := by
  exact direct_score_update (by decide)
    low_61_triple_11287 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11383 through 11471. -/
theorem low_61_triple_11471 :
    directScore lowRow61 3 11471 = 45168577939180511310069345741469008398260565219 := by
  exact direct_score_update (by decide)
    low_61_triple_11383 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11471 through 11551. -/
theorem low_61_triple_11551 :
    directScore lowRow61 3 11551 = 45325296595789856854647942675047829457373139455 := by
  exact direct_score_update (by decide)
    low_61_triple_11471 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11551 through 11633. -/
theorem low_61_triple_11633 :
    directScore lowRow61 3 11633 = 45446073644686492639134465927147090929240568347 := by
  exact direct_score_update (by decide)
    low_61_triple_11551 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11633 through 11701. -/
theorem low_61_triple_11701 :
    directScore lowRow61 3 11701 = 45548771984418609620079295403654258503809594867 := by
  exact direct_score_update (by decide)
    low_61_triple_11633 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11701 through 11743. -/
theorem low_61_triple_11743 :
    directScore lowRow61 3 11743 = 45616941637273137431264811864828259815546659927 := by
  exact direct_score_update (by decide)
    low_61_triple_11701 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11743 through 11789. -/
theorem low_61_triple_11789 :
    directScore lowRow61 3 11789 = 45684743119131108684847151933055038072008789147 := by
  exact direct_score_update (by decide)
    low_61_triple_11743 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11789 through 11833. -/
theorem low_61_triple_11833 :
    directScore lowRow61 3 11833 = 45802961222904354736178505496178383099646393767 := by
  exact direct_score_update (by decide)
    low_61_triple_11789 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 11833 through 11897. -/
theorem low_61_triple_11897 :
    directScore lowRow61 3 11897 = 45886972642944803296926873011549400999852513803 := by
  exact direct_score_update (by decide)
    low_61_triple_11833 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow61 11897 11941 = 29246357088016607282495544142008313141886378 ∧
    directGain lowRow61 11941 12007 = 29101750924896297346072647746108516444500058 ∧
    directGain lowRow61 12007 12073 = 28898855573701340058329598019011896376344993 ∧
    directGain lowRow61 12073 12119 = 24621923811353817255991997272908269686060420 ∧
    directGain lowRow61 12119 12163 = 20423997013032972818919144412934777893297990 ∧
    directGain lowRow61 12163 12227 = 16251591255288432680506569231101077110158110 ∧
    directGain lowRow61 12227 12269 = 24274733890989131656072588357787986620894220 ∧
    directGain lowRow61 12269 12323 = 20147127337624123002962089919412893174544760 ∧
    directGain lowRow61 12323 12347 = 12034818890748208128418178701755403689322060 ∧
    directGain lowRow61 12347 12391 = 15983575896050193199986108114531032062869200 ∧
    directGain lowRow61 12391 12421 = 15935501224079696785792383451610792715248100 ∧
    directGain lowRow61 12421 12457 = 15883775566219297969223163401965196090697290 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11897) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 11941) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12007) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12073) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12119) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12163) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12227) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12269) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12323) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12347) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12391) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12421) _]
  decide +kernel

/-- Update the triple score by adding bases above 11897 through 11941. -/
theorem low_61_triple_11941 :
    directScore lowRow61 3 11941 = 46003958071296869726056855188117434252420059315 := by
  exact direct_score_update (by decide)
    low_61_triple_11897 gains15.1 (by decide)

/-- Update the triple score by adding bases above 11941 through 12007. -/
theorem low_61_triple_12007 :
    directScore lowRow61 3 12007 = 46120365074996454915441145779101868318198059547 := by
  exact direct_score_update (by decide)
    low_61_triple_11941 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 12007 through 12073. -/
theorem low_61_triple_12073 :
    directScore lowRow61 3 12073 = 46235960497291260275674464171177915903703439519 := by
  exact direct_score_update (by decide)
    low_61_triple_12007 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12073 through 12119. -/
theorem low_61_triple_12119 :
    directScore lowRow61 3 12119 = 46334448192536675544698432160269548982447681199 := by
  exact direct_score_update (by decide)
    low_61_triple_12073 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12119 through 12163. -/
theorem low_61_triple_12163 :
    directScore lowRow61 3 12163 = 46416144180588807435974108737921288094020873159 := by
  exact direct_score_update (by decide)
    low_61_triple_12119 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12163 through 12227. -/
theorem low_61_triple_12227 :
    directScore lowRow61 3 12227 = 46481150545609961166696135014845692402461505599 := by
  exact direct_score_update (by decide)
    low_61_triple_12163 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12227 through 12269. -/
theorem low_61_triple_12269 :
    directScore lowRow61 3 12269 = 46578249481173917693320425368276844348945082479 := by
  exact direct_score_update (by decide)
    low_61_triple_12227 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12269 through 12323. -/
theorem low_61_triple_12323 :
    directScore lowRow61 3 12323 = 46658837990524414185332273727954495921643261519 := by
  exact direct_score_update (by decide)
    low_61_triple_12269 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12323 through 12347. -/
theorem low_61_triple_12347 :
    directScore lowRow61 3 12347 = 46706977266087407017845946442761517536400549759 := by
  exact direct_score_update (by decide)
    low_61_triple_12323 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12347 through 12391. -/
theorem low_61_triple_12391 :
    directScore lowRow61 3 12391 = 46770911569671607790645890875219641664652026559 := by
  exact direct_score_update (by decide)
    low_61_triple_12347 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12391 through 12421. -/
theorem low_61_triple_12421 :
    directScore lowRow61 3 12421 = 46834653574567926577789060409026084835513018959 := by
  exact direct_score_update (by decide)
    low_61_triple_12391 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12421 through 12457. -/
theorem low_61_triple_12457 :
    directScore lowRow61 3 12457 = 46898188676832803769665953062633945619875808119 := by
  exact direct_score_update (by decide)
    low_61_triple_12421 gains15.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
