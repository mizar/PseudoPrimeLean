/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow34Prefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 34 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow34 1128 1143 = 114979255643958695070586126903307998632852 ∧
    directGain lowRow34 1143 1151 = 112967696860604154402575333476926124808250 ∧
    directGain lowRow34 1151 1159 = 112787619816814155802095780170118456042350 ∧
    directGain lowRow34 1159 1167 = 111893347291365616794914769776426319223630 ∧
    directGain lowRow34 1167 1175 = 111185738373676293466193014448217910372040 ∧
    directGain lowRow34 1175 1183 = 110310992070102953727967269557498864589687 ∧
    directGain lowRow34 1183 1191 = 109791319499798891576879280808006342393443 ∧
    directGain lowRow34 1191 1199 = 109275189812495995775927315669989922777208 ∧
    directGain lowRow34 1199 1207 = 108593030415458750367296748376237058550892 ∧
    directGain lowRow34 1207 1215 = 107581828644379727428920665949816030034438 ∧
    directGain lowRow34 1215 1223 = 213998001258633419894133398760145695511408 ∧
    directGain lowRow34 1223 1239 = 317949708011172170220004771982479159426664 ∧
    directGain lowRow34 1239 1263 = 208469171908294683792374686482745436676214 ∧
    directGain lowRow34 1263 1278 = 102424145381480639954926228720703548515676 ∧
    directGain lowRow34 1278 1286 = 204229065979061630508366179396836241060396 ∧
    directGain lowRow34 1286 1302 = 404321424832774575870919152851188475547238 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1128) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1143) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1151) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1159) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1167) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1175) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1183) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1191) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1199) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1207) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1215) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1223) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1239) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1263) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1278) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1286) _]
  decide +kernel

/-- Score at cutoff 1143 after accounting for bases above 1128. -/
theorem low_34_score_1143 :
    directScore lowRow34 3 1143 = 140590692384158460400106346577292206327271037 := by
  exact direct_score_update (by decide)
    low_34_score_1128 gains.1 (by decide)

/-- Score at cutoff 1151 after accounting for bases above 1143. -/
theorem low_34_score_1151 :
    directScore lowRow34 3 1151 = 141042563171600877017716647911199910826504037 := by
  exact direct_score_update (by decide)
    low_34_score_1143 gains.2.1 (by decide)

/-- Score at cutoff 1159 after accounting for bases above 1151. -/
theorem low_34_score_1159 :
    directScore lowRow34 3 1159 = 141493713650868133640925031031880384650673437 := by
  exact direct_score_update (by decide)
    low_34_score_1151 gains.2.2.1 (by decide)

/-- Score at cutoff 1167 after accounting for bases above 1159. -/
theorem low_34_score_1167 :
    directScore lowRow34 3 1167 = 141941287040033596108104690110986089927567957 := by
  exact direct_score_update (by decide)
    low_34_score_1159 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1175 after accounting for bases above 1167. -/
theorem low_34_score_1175 :
    directScore lowRow34 3 1175 = 142386029993528301281969462168778961569056117 := by
  exact direct_score_update (by decide)
    low_34_score_1167 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1183 after accounting for bases above 1175. -/
theorem low_34_score_1183 :
    directScore lowRow34 3 1183 = 142827273961808713096881331247008957027414865 := by
  exact direct_score_update (by decide)
    low_34_score_1175 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1191 after accounting for bases above 1183. -/
theorem low_34_score_1191 :
    directScore lowRow34 3 1191 = 143266439239807908663188848370240982396988637 := by
  exact direct_score_update (by decide)
    low_34_score_1183 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1199 after accounting for bases above 1191. -/
theorem low_34_score_1199 :
    directScore lowRow34 3 1199 = 143703539999057892646292557632920942088097469 := by
  exact direct_score_update (by decide)
    low_34_score_1191 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1207 after accounting for bases above 1199. -/
theorem low_34_score_1207 :
    directScore lowRow34 3 1207 = 144137912120719727647761744626425890322301037 := by
  exact direct_score_update (by decide)
    low_34_score_1199 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1215 after accounting for bases above 1207. -/
theorem low_34_score_1215 :
    directScore lowRow34 3 1215 = 144568239435297246557477427290225154442438789 := by
  exact direct_score_update (by decide)
    low_34_score_1207 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1223 after accounting for bases above 1215. -/
theorem low_34_score_1223 :
    directScore lowRow34 3 1223 = 145424231440331780237053960885265737224484421 := by
  exact direct_score_update (by decide)
    low_34_score_1215 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1239 after accounting for bases above 1223. -/
theorem low_34_score_1239 :
    directScore lowRow34 3 1239 = 146696030272376468917933979973195653862191077 := by
  exact direct_score_update (by decide)
    low_34_score_1223 gains.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1263 after accounting for bases above 1239. -/
theorem low_34_score_1263 :
    directScore lowRow34 3 1263 = 147529906960009647653103478719126635608895933 := by
  exact direct_score_update (by decide)
    low_34_score_1239 gains.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1278 after accounting for bases above 1263. -/
theorem low_34_score_1278 :
    directScore lowRow34 3 1278 = 147939603541535570212923183634009449802958637 := by
  exact direct_score_update (by decide)
    low_34_score_1263 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1286 after accounting for bases above 1278. -/
theorem low_34_score_1286 :
    directScore lowRow34 3 1286 = 148756519805451816734956648351596794767200221 := by
  exact direct_score_update (by decide)
    low_34_score_1278 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1302 after accounting for bases above 1286. -/
theorem low_34_score_1302 :
    directScore lowRow34 3 1302 = 150373805504782915038440324963001548669389173 := by
  exact direct_score_update (by decide)
    low_34_score_1286 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
