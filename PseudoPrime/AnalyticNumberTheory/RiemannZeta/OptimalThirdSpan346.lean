/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced16
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced31
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced46
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced61
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced76
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced91
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced106
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced121
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced136
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced151
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced166
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced181
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced196
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced211
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced226
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced241
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced256
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced271
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced286
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced301
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced316
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced331
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdReduced346
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMixedBand
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortGeometry3500
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdChirpChecks
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdInitial

/-! # All 347 blocks of the third grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Given the suffix at rotation 46, prepend the verified runs from 1 through 46. -/
private theorem third_span_46 {k : ℕ} (h : ThirdGridTail thirdState46 k) :
    ThirdGridTail thirdState0 (k + 46) :=
  let h31 := third_extend_36 (third_extend_41 (third_extend_46 h))
  let h16 := third_extend_21 (third_extend_26 (third_extend_31 h31))
  third_extend_6 (third_extend_11 (third_extend_16 h16))

/-- Given the suffix at rotation 91, prepend the verified runs from 47 through 91. -/
private theorem third_span_91 {k : ℕ} (h : ThirdGridTail thirdState91 k) :
    ThirdGridTail thirdState46 (k + 45) :=
  let h76 := third_extend_81 (third_extend_86 (third_extend_91 h))
  let h61 := third_extend_66 (third_extend_71 (third_extend_76 h76))
  third_extend_51 (third_extend_56 (third_extend_61 h61))

/-- Given the suffix at rotation 136, prepend the verified runs from 92 through 136. -/
private theorem third_span_136 {k : ℕ} (h : ThirdGridTail thirdState136 k) :
    ThirdGridTail thirdState91 (k + 45) :=
  let h121 := third_extend_126 (third_extend_131 (third_extend_136 h))
  let h106 := third_extend_111 (third_extend_116 (third_extend_121 h121))
  third_extend_96 (third_extend_101 (third_extend_106 h106))

/-- Given the suffix at rotation 181, prepend the verified runs from 137 through 181. -/
private theorem third_span_181 {k : ℕ} (h : ThirdGridTail thirdState181 k) :
    ThirdGridTail thirdState136 (k + 45) :=
  let h166 := third_extend_171 (third_extend_176 (third_extend_181 h))
  let h151 := third_extend_156 (third_extend_161 (third_extend_166 h166))
  third_extend_141 (third_extend_146 (third_extend_151 h151))

/-- Given the suffix at rotation 226, prepend the verified runs from 182 through 226. -/
private theorem third_span_226 {k : ℕ} (h : ThirdGridTail thirdState226 k) :
    ThirdGridTail thirdState181 (k + 45) :=
  let h211 := third_extend_216 (third_extend_221 (third_extend_226 h))
  let h196 := third_extend_201 (third_extend_206 (third_extend_211 h211))
  third_extend_186 (third_extend_191 (third_extend_196 h196))

/-- Given the suffix at rotation 271, prepend the verified runs from 227 through 271. -/
private theorem third_span_271 {k : ℕ} (h : ThirdGridTail thirdState271 k) :
    ThirdGridTail thirdState226 (k + 45) :=
  let h256 := third_extend_261 (third_extend_266 (third_extend_271 h))
  let h241 := third_extend_246 (third_extend_251 (third_extend_256 h256))
  third_extend_231 (third_extend_236 (third_extend_241 h241))

/-- Given the suffix at rotation 316, prepend the verified runs from 272 through 316. -/
private theorem third_span_316 {k : ℕ} (h : ThirdGridTail thirdState316 k) :
    ThirdGridTail thirdState271 (k + 45) :=
  let h301 := third_extend_306 (third_extend_311 (third_extend_316 h))
  let h286 := third_extend_291 (third_extend_296 (third_extend_301 h301))
  third_extend_276 (third_extend_281 (third_extend_286 h286))

/-- Given the suffix at rotation 346, prepend the verified runs from 317 through 346. -/
private theorem third_span_346 {k : ℕ} (h : ThirdGridTail thirdState346 k) :
    ThirdGridTail thirdState316 (k + 30) :=
  let h331 := third_extend_336 (third_extend_341 (third_extend_346 h))
  third_extend_321 (third_extend_326 (third_extend_331 h331))

/-- Close the empty suffix at rotation 346 and prepend all 346 rotations. -/
theorem third_checked_1_346 : ThirdGridTail thirdState0 346 :=
  let h271 := third_span_316 (third_span_346 (k := 0) power_tail_zero)
  let h136 := third_span_181 (third_span_226 (third_span_271 h271))
  third_span_46 (third_span_91 (third_span_136 h136))

/-- Use the same 3500 certified centers as the first grid. The initial block
and all 346 verified rotations cover the third band. -/
theorem third_band_of_centers (hc : CertifiedCenters 3500) :
    ChirpBand 3500 347 2842 18200 1003 700 6.612 15373000 := by
  simpa only [Rat.cast_ofNat] using
    power_band_of_checks (r := 2842) (x := fun i ↦ optimalCenter i.val) (K := 347) (by decide)
      (by decide) rfl (short_boxes_3500 hc) third_chirp_checks third_bin_check third_initial_check
      third_state_zero third_checked_1_346

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
