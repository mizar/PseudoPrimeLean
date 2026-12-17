/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 305 through 320 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2235216, the weighted sieve and higher powers
give a lower tick at 2331929 and the corrected bounds at cutoffs 305 through 320.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_20 (h : PsiTick 2235216 2235295464398857598) :
    PsiTick 2331929 2331689594491100944 ∧
      CorrectedBoundary 2242067 (-27) ∧
      CorrectedBoundary 2248776 (-96) ∧
      CorrectedBoundary 2255468 35 ∧
      CorrectedBoundary 2261832 (-169) ∧
      CorrectedBoundary 2268350 (-252) ∧
      CorrectedBoundary 2274824 (-482) ∧
      CorrectedBoundary 2281454 (-346) ∧
      CorrectedBoundary 2287682 (-192) ∧
      CorrectedBoundary 2293479 (-155) ∧
      CorrectedBoundary 2299018 (-163) ∧
      CorrectedBoundary 2304360 (-262) ∧
      CorrectedBoundary 2309651 (-222) ∧
      CorrectedBoundary 2315118 (-154) ∧
      CorrectedBoundary 2320714 (-16) ∧
      CorrectedBoundary 2326322 124 ∧ CorrectedBoundary 2331929 157 := by
  have h :=
    h.step 2239312 2239447752210586426 4152287811728828 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2242067 2242109008099562989 2661255888976563 0 (.zero (by decide)) (by decide +kernel)
  have h305 : CorrectedBoundary 2242067 (-27) :=
    h.boundary 1497353665638149 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2246164 2246232930276936978 4123922177373989 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2246164)
  have d := d.addTrial 1499 2 (by decide +kernel)
  have d := d.addTrial 131 3 (by decide +kernel)
  have h :=
    h.step 2248776 2248921554277282889 2676436255771279 12187744574632 (d.extend (by decide))
      (by decide +kernel)
  have h306 : CorrectedBoundary 2248776 (-96) :=
    h.boundary 1499592277920903 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2252872 2252651389146892365 3729834869609476 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2255468 2255416132780942146 2764743634049781 0 (.zero (by decide)) (by decide +kernel)
  have h307 : CorrectedBoundary 2255468 35 :=
    h.boundary 1501821560638946 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2259564 2259746538805098440 4330406024156294 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2261832 2262087526350601273 2340987545502833 0 (.zero (by decide)) (by decide +kernel)
  have h308 : CorrectedBoundary 2261832 (-169) :=
    h.boundary 1503939161003530 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2265928 2266126122624967154 4038596274365881 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2268350 2268730978156960113 2604855531992959 0 (.zero (by decide)) (by decide +kernel)
  have h309 : CorrectedBoundary 2268350 (-252) :=
    h.boundary 1506104578042309 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2272446 2273048443647570008 4317465490609895 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2274824 2275551350767869531 2502907120299523 0 (.zero (by decide)) (by decide +kernel)
  have h310 : CorrectedBoundary 2274824 (-482) :=
    h.boundary 1508252299849068 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2278920 2279518330221597222 3966979453727691 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2281454 2281977809612388786 2459479390791564 0 (.zero (by decide)) (by decide +kernel)
  have h311 : CorrectedBoundary 2281454 (-346) :=
    h.boundary 1510448608857647 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2281454)
  have d := d.addTrial 1511 2 (by decide +kernel)
  have h :=
    h.step 2285550 2285762568402104479 3777438262786921 7320526928772 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2287682 2287973598186574175 2211029784469696 0 (.zero (by decide)) (by decide +kernel)
  have h312 : CorrectedBoundary 2287682 (-192) :=
    h.boundary 1512508842949357 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2291778 2292015324721894054 4041726535319879 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2293479 2293714165413530901 1698840691636847 0 (.zero (by decide)) (by decide +kernel)
  have h313 : CorrectedBoundary 2293479 (-155) :=
    h.boundary 1514423982905712 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2297576 2297697997363365817 3983831949834916 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2299018 2299265296703607349 1567299340241532 0 (.zero (by decide)) (by decide +kernel)
  have h314 : CorrectedBoundary 2299018 (-163) :=
    h.boundary 1516251628193685 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2303114 2303425568722427732 4160272018820383 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2304360 2304758722409706113 1333153687278381 0 (.zero (by decide)) (by decide +kernel)
  have h315 : CorrectedBoundary 2304360 (-262) :=
    h.boundary 1518012187039354 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2308456 2308714553540845756 3955831131139643 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2309651 2309989305642849271 1274752102003515 0 (.zero (by decide)) (by decide +kernel)
  have h316 : CorrectedBoundary 2309651 (-222) :=
    h.boundary 1519753927450099 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2313748 2313945739009174285 3956433366325014 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2315118 2315352588586146695 1406849576972410 0 (.zero (by decide)) (by decide +kernel)
  have h317 : CorrectedBoundary 2315118 (-154) :=
    h.boundary 1521551510794164 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2319214 2319236391268661343 3883802682514648 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2319214)
  have d := d.addTrial 1523 2 (by decide +kernel)
  have h :=
    h.step 2320714 2320738737953570946 1495018248222456 7328436687147 (d.extend (by decide))
      (by decide +kernel)
  have h318 : CorrectedBoundary 2320714 (-16) :=
    h.boundary 1523389313340487 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2324810 2324711126149620142 3972388196049196 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2326322 2326133096040209542 1421969890589400 0 (.zero (by decide)) (by decide +kernel)
  have h319 : CorrectedBoundary 2326322 124 :=
    h.boundary 1525228507470274 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2330418 2330267392863667728 4134296823458186 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2331929 2331689594491100944 1422201627433216 0 (.zero (by decide)) (by decide +kernel)
  have h320 : CorrectedBoundary 2331929 157 :=
    h.boundary 1527065486480524 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h305, h306, h307, h308, h309, h310, h311, h312, h313, h314, h315, h316, h317, h318, h319,
      h320⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
