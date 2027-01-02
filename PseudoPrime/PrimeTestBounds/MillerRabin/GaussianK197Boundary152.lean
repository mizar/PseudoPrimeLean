/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary151
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 152 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 12 proposed prime-power events for the signed walk. -/
private noncomputable def events1145754 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 12 1145773 0x48021818060c1c02040810]

private theorem check_1145754 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1145974 1145754
        1145581876806749156 events1145754 =
      true := by
  decide +kernel

private theorem psi_ticks_1145974 :
    (1145749296538996424 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1145974 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1145754 (by decide)
      psi_ticks_1145754 check_1145754
  have ht :
    events1145754.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1145581876806749156 =
      1145749296538996424 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 383 proposed prime-power events for the signed walk. -/
private noncomputable def events1145974 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1145983 0xa14041a28020606101814100206101a122a0426240a2406080c1606062610,
      k197PrimeRun 32 1146529 0x80c100804060e0a020402040602060a20040e04060612080a500c0a140604,
      k197PrimeRun 32 1146881 0x402040c0210140402040e1c0e0a0e041a06100804120c14160e06100e061e,
      k197PrimeRun 32 1147271 0x1e021008160804080406320408240406020a0e04060816081c0c081e041802,
      k197PrimeRun 32 1147697 0xc1e2a0604380c0a0228080a200a060c260a1206082e02161a22141606020c,
      k197PrimeRun 32 1148263 0x2100c0e06040e1012081606200c160e06060c2410320a12140c100e04021c,
      k197PrimeRun 32 1148737 0x180406061446020610140a080a080406080610080c2a0c0a1202400c08060a,
      k197PrimeRun 32 1149193 0x806060c0a140c060c060a06120c1e0e04061e0c0c082218181a0402060c10,
      k197PrimeRun 32 1149607 0x61a0424020604081c1802040c0e061602280e180604140c300a121404120c,
      k197PrimeRun 32 1150073 0x8162a180204060806220c02280834060e0c04020c0c0418080a02160e1608,
      k197PrimeRun 32 1150531 0x204060e0a0e2806080606100206040c0e100e0c04060212160618120e0a06,
      k197PrimeRun 31 1150879 0x806040c0c0618020a080c061c18060e06060a0614220e10080a0c060c1e]

private theorem check_1145974 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-382000000000000) 1151254 1145974
        1145749296538996424 events1145974 =
      true := by
  decide +kernel

private theorem floor_1145974 {x : ℝ} (hx : 1145974 ≤ x) (hy : x ≤ 1151254) :
    -382 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1145974 psi_ticks_1145974
      check_1145974 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1151254 :
    (1151093728020766143 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1151254 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1145974 (by decide)
      psi_ticks_1145974 check_1145974
  have ht :
    events1145974.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1145749296538996424 =
      1151093728020766143 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 395 proposed prime-power events for the signed walk. -/
private noncomputable def events1151254 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1151287 0x6020c0a120804060c0c2012240a021c020a0e040c020a060e061e060a0e10,
      k197PrimeRun 32 1151671 0x1c0206160c020622080618060606121e161e02060c361c1a060a08100c0e10,
      k197PrimeRun 32 1152157 0xe040606060206223e04060810480216060810180614041a36062806120204,
      k197PrimeRun 32 1152677 0xa1a0a060816060e0604080a260414041a0618102a0602120a020406121a1e,
      k197PrimeRun 32 1153123 0x4140402100c081c1a1206061c200a060c0206040e04080c1006060e040618,
      k197PrimeRun 32 1153511 0xc2c062e1e141204260c16080a06021608220626041a040c080c0414160e06,
      k197PrimeRun 32 1154033 0x12140a200a060e0c040c0c02061818040606060e1806040e1e060444040806,
      k197PrimeRun 32 1154467 0x100e0406180e1c021e1212100e1036020c061e16020c04020a0c0218042406,
      k197PrimeRun 32 1154947 0x101802043806121e1008060a0c200a1202161406041a0a082202100e100216,
      k197PrimeRun 32 1155431 0x80a0c06025818060204081e0616020a0204020406180828021c2604080c06,
      k197PrimeRun 32 1155863 0x2e0e061e0c0c0a0806220204020c06040c14060406080a060806040c060224,
      k197PrimeRun 32 1156229 0xe16180e0c040e16121a040216020414101202180a0614040606140a0c1202,
      k197PrimeRun 11 1156633 0x406140a020a12260604]

private theorem check_1151254 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-382000000000000) 1156754 1151254
        1151093728020766143 events1151254 =
      true := by
  decide +kernel

private theorem floor_1151254 {x : ℝ} (hx : 1151254 ≤ x) (hy : x ≤ 1156754) :
    -382 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1151254 psi_ticks_1151254
      check_1151254 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1156754 :
    (1156607455458954576 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1156754 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1151254 (by decide)
      psi_ticks_1151254 check_1151254
  have ht :
    events1151254.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1151093728020766143 =
      1156607455458954576 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 400 proposed prime-power events for the signed walk. -/
private noncomputable def events1156754 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1156769 0x6021204080c1c140c16080604061410060e220e161422180218040c06120e,
      k197PrimeRun 32 1157213 0x60c120c1612081c0c02280c18140c0c060610020606220e10060608060a0e,
      k197PrimeRun 32 1157641 0x6221a04140a0810181e1a04120c0204022812020c0a021210020a021c021c,
      k197PrimeRun 32 1158089 0xa080606041e080c060c06161412060a060816080c041e0e060a1a16060c20,
      k197PrimeRun 32 1158523 0x1210060e0402161e08040e18061e0406140a0e0c0402040e0612120a020a06,
      k197PrimeRun 32 1158887 0x22140c0c10020a021c020a02220e0c240408060a0e120414060a0e10081e24,
      k197PrimeRun 32 1159339 0x80a1e0216020a380c2e020c1020040e06240a08061c1a1012060218040c2a,
      k197PrimeRun 32 1159877 0x60a081c18060206061c0c060e060c12221410021e0c040c0806300a080c0c,
      k197PrimeRun 32 1160309 0x2004180816141c0e100c021818060a0c0c060e0a02040e1006240804082208,
      k197PrimeRun 32 1160771 0x614061806060a0e120c0a061404060c020406180c0e10080a1a1c02180624,
      k197PrimeRun 32 1161203 0x412080c0a02040606120e0604022202041a1c0c0e04181406160206060a0e,
      k197PrimeRun 32 1161553 0x62a021002240a06060e060a0804260a0e0604082e0c08180c0a120212121c,
      k197PrimeRun 16 1162009 0xa0e06041a401e060c020c0612061c]

private theorem check_1156754 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-382000000000000) 1162254 1156754
        1156607455458954576 events1156754 =
      true := by
  decide +kernel

private theorem floor_1156754 {x : ℝ} (hx : 1156754 ≤ x) (hy : x ≤ 1162254) :
    -382 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1156754 psi_ticks_1156754
      check_1156754 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1162254 :
    (1162192856240012341 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1162254 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1156754 (by decide)
      psi_ticks_1156754 check_1156754
  have ht :
    events1156754.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1156607455458954576 =
      1162192856240012341 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 118 proposed prime-power events for the signed walk. -/
private noncomputable def events1162254 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1162261 0x21608060a020c0c040204081606080c0a080a1e062c060616121206120210,
      k197PrimeRun 32 1162631 0xc08040608060a14060412020a08062e0e041212020a0c0212120412060e12,
      k197PrimeRun 32 1162991 0x412260a060612020a0e120c0a080c0406060c08120a0204081e061006080c,
      k197PrimeRun 22 1163339 0xc0210021606180608160e180406061a0a0806400e]

private theorem check_1162254 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-382000000000000) 1163641 1162254
        1162192856240012341 events1162254 =
      true := by
  decide +kernel

private theorem floor_1162254 {x : ℝ} (hx : 1162254 ≤ x) (hy : x ≤ 1163641) :
    -382 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1162254 psi_ticks_1162254
      check_1162254 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 152. -/
public theorem psi_ticks_1163641 :
    (1163840898845280702 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1163641 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1162254 (by decide)
      psi_ticks_1162254 check_1162254
  have ht :
    events1162254.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1162192856240012341 =
      1163840898845280702 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 152. -/
public theorem psi_gaussian_part152_0 {x : ℝ} (hl : 1145974 ≤ x) (hu : x ≤ 1163641) :
    -382 ≤ Chebyshev.psi x - x := by
  by_cases h1151254 : x ≤ 1151254
  · exact floor_1145974 hl h1151254
  by_cases h1156754 : x ≤ 1156754
  · exact floor_1151254 (le_of_not_ge h1151254) h1156754
  by_cases h1162254 : x ≤ 1162254
  · exact floor_1156754 (le_of_not_ge h1156754) h1162254
  exact floor_1162254 (le_of_not_ge h1162254) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
