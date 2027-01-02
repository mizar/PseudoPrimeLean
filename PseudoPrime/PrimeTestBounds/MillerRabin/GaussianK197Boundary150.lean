/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary149
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 150 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 19 proposed prime-power events for the signed walk. -/
private noncomputable def events1110396 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 19 1110397 0x160204240602060a0204260c1210060e0c04]

private theorem check_1110396 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1110615 1110396
        1110303165515533415 events1110396 =
      true := by
  decide +kernel

private theorem psi_ticks_1110615 :
    (1110567651542625695 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1110615 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1110396 (by decide)
      psi_ticks_1110396 check_1110396
  have ht :
    events1110396.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1110303165515533415 =
      1110567651542625695 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 393 proposed prime-power events for the signed walk. -/
private noncomputable def events1110615 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1110617 0xa0e0406020c060a0c020a02041a06161412040e18061e100806041e0c181a,
      k197PrimeRun 32 1111013 0x18060e120a0c06200c06180c1c06021606020c0c063c04060e0a08060c0a08,
      k197PrimeRun 32 1111427 0x280806100e100e040c08100e06060a0c023c040e0606040c200604200a0e06,
      k197PrimeRun 32 1111853 0x41e26041a0c0c04020a0210060e060604140a1e06080c18040e100c181e0e,
      k197PrimeRun 32 1112291 0xa021c0c0e060a0c02060c061806041a060604361806020c0a080a02060a20,
      k197PrimeRun 32 1112677 0x18100e0a081c06060c060c140a0c022818020406200a021e0a06020610120c,
      k197PrimeRun 32 1113089 0x1e060c120a140a1e12021606180c12023c040e1216020406060810080c220e,
      k197PrimeRun 32 1113569 0xc1606140a0804082a0c04060e04320c040606081620060a0222181a120c12,
      k197PrimeRun 32 1114037 0x10060804121814041a10140c2e02040e0a020a0c081c060e222a06300e0a02,
      k197PrimeRun 32 1114541 0x160210120e0a0c081204062a06140a020c0c040c140406260c0a0e04061208,
      k197PrimeRun 32 1114937 0x120c16020616021804021c020a14123a0e040e0a120e1c02100c0c0e041a06,
      k197PrimeRun 32 1115399 0x100c12020a121a1008061c12020606060a0c06020c12041e0e04021c020a08,
      k197PrimeRun 9 1115767 0x160e04082a100204]

private theorem check_1110615 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1115896 1110615
        1110567651542625695 events1110615 =
      true := by
  decide +kernel

private theorem floor_1110615 {x : ℝ} (hx : 1110615 ≤ x) (hy : x ≤ 1115896) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1110615 psi_ticks_1110615
      check_1110615 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1115896 :
    (1116039298895281741 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1115896 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1110615 (by decide)
      psi_ticks_1110615 check_1110615
  have ht :
    events1110615.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1110567651542625695 =
      1116039298895281741 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 393 proposed prime-power events for the signed walk. -/
private noncomputable def events1115896 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1115899 0xc30180a080a02100c0804141c060e160e0a1e1a100e183408062e0c060c0c,
      k197PrimeRun 32 1116439 0x4021c06021e0c3a02062a1812060c04061e08160216061218081204080c0a,
      k197PrimeRun 32 1116911 0xc02061606060e06042c16081024060c1406040c180204060804140c22061a,
      k197PrimeRun 32 1117349 0x402100c141c02060c04300204020a0c1a04241806020406080c0c06360c12,
      k197PrimeRun 32 1117769 0xa0c1412160e04020a02060a140618040602120c0c0c0a062a0204020c0618,
      k197PrimeRun 32 1118137 0x6181e1e02042408160e042604121a1608181608060c18062a10060828020a,
      k197PrimeRun 32 1118713 0x20a08240612120406140a121802040204060e0a12020a0e0406180c0e0604,
      k197PrimeRun 32 1119077 0x41a0c04120c141c020432182e06081e10140414120c1c0e062a0a300c120e,
      k197PrimeRun 32 1119659 0x4200c1606081620122a0a022206240806220204080a060e2a041a0a06120e,
      k197PrimeRun 32 1120159 0x4020c0a020406060212161e062016060e0c1002060a0c020c06221208181c,
      k197PrimeRun 32 1120549 0x120c160c061404080c04020a1806020c040c180e0604020c100614100e0418,
      k197PrimeRun 32 1120907 0x4200408120a120c020a061a042a080a20040e060406061218080412140606,
      k197PrimeRun 9 1121317 0x20406080c0a0e10]

private theorem check_1115896 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1121396 1115896
        1116039298895281741 events1115896 =
      true := by
  decide +kernel

private theorem floor_1115896 {x : ℝ} (hx : 1115896 ≤ x) (hy : x ≤ 1121396) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1115896 psi_ticks_1115896
      check_1115896 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1121396 :
    (1121512891860182992 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1121396 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1115896 (by decide)
      psi_ticks_1115896 check_1115896
  have ht :
    events1115896.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1116039298895281741 =
      1121512891860182992 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 374 proposed prime-power events for the signed walk. -/
private noncomputable def events1121396 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1121423 0x628060822201c0204020c520e1008060412141608162a0e041e3806040c08,
      k197PrimeRun 32 1122001 0x60408160812045004020c0604120e2e021612020402120a0c0212120c0c1c,
      k197PrimeRun 32 1122449 0xe2a040e180c1e101e3204080a12141204140c0414180c10141204260a0e12,
      k197PrimeRun 32 1123051 0x406260a021804080c120a0216080c04180c14100c020616081e18220c021c,
      k197PrimeRun 32 1123501 0x406061a221e1e06020a140a06021602100e060a1404081606080c0a0e060a,
      k197PrimeRun 32 1123897 0x41802100c140a060632060a0c06061404200a0e1c14060c0a080c0c0a0804,
      k197PrimeRun 32 1124303 0x1e0a0816140c06160606082406040c140a14163c06020408062e081002220e,
      k197PrimeRun 32 1124797 0x8060a18021008040c060c0c2c180c040c0806040e0c065202220212060406,
      k197PrimeRun 32 1125221 0x6121e120a020a02120a1e14060424020c0c060a0c1202100e060622180620,
      k197PrimeRun 3 1125679 0xc16, [⟨1125721, 1061, 2⟩],
      k197PrimeRun 32 1125739 0x61c080a0c1e421a180a022812140c0a080a0204081c0e180a0c0e041a0418,
      k197PrimeRun 32 1126259 0x20c161e12021008100e04060c12180210021216020a061404060818061e18,
      k197PrimeRun 18 1126667 0x1c020c0406060824060a0c0828080a1802]

private theorem check_1121396 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1126896 1121396
        1121512891860182992 events1121396 =
      true := by
  decide +kernel

private theorem floor_1121396 {x : ℝ} (hx : 1121396 ≤ x) (hy : x ≤ 1126896) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1121396 psi_ticks_1121396
      check_1121396 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1126896 :
    (1126716726713776252 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1126896 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1121396 (by decide)
      psi_ticks_1121396 check_1121396
  have ht :
    events1121396.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1121512891860182992 =
      1126716726713776252 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 81 proposed prime-power events for the signed walk. -/
private noncomputable def events1126896 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1126897 0xc02060610120e0a0c060c0c0e060a0e041a0c0a141e0c0604120c08120a42,
      k197PrimeRun 32 1127333 0x1a28121406100c0c0e100e0c041406040e062e08060420040e0a020c0a0812,
      k197PrimeRun 17 1127773 0xa020c0c0a24140a18080c180406021c]

private theorem check_1126896 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1128006 1126896
        1126716726713776252 events1126896 =
      true := by
  decide +kernel

private theorem floor_1126896 {x : ℝ} (hx : 1126896 ≤ x) (hy : x ≤ 1128006) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1126896 psi_ticks_1126896
      check_1126896 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 150. -/
public theorem psi_ticks_1128006 :
    (1127845499699395881 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1128006 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1126896 (by decide)
      psi_ticks_1126896 check_1126896
  have ht :
    events1126896.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1126716726713776252 =
      1127845499699395881 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 150. -/
public theorem psi_gaussian_part150_0 {x : ℝ} (hl : 1110615 ≤ x) (hu : x ≤ 1128006) :
    -268 ≤ Chebyshev.psi x - x := by
  by_cases h1115896 : x ≤ 1115896
  · exact floor_1110615 hl h1115896
  by_cases h1121396 : x ≤ 1121396
  · exact floor_1115896 (le_of_not_ge h1115896) h1121396
  by_cases h1126896 : x ≤ 1126896
  · exact floor_1121396 (le_of_not_ge h1121396) h1126896
  exact floor_1126896 (le_of_not_ge h1126896) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
