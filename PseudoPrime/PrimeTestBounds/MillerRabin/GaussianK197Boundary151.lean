/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary150
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 151 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 12 proposed prime-power events for the signed walk. -/
private noncomputable def events1128006 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 12 1128031 0xe1c140a08220210023406]

private theorem check_1128006 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1128225 1128006
        1127845499699395881 events1128006 =
      true := by
  decide +kernel

private theorem psi_ticks_1128225 :
    (1128012732530101226 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1128225 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1128006 (by decide)
      psi_ticks_1128006 check_1128006
  have ht :
    events1128006.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1127845499699395881 =
      1128012732530101226 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 392 proposed prime-power events for the signed walk. -/
private noncomputable def events1128225 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1128227 0x1602100614040e0c060c0604022e12061e0e0a0216240c0206040224040e06,
      k197PrimeRun 32 1128629 0x20406060e10020a42020a1e020604060218060408060a0606180612020408,
      k197PrimeRun 32 1128977 0x6180a0818180a1406181e180c040218120a0614061002063c0a0e06101202,
      k197PrimeRun 32 1129441 0x60a0c1e0218060a060c0c12060e101418101a060a022404080a0c020a1212,
      k197PrimeRun 8 1129853 0x60636081c0206, [⟨1129969, 1063, 2⟩],
      k197PrimeRun 32 1129991 0x20c0406260a081e041206060608060a060e2e3c0806121218040608100c14,
      k197PrimeRun 32 1130447 0x422408060402041406240412080c06101a0a020a020622060212221a041a18,
      k197PrimeRun 32 1130939 0x61024020a060e10061a0a181206020a080a1404021c02182a120604020408,
      k197PrimeRun 32 1131331 0x20c0a06141806120a0e0c301006180e120c0c040c0e10020610121a0a020a,
      k197PrimeRun 32 1131763 0x16240210201804360606180c0210061202041e020c0606120a0206160c1206,
      k197PrimeRun 32 1132223 0x61802040e1006140c0a0804080c0a06081012060e060a3c0c0c080a200a1a,
      k197PrimeRun 32 1132639 0x16080c040204080a141006080a1a0610260c1206041e0e1218120606061204,
      k197PrimeRun 31 1133047 0x16020a084806160218100e10180204120c081c020606040e0a02103c1206]

private theorem check_1128225 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-260000000000000) 1133506 1128225
        1128012732530101226 events1128225 =
      true := by
  decide +kernel

private theorem floor_1128225 {x : ℝ} (hx : 1128225 ≤ x) (hy : x ≤ 1133506) :
    -260 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1128225 psi_ticks_1128225
      check_1128225 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1133506 :
    (1133469635658369755 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1133506 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1128225 (by decide)
      psi_ticks_1128225 check_1128225
  have ht :
    events1128225.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1128012732530101226 =
      1133469635658369755 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 395 proposed prime-power events for the signed walk. -/
private noncomputable def events1133506 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1133507 0x420040608060a080a140c2e2a0602041206020a080a021e0c1c0e040e0606,
      k197PrimeRun 32 1133903 0xc100c1806022e06080a060c0206061822080c0c0406062a1208040c0e1608,
      k197PrimeRun 32 1134313 0xc320a0606061206121e08041404180210180e1006020c12060610120c024c,
      k197PrimeRun 32 1134787 0x100c1a0412080a020406120228020a02120c0a062006101806060816140a18,
      k197PrimeRun 32 1135201 0x60e0a0e061042121e0e120c0a0210082404180606240804120e0604080c10,
      k197PrimeRun 32 1135699 0x6040e0a0c2a021c060c1e02060a0c0c060c0206060a060c2a1a120c0a0804,
      k197PrimeRun 32 1136089 0x4a0610020a20061204061406120a02120a0c3206040612141e061206060616,
      k197PrimeRun 32 1136567 0x120c1204141c1a0a020c06042a12081602121e0a08040e060406081006080c,
      k197PrimeRun 32 1136981 0x120c14043e040810181208100e041406180c040216021c1218261606021002,
      k197PrimeRun 32 1137481 0x204020c06042a060206160e12060a1a1e0406081e10022a10020412021816,
      k197PrimeRun 32 1137911 0x402100210021602045a24181e0c18060e0a14061e04261c0e040e06101208,
      k197PrimeRun 32 1138441 0xe0412022410060e060a08040c0e16020606120a022e0216080c1c241a060a,
      k197PrimeRun 11 1138883 0x4020a080c0604261212]

private theorem check_1133506 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-260000000000000) 1139006 1133506
        1133469635658369755 events1133506 =
      true := by
  decide +kernel

private theorem floor_1133506 {x : ℝ} (hx : 1133506 ≤ x) (hy : x ≤ 1139006) :
    -260 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1133506 psi_ticks_1133506
      check_1133506 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1139006 :
    (1138977198876975461 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1139006 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1133506 (by decide)
      psi_ticks_1133506 check_1133506
  have ht :
    events1133506.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1133469635658369755 =
      1138977198876975461 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 384 proposed prime-power events for the signed walk. -/
private noncomputable def events1139006 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1139011 0xa020a26100e062218080c1002040e04060e0a0c1e062c040212240616121e,
      k197PrimeRun 32 1139491 0x6022806020a0206180c1c06021e18041a04020c2e240e10080a080a02100c,
      k197PrimeRun 32 1139921 0x18060408120c1608160818040e061e0622060e0606040612020a62041e081e,
      k197PrimeRun 32 1140421 0xa1e080408042c10261c0c0c060c022812082206020618062806180e0a080a,
      k197PrimeRun 32 1140913 0xe0a020c06043020100e06060406060e06160602040e0412080a06080a1410,
      k197PrimeRun 32 1141271 0x32060c10022218021e0a0206101e180618061a0a0206161e02100c020a0206,
      k197PrimeRun 32 1141739 0xa140a021c022e0e0a120212040e041e02040e28081e040e040c180c200c12,
      k197PrimeRun 32 1142233 0x101a1222061404140a1e0204140a2a08221a040204140c0a18080a06140604,
      k197PrimeRun 3 1142707 0x161e, [⟨1142761, 1069, 2⟩],
      k197PrimeRun 32 1142773 0xa02100204060804021c062a020a120c060608120a120c0e040c0c14060604,
      k197PrimeRun 32 1143113 0x120c020a0e0c162a060804241a101418062a10020c0c120c0406181a06121e,
      k197PrimeRun 32 1143643 0x6060224161418120c061812060406320624160c080604240e1e1612120e04,
      k197PrimeRun 28 1144163 0x1006180c021612060e1608060a061a0a0c02060a0c06140c120a14]

private theorem check_1139006 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-260000000000000) 1144506 1139006
        1138977198876975461 events1139006 =
      true := by
  decide +kernel

private theorem floor_1139006 {x : ℝ} (hx : 1139006 ≤ x) (hy : x ≤ 1144506) :
    -260 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1139006 psi_ticks_1139006
      check_1139006 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1144506 :
    (1144326285783487154 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1144506 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1139006 (by decide)
      psi_ticks_1139006 check_1139006
  have ht :
    events1139006.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1138977198876975461 =
      1144326285783487154 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 90 proposed prime-power events for the signed walk. -/
private noncomputable def events1144506 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1144511 0xc0c04020c0a020a1e0e281a120c04021e0a0e0a0e160e040e102408060408,
      k197PrimeRun 32 1144939 0x1e02040c0804060c0c2a0e0a0c02101e020c16080610120224120a0c08160c,
      k197PrimeRun 26 1145369 0x402120a14041e24020a12360204180c121220121206060a02]

private theorem check_1144506 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-260000000000000) 1145754 1144506
        1144326285783487154 events1144506 =
      true := by
  decide +kernel

private theorem floor_1144506 {x : ℝ} (hx : 1144506 ≤ x) (hy : x ≤ 1145754) :
    -260 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1144506 psi_ticks_1144506
      check_1144506 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 151. -/
public theorem psi_ticks_1145754 :
    (1145581876806749156 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1145754 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1144506 (by decide)
      psi_ticks_1144506 check_1144506
  have ht :
    events1144506.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1144326285783487154 =
      1145581876806749156 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 151. -/
public theorem psi_gaussian_part151_0 {x : ℝ} (hl : 1128225 ≤ x) (hu : x ≤ 1145754) :
    -260 ≤ Chebyshev.psi x - x := by
  by_cases h1133506 : x ≤ 1133506
  · exact floor_1128225 hl h1133506
  by_cases h1139006 : x ≤ 1139006
  · exact floor_1133506 (le_of_not_ge h1133506) h1139006
  by_cases h1144506 : x ≤ 1144506
  · exact floor_1139006 (le_of_not_ge h1139006) h1144506
  exact floor_1144506 (le_of_not_ge h1144506) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
