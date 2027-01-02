/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary155
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 156 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 20 proposed prime-power events for the signed walk. -/
private noncomputable def events1236575 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 20 1236583 0x41208040608060a0e0408220602100e060c1c]

private theorem check_1236575 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1236796 1236575
        1236352611338535902 events1236575 =
      true := by
  decide +kernel

private theorem psi_ticks_1236796 :
    (1236633170445509831 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1236796 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1236575 (by decide)
      psi_ticks_1236575 check_1236575
  have ht :
    events1236575.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1236352611338535902 =
      1236633170445509831 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 379 proposed prime-power events for the signed walk. -/
private noncomputable def events1236796 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1236797 0xe04020408160e0c0c0a081e0c100606080606120c16140634121a1e100806,
      k197PrimeRun 32 1237253 0x22081e120414040c020a060c020606101e08100e0a060e0a0e280c0e040614,
      k197PrimeRun 32 1237721 0x120c0210080c120a1e1a04020c0a080c16140a0e04060e060a1e1406120c06,
      k197PrimeRun 32 1238129 0xe040c0c12200a0c0602060c0418020a26060a1a120402301204080a022808,
      k197PrimeRun 32 1238597 0xa2a1a0406080a1e140a0606140c120406020a021c0218060402160c1a1602,
      k197PrimeRun 32 1239001 0x161812020a060806061204081e0c16080a061a060c1c1812060e161a120a0c,
      k197PrimeRun 32 1239449 0x1026160e1e0c0a0c020a1e1a0a12180c08060a0e1212040606080a12140408,
      k197PrimeRun 32 1239899 0x18060a0c0c08060c16060e16140a062a0c0608040212060c0a12140406020c,
      k197PrimeRun 32 1240273 0xc0a02160806040816021e100e30060a14060618043c18080418021c0e0c22,
      k197PrimeRun 32 1240769 0x40608062806180c02480604121406061804080c06101a46021c0e0a0e1008,
      k197PrimeRun 32 1241269 0x8182808061006022802100206060a140a0e06040612080408120406141e16,
      k197PrimeRun 27 1241677 0x6201c0e100806060a020c04021c0e0a2a080618120a12022a16]

private theorem check_1236796 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-278000000000000) 1242075 1236796
        1236633170445509831 events1236796 =
      true := by
  decide +kernel

private theorem floor_1236796 {x : ℝ} (hx : 1236796 ≤ x) (hy : x ≤ 1242075) :
    -278 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1236796 psi_ticks_1236796
      check_1236796 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1242075 :
    (1241950597042538428 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1242075 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1236796 (by decide)
      psi_ticks_1236796 check_1236796
  have ht :
    events1236796.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1236633170445509831 =
      1241950597042538428 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 271 proposed prime-power events for the signed walk. -/
private noncomputable def events1242075 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1242089 0xe101e24020606041812020c1e1c1214120c0418020a0c02101e020c040608,
      k197PrimeRun 32 1242569 0xc0c02120c0a06022404140a120e04060608160e04061260020c0606060a20,
      k197PrimeRun 32 1243013 0x1c020406200c061c02040e04021206061c24023c1e0c0c0a060804120e0450,
      k197PrimeRun 32 1243523 0x6062606061210021608040e04062406180812120a140408161e02120c0a0e,
      k197PrimeRun 32 1243943 0x280e10020c101e060e100e0406022a101802040c020a020612061c02060a08,
      k197PrimeRun 32 1244357 0xc100e0c2812021002060c18180a020a141204080c0c0a080616080c120402,
      k197PrimeRun 32 1244753 0x12140c10080a0c181e120210080402221e0c021e100612060c020610141206,
      k197PrimeRun 32 1245191 0x2a020c060a0206221a0402041820061602121e1c021c1404121a1632360a1a,
      k197PrimeRun 15 1245767 0xa0e0c22060e100e1012080a020c]

private theorem check_1242075 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-278000000000000) 1245958 1242075
        1241950597042538428 events1242075 =
      true := by
  decide +kernel

private theorem floor_1242075 {x : ℝ} (hx : 1242075 ≤ x) (hy : x ≤ 1245958) :
    -278 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1242075 psi_ticks_1242075
      check_1242075 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1245958 :
    (1245753769771523455 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1245958 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1242075 (by decide)
      psi_ticks_1242075 check_1242075
  have ht :
    events1242075.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1241950597042538428 =
      1245753769771523455 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1245958 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1245958 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-259000000000000) 1245959 1245958
        1245753769771523455 events1245958 =
      true := by
  decide +kernel

private theorem floor_1245958 {x : ℝ} (hx : 1245958 ≤ x) (hy : x ≤ 1245959) :
    -259 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1245958 psi_ticks_1245958
      check_1245958 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1245959 :
    (1245753769771523455 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1245959 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1245958 (by decide)
      psi_ticks_1245958 check_1245958
  have ht :
    events1245958.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1245753769771523455 =
      1245753769771523455 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 125 proposed prime-power events for the signed walk. -/
private noncomputable def events1245959 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1245961 0xa0c08040806060414160c0204021c06080c064e04060c080c04181428020a,
      k197PrimeRun 32 1246363 0x61c081e0a020a060c1206080c040c020a0804060c081204200a0806040204,
      k197PrimeRun 32 1246697 0xc0a30020a060c1a0a1410080c220212180c100c0c1a0c062a180a0e160806,
      k197PrimeRun 29 1247209 0x6060816120816140606120a0210120c2a0206040e06061606140c16]

private theorem check_1245959 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-259000000000000) 1247575 1245959
        1245753769771523455 events1245959 =
      true := by
  decide +kernel

private theorem floor_1245959 {x : ℝ} (hx : 1245959 ≤ x) (hy : x ≤ 1247575) :
    -259 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1245959 psi_ticks_1245959
      check_1245959 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1247575 :
    (1247508275237658934 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1247575 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1245959 (by decide)
      psi_ticks_1245959 check_1245959
  have ht :
    events1245959.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1245753769771523455 =
      1247508275237658934 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 393 proposed prime-power events for the signed walk. -/
private noncomputable def events1247575 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 9 1247581 0xc0a0e060a0c080a, [⟨1247689, 1117, 2⟩],
      k197PrimeRun 32 1247693 0x121602120a0c02060406200a0804181e0c020c0618042004140a0602162606,
      k197PrimeRun 32 1248103 0x1a0a181202160e0610081e04020604080634120c020a0c06020a062a20060a,
      k197PrimeRun 32 1248539 0x2180c18180c0c0a020a0e04140a12182412060612021e0a260412080a020c,
      k197PrimeRun 32 1248991 0x2120a0c02121c1a041a100e1804080a02060c0a0c081c06080606040e0616,
      k197PrimeRun 32 1249373 0x2a0a0602060622020a0c0c0e0c0406122c1c0c080c0a0206042c0610080618,
      k197PrimeRun 32 1249811 0x20c0c0418020622080c040e0c22020c0604380412141c0c0c020604120206,
      k197PrimeRun 32 1250237 0x24181806121202102a1806020c0a12080a08040606180632062a0c10081e06,
      k197PrimeRun 32 1250749 0x4240c08040e0c120a061a1c020a021e0a060632041808120c120406020a0c,
      k197PrimeRun 32 1251179 0x80604061a0406143a02040626040240021c0204125006060a060e1c0c1430,
      k197PrimeRun 32 1251743 0x16060e0618060a06080c10261608060a0e0408041a0a020c060a0e1e06042c,
      k197PrimeRun 32 1252159 0x1608161e3810180e0c060c0a080a08042a0e0c3010080c1c02060a08060a12,
      k197PrimeRun 31 1252663 0xc0c14040c0e060418060e16080a0614041e180212161a0c0a0804061e12]

private theorem check_1247575 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-259000000000000) 1253075 1247575
        1247508275237658934 events1247575 =
      true := by
  decide +kernel

private theorem floor_1247575 {x : ℝ} (hx : 1247575 ≤ x) (hy : x ≤ 1253075) :
    -259 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1247575 psi_ticks_1247575
      check_1247575 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1253075 :
    (1253018525012706405 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1253075 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1247575 (by decide)
      psi_ticks_1247575 check_1247575
  have ht :
    events1247575.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1247508275237658934 =
      1253018525012706405 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 150 proposed prime-power events for the signed walk. -/
private noncomputable def events1253075 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1253089 0x38061608041e240206220812102414041e0e06042c120a024e041e1a0c0604,
      k197PrimeRun 32 1253689 0x6040c060806040e1e060a020424020c0a24020a081c14161404080606100c,
      k197PrimeRun 32 1254061 0x120a02220632040204260c1008180c060a180e0a0e1204060e060c0a120c12,
      k197PrimeRun 32 1254503 0x18060a1e0218060a0c06022a06100608060a0e0406060e1014040c0c020414,
      k197PrimeRun 22 1254899 0x6080a06060806160c060e0a1208100e0c0c122208]

private theorem check_1253075 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-259000000000000) 1255155 1253075
        1253018525012706405 events1253075 =
      true := by
  decide +kernel

private theorem floor_1253075 {x : ℝ} (hx : 1253075 ≤ x) (hy : x ≤ 1255155) :
    -259 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1253075 psi_ticks_1253075
      check_1253075 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 156. -/
public theorem psi_ticks_1255155 :
    (1255124825786777915 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1255155 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1253075 (by decide)
      psi_ticks_1253075 check_1253075
  have ht :
    events1253075.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1253018525012706405 =
      1255124825786777915 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 156. -/
public theorem psi_gaussian_part156_0 {x : ℝ} (hl : 1236796 ≤ x) (hu : x ≤ 1245959) :
    -278 ≤ Chebyshev.psi x - x := by
  by_cases h1242075 : x ≤ 1242075
  · exact floor_1236796 hl h1242075
  by_cases h1245958 : x ≤ 1245958
  · exact floor_1242075 (le_of_not_ge h1242075) h1245958
  exact (by norm_num only : (-278 : ℝ) ≤ -259).trans (floor_1245958 (le_of_not_ge h1245958) hu)

/-- The signed Chebyshev bound on this part of compressed cell 156. -/
public theorem psi_gaussian_part156_1 {x : ℝ} (hl : 1245958 ≤ x) (hu : x ≤ 1255155) :
    -259 ≤ Chebyshev.psi x - x := by
  by_cases h1245959 : x ≤ 1245959
  · exact floor_1245958 hl h1245959
  by_cases h1247575 : x ≤ 1247575
  · exact floor_1245959 (le_of_not_ge h1245959) h1247575
  by_cases h1253075 : x ≤ 1253075
  · exact floor_1247575 (le_of_not_ge h1247575) h1253075
  exact floor_1253075 (le_of_not_ge h1253075) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
