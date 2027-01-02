/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary157
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 158 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 17 proposed prime-power events for the signed walk. -/
private noncomputable def events1273874 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 17 1273879 0x210140a18061e1812060e0c040c020a]

private theorem check_1273874 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1274095 1273874
        1274226070078386405 events1273874 =
      true := by
  decide +kernel

private theorem psi_ticks_1274095 :
    (1274465050094015569 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1274095 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1273874 (by decide)
      psi_ticks_1273874 check_1273874
  have ht :
    events1273874.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1274226070078386405 =
      1274465050094015569 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 359 proposed prime-power events for the signed walk. -/
private noncomputable def events1274095 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1274111 0x4122604082830180e0c0a0c08120a140a0e0c0402181216121a220c081002,
      k197PrimeRun 2 1274629 0x4, [⟨1274641, 1129, 2⟩],
      k197PrimeRun 32 1274671 0x1804060e06280c0e281a16081630020a081614061006301e020c160e04121e,
      k197PrimeRun 32 1275269 0x21008100612200a120e0604060c02101404200a142428020a08161a0a0608,
      k197PrimeRun 32 1275719 0x220c080a08040e06061602041a102006040c0e0c04080a06060e181c020c12,
      k197PrimeRun 32 1276117 0xa081c0e120a14220608180c24040626061c081c0618140a0e0c0a0e040606,
      k197PrimeRun 32 1276603 0xc0c0e04021216180608120406200c2806081008060c0a18081614060a0210,
      k197PrimeRun 32 1277021 0x806100c142a120a02220216200a081018020a320a180e060a0c0206160212,
      k197PrimeRun 32 1277501 0xe2e020c120c040e100e060a0c1e080a020c061816140616081804180c0e2a,
      k197PrimeRun 32 1277993 0x121204060c06021e040e2202221a0a080606060a12180812060a321002160e,
      k197PrimeRun 32 1278439 0x12160608040c080a240c0804081e0c1606080402060a122018220c020c0418,
      k197PrimeRun 32 1278881 0xa02043204261204060204060816080a0c12060626040c06080c040e480c12,
      k197PrimeRun 4 1279321 0x41410]

private theorem check_1274095 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1279374 1274095
        1274465050094015569 events1274095 =
      true := by
  decide +kernel

private theorem floor_1274095 {x : ℝ} (hx : 1274095 ≤ x) (hy : x ≤ 1279374) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1274095 psi_ticks_1274095
      check_1274095 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1279374 :
    (1279505515993537784 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1279374 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1274095 (by decide)
      psi_ticks_1274095 check_1274095
  have ht :
    events1274095.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1274465050094015569 =
      1279505515993537784 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 388 proposed prime-power events for the signed walk. -/
private noncomputable def events1279374 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1279417 0x60e1e041a180a0608060606040e10120812160c02061608040e0a18021e0a,
      k197PrimeRun 32 1279813 0x240a2604060c02120a020a0606064e1a1c0818060a020c1e06120604140406,
      k197PrimeRun 32 1280281 0x210061e0e101208120a14061e060c0c122e14160e0a06021c2610080c060a,
      k197PrimeRun 32 1280767 0xa1206140a08121e0408062404020c280212161a2212060614040c120c0216,
      k197PrimeRun 32 1281229 0x4060e043e180c04061202122806060c06021812061012120e220212060418,
      k197PrimeRun 32 1281691 0xa12120216021804080a140426100c121a04020c0604120206160c0c180606,
      k197PrimeRun 32 1282081 0x6160212180406120c06120e062e080a0210140a120c0e180a140c0408100c,
      k197PrimeRun 32 1282507 0x41a0a320a1802120c0c160e0a0c1404080a020a0e060a14061c0e0c040204,
      k197PrimeRun 32 1282909 0xe060a1a3c1e1c0602040816080a080c100e06240604061218080a080a1404,
      k197PrimeRun 32 1283383 0x2208221a040806160c020a0612064a0c120a0e060402100c1e062004141c06,
      k197PrimeRun 32 1283879 0x200c0c040c08061008280c02161226301e0604061e18020c0c100224061002,
      k197PrimeRun 32 1284379 0x1e021606180218041220120a080610121806020a120c180e06180a06062604,
      k197PrimeRun 4 1284841 0xc0406]

private theorem check_1279374 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1284874 1279374
        1279505515993537784 events1279374 =
      true := by
  decide +kernel

private theorem floor_1279374 {x : ℝ} (hx : 1279374 ≤ x) (hy : x ≤ 1284874) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1279374 psi_ticks_1279374
      check_1279374 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1284874 :
    (1284962352516211723 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1284874 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1279374 (by decide)
      psi_ticks_1279374 check_1279374
  have ht :
    events1279374.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1279505515993537784 =
      1284962352516211723 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 407 proposed prime-power events for the signed walk. -/
private noncomputable def events1284874 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1284889 0x80c0a06080a0e120c0a0c080a0c060c1e080406021c1e0e06041e060e100c,
      k197PrimeRun 32 1285279 0x6180e04141e100e0c3604021c020402041a0c120a0c120e040c1e320c0604,
      k197PrimeRun 32 1285759 0x1c0c08060c0a201606120c0c1a06180a0c0e060c0606061c020c06040c0e04,
      k197PrimeRun 32 1286149 0x60c0804180c080a0c022a1c140c060a0c2414100e040206160c1212020c1c,
      k197PrimeRun 32 1286617 0x18020c0a060c023a260402040c020c0a0e06043e040e0a0e0c04060608040c,
      k197PrimeRun 32 1287047 0x20a1a1e1c020a0806040e0622320610120212060a06180216081e0406020c,
      k197PrimeRun 32 1287479 0xc0804120c1a040602060408180a060816260a060e041410020a1e0c080408,
      k197PrimeRun 32 1287857 0xc08061002062e0806042604060806041404060608060a06060e1e120c041a,
      k197PrimeRun 32 1288247 0x2062208061e0604061a0c10020a0c061a300a06021c1a04020c0c1e102a02,
      k197PrimeRun 32 1288709 0x180e0c120606040c0e100c060c021c0e04021204060c02060612100e241602,
      k197PrimeRun 32 1289083 0xa060e0612360c12060c0a140a081608041a100e0c1806122214060414121c,
      k197PrimeRun 32 1289593 0x62a02061e0606280e100c081c020c0a1a04021012022214041a0402160204,
      k197PrimeRun 23 1290031 0x2a0a1406061c023006041a0402060a080c161a061c12]

private theorem check_1284874 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1290374 1284874
        1284962352516211723 events1284874 =
      true := by
  decide +kernel

private theorem floor_1284874 {x : ℝ} (hx : 1284874 ≤ x) (hy : x ≤ 1290374) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1284874 psi_ticks_1284874
      check_1284874 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1290374 :
    (1290688142169059490 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1290374 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1284874 (by decide)
      psi_ticks_1284874 check_1284874
  have ht :
    events1284874.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1284962352516211723 =
      1290688142169059490 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 161 proposed prime-power events for the signed walk. -/
private noncomputable def events1290374 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1290379 0x6180c1448240a0e0a06060602160e0c0a080c0c061e0c1602041806020430,
      k197PrimeRun 32 1290857 0x6082a16140604020612100e04060e160620102a020a0206122e0e1006200c,
      k197PrimeRun 32 1291343 0x101e0c0212060a5c12042022180c1418160c06020a12061a1e04080a0c0806,
      k197PrimeRun 32 1291883 0x100c1404060806122a0a1206020a120e0a140622060e0a081804061a160218,
      k197PrimeRun 32 1292329 0x40c082202040e06180c040204080c040e0a1e060c0e240c0a20040c120e0a,
      k197PrimeRun 1 1292729 0x0]

private theorem check_1290374 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1292731 1290374
        1290688142169059490 events1290374 =
      true := by
  decide +kernel

private theorem floor_1290374 {x : ℝ} (hx : 1290374 ≤ x) (hy : x ≤ 1292731) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1290374 psi_ticks_1290374
      check_1290374 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 158. -/
public theorem psi_ticks_1292731 :
    (1292953635085335079 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1292731 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1290374 (by decide)
      psi_ticks_1290374 check_1290374
  have ht :
    events1290374.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1290688142169059490 =
      1292953635085335079 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 158. -/
public theorem psi_gaussian_part158_0 {x : ℝ} (hl : 1274095 ≤ x) (hu : x ≤ 1292731) :
    -1 ≤ Chebyshev.psi x - x := by
  by_cases h1279374 : x ≤ 1279374
  · exact floor_1274095 hl h1279374
  by_cases h1284874 : x ≤ 1284874
  · exact floor_1279374 (le_of_not_ge h1279374) h1284874
  by_cases h1290374 : x ≤ 1290374
  · exact floor_1284874 (le_of_not_ge h1284874) h1290374
  exact floor_1290374 (le_of_not_ge h1290374) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
