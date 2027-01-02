/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary156
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 157 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 21 proposed prime-power events for the signed walk. -/
private noncomputable def events1255155 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 21 1255157 0x60414040c080606161406040c1a0a0e04020c0c]

private theorem check_1255155 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1255376 1255155
        1255124825786777915 events1255155 =
      true := by
  decide +kernel

private theorem psi_ticks_1255376 :
    (1255419725783997699 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1255376 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1255155 (by decide)
      psi_ticks_1255155 check_1255155
  have ht :
    events1255155.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1255124825786777915 =
      1255419725783997699 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 379 proposed prime-power events for the signed walk. -/
private noncomputable def events1255376 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1255391 0xe1002120a0228020a1a1c0608100c120e0a080a18080a1e2a180218061c02,
      k197PrimeRun 32 1255907 0x4060e161814180c180c160804240c2a2c160c060e0c041a040e0a08040e06,
      k197PrimeRun 32 1256407 0x1a100206040c1418060a0812040e0606162604060e0a08061e0a02361c1416,
      k197PrimeRun 32 1256867 0x4140a24200c100e0a0204021606020c0c041404240e100606080606040e06,
      k197PrimeRun 32 1257239 0x2416021206040c1a041206021c0204141c0c261c080604060e0c1c02040602,
      k197PrimeRun 32 1257653 0x6180a020a08280c0e0c0c100c0206161422080a06180228261c0206160224,
      k197PrimeRun 32 1258141 0x20c060a0c06020408061e18060612100606181a1602060418020406080c0a,
      k197PrimeRun 32 1258483 0xc06180a12081804020a121e0606021c0e06040e04020a1a04081e1c141804,
      k197PrimeRun 32 1258903 0x26060c12160c081c0e060a06080c0604140402040806040c1814061e060418,
      k197PrimeRun 32 1259299 0xa0606240c0c080604060e0c180a18060c0804020a122030101404122a0c12,
      k197PrimeRun 32 1259767 0x6082e20160204060e0c0a082e080c100c081c06180e0c18041a161e121a0a,
      k197PrimeRun 27 1260293 0x20c1e100608120406201606080c160212121216021212040218]

private theorem check_1255376 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-157000000000000) 1260655 1255376
        1255419725783997699 events1255376 =
      true := by
  decide +kernel

private theorem floor_1255376 {x : ℝ} (hx : 1255376 ≤ x) (hy : x ≤ 1260655) :
    -157 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1255376 psi_ticks_1255376
      check_1255376 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1260655 :
    (1260742807618070140 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1260655 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1255376 (by decide)
      psi_ticks_1255376 check_1255376
  have ht :
    events1255376.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1255419725783997699 =
      1260742807618070140 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 399 proposed prime-power events for the signed walk. -/
private noncomputable def events1260655 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1260661 0x20a242a020a083c0a02060606041a0a0c021c021c020a0612020c0616120c,
      k197PrimeRun 2 1261109 0xc, [⟨1261129, 1123, 2⟩],
      k197PrimeRun 32 1261133 0xc380412120822021c2010180e0a06180606080c0c0a120224061216060e18,
      k197PrimeRun 32 1261643 0xa0e2806260406140a140c0a021c18060206160c1406040c08120412023006,
      k197PrimeRun 32 1262083 0x180a12080412080c1608220e2a0a0c06020a0c20060a0e0438041812020c04,
      k197PrimeRun 32 1262557 0x20a0e060406060c120c14240c120c0a0e040212160224040602041e061206,
      k197PrimeRun 32 1262939 0x40608040c0824040c081e100204060206280c080402041802061828321002,
      k197PrimeRun 32 1263347 0x4061a060a3204140a081c021608100e1606021c08040c0e0a023a0c0e041a,
      k197PrimeRun 32 1263817 0x1e0406021c120e0a0c3042020c0c0406121e060c080402040c020c1e180a24,
      k197PrimeRun 32 1264303 0xc060e181608220c140406060206240a14040c0212042630042418181a061c,
      k197PrimeRun 32 1264829 0xa260a06020a08060402120a020a0c2010020a241806060806060406080618,
      k197PrimeRun 32 1265179 0x610081008160602101802060a0c060c26060a18060e0c0a1e020618102412,
      k197PrimeRun 32 1265611 0x60604080a1212020a020604200402040e100e0c1602240c3018040e100606,
      k197PrimeRun 12 1266019 0x2406060a0c02040e0c0418]

private theorem check_1260655 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-157000000000000) 1266155 1260655
        1260742807618070140 events1260655 =
      true := by
  decide +kernel

private theorem floor_1260655 {x : ℝ} (hx : 1260655 ≤ x) (hy : x ≤ 1266155) :
    -157 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1260655 psi_ticks_1260655
      check_1260655 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1266155 :
    (1266341479784657114 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1266155 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1260655 (by decide)
      psi_ticks_1260655 check_1260655
  have ht :
    events1260655.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1260742807618070140 =
      1266341479784657114 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 400 proposed prime-power events for the signed walk. -/
private noncomputable def events1266155 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1266157 0xc1202041212141204140a06020c12040e161404060206040c060c20061c06,
      k197PrimeRun 32 1266527 0x20a060e060a0e1204062a12020c04020406080c0c2a2e141204061406120c,
      k197PrimeRun 32 1266943 0x80412120816202a040606360e18060a180206180604080624100822380406,
      k197PrimeRun 32 1267463 0xa06080a0e1606082202100e1e040c021c120e1014180a021c12020c101412,
      k197PrimeRun 32 1267933 0x100e1c080408121c0c08061e04061404181a1018020c16060c260406080406,
      k197PrimeRun 32 1268359 0x20606120606060a12200c2406040216061a040e0c3a0c060806120a062c0a,
      k197PrimeRun 32 1268797 0x180406080606240c06160e100c0602180406062610120816120e1206240406,
      k197PrimeRun 32 1269223 0x82802280c1208040c1220041a06220e1608040222061a0c0c04140a0c0210,
      k197PrimeRun 32 1269703 0x406120c0806120c040c12140c1e121008060c04061e020a0c32280e0a021c,
      k197PrimeRun 32 1270183 0x20c060406120e100c1e080408041a1e12060406080a081608160c061e080a,
      k197PrimeRun 32 1270567 0x4022e14120a1808041212020a1a062e0e0a440a020a06020a0c121e060204,
      k197PrimeRun 32 1271047 0x60a1806020c120412062a0c0c0e0a02040e0a06060e120c061602120a0804,
      k197PrimeRun 16 1271401 0x606240a140a080604140c16140a12]

private theorem check_1266155 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-157000000000000) 1271655 1266155
        1266341479784657114 events1266155 =
      true := by
  decide +kernel

private theorem floor_1266155 {x : ℝ} (hx : 1266155 ≤ x) (hy : x ≤ 1271655) :
    -157 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1266155 psi_ticks_1266155
      check_1266155 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1271655 :
    (1271962943535599446 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1271655 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1266155 (by decide)
      psi_ticks_1266155 check_1266155
  have ht :
    events1266155.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1266341479784657114 =
      1271962943535599446 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 161 proposed prime-power events for the signed walk. -/
private noncomputable def events1271655 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1271657 0x80412062a020c10120e0a021836060406060e060a062a02100e100e100c02,
      k197PrimeRun 32 1272091 0xa08160c1e020a060e040e280204020c10060e0a0c080c1606060612140412,
      k197PrimeRun 32 1272539 0x1614041202040e060a02120606040e06103e46061406060a020c1c0c120c08,
      k197PrimeRun 32 1272989 0x6160e180a021204080a02161a0a120e28021e0604080a0c3002040c140a02,
      k197PrimeRun 32 1273411 0x24060a0e120604081c0606080a18021c2a060c06022208100c080622020406,
      k197PrimeRun 1 1273843 0x0]

private theorem check_1271655 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-157000000000000) 1273874 1271655
        1271962943535599446 events1271655 =
      true := by
  decide +kernel

private theorem floor_1271655 {x : ℝ} (hx : 1271655 ≤ x) (hy : x ≤ 1273874) :
    -157 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1271655 psi_ticks_1271655
      check_1271655 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 157. -/
public theorem psi_ticks_1273874 :
    (1274226070078386405 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1273874 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1271655 (by decide)
      psi_ticks_1271655 check_1271655
  have ht :
    events1271655.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1271962943535599446 =
      1274226070078386405 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 157. -/
public theorem psi_gaussian_part157_0 {x : ℝ} (hl : 1255376 ≤ x) (hu : x ≤ 1273874) :
    -157 ≤ Chebyshev.psi x - x := by
  by_cases h1260655 : x ≤ 1260655
  · exact floor_1255376 hl h1260655
  by_cases h1266155 : x ≤ 1266155
  · exact floor_1260655 (le_of_not_ge h1260655) h1266155
  by_cases h1271655 : x ≤ 1271655
  · exact floor_1266155 (le_of_not_ge h1266155) h1271655
  exact floor_1271655 (le_of_not_ge h1271655) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
