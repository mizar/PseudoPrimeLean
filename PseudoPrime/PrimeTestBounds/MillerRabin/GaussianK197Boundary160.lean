/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary159
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 160 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 15 proposed prime-power events for the signed walk. -/
private noncomputable def events1311727 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 15 1311733 0x610022a0406121e021804021210]

private theorem check_1311727 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1311948 1311727
        1311853213464537593 events1311727 =
      true := by
  decide +kernel

private theorem psi_ticks_1311948 :
    (1312064517441316761 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1311948 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1311727 (by decide)
      psi_ticks_1311727 check_1311727
  have ht :
    events1311727.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1311853213464537593 =
      1312064517441316761 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 361 proposed prime-power events for the signed walk. -/
private noncomputable def events1311948 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1311967 0xe04020c0616080c0c1002182808121602040608100e06280e3408120a1404,
      k197PrimeRun 32 1312459 0x60e0606120a180c081e06340804020a14220212040c06020c041406042a0c,
      k197PrimeRun 32 1312877 0x80402120a0c060e04360212300a080c36040e0c104a040c0e060a0e10020c,
      k197PrimeRun 32 1313383 0x60e040c0e101a0a0e100816021614061204060218120a02640e0402041428,
      k197PrimeRun 32 1313881 0x1814061012080c0a06020c060a060e04083a1406060c0c1c020418120c080a,
      k197PrimeRun 32 1314301 0xc1e0a02421c020c2e0c0e100206180c0a0e0612100c0e041820060a022a10,
      k197PrimeRun 32 1314823 0x2061e0a0c0210021804061208400608180c120c04062c0c18180a0c12021c,
      k197PrimeRun 32 1315297 0xc0e180c0a0e0a060e04060626040606120c0e0606120a020a2a0218063a0c,
      k197PrimeRun 32 1315729 0x420222c1c1e020610082802060c060c0414060a02120a0c0c0e16140a1812,
      k197PrimeRun 32 1316239 0xa0812120a02360406080a021c2a060e0a060c1a1018020a0804141204060c,
      k197PrimeRun 32 1316669 0x40c081c120e0a060c080c1c021612080426120c160c0612020c0c12160602,
      k197PrimeRun 9 1317091 0x41e021e041a0c1c]

private theorem check_1311948 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-214000000000000) 1317227 1311948
        1312064517441316761 events1311948 =
      true := by
  decide +kernel

private theorem floor_1311948 {x : ℝ} (hx : 1311948 ≤ x) (hy : x ≤ 1317227) :
    -214 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1311948 psi_ticks_1311948
      check_1311948 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1317227 :
    (1317150668486817621 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1317227 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1311948 (by decide)
      psi_ticks_1311948 check_1311948
  have ht :
    events1311948.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1312064517441316761 =
      1317150668486817621 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 292 proposed prime-power events for the signed walk. -/
private noncomputable def events1317227 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1317229 0xc040c120c12021c061a0a0810080604080414100228020a06021c0c020a12,
      k197PrimeRun 32 1317629 0x60e060a0e120a0e060c0c1e061c0e1618060e0a020a180e0a06060806062a,
      k197PrimeRun 32 1318063 0x1c020a0e04080a1e021e1e240c12040c080a081e120a0e0c0a0824041a0604,
      k197PrimeRun 32 1318549 0x40e0a02040e041202120a022806021c0e0a02060a08040222021c181e1a04,
      k197PrimeRun 32 1318937 0x20a0c06260a021c0c080c34021018140a1e18061404140a1a06040e0a1406,
      k197PrimeRun 32 1319407 0x18080c0a12121802220204080604080414241c0e2a0612222012100e0a0804,
      k197PrimeRun 32 1319909 0xa060618060e2404240c080a080c040816080606101e18060804380c121008,
      k197PrimeRun 32 1320377 0xc0a0c02060a0c300c08121602120406362c060a4208600406060804120c02,
      k197PrimeRun 32 1320929 0x1e10020c060a06080a021c06141602060610021e100e102018180a0c0e1002,
      k197PrimeRun 4 1321351 0x100606]

private theorem check_1317227 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-214000000000000) 1321388 1317227
        1317150668486817621 events1317227 =
      true := by
  decide +kernel

private theorem floor_1317227 {x : ℝ} (hx : 1317227 ≤ x) (hy : x ≤ 1321388) :
    -214 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1317227 psi_ticks_1317227
      check_1317227 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1321388 :
    (1321265702344366124 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1321388 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1317227 (by decide)
      psi_ticks_1317227 check_1317227
  have ht :
    events1317227.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1317150668486817621 =
      1321265702344366124 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1321388 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1321388 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-126000000000000) 1321389 1321388
        1321265702344366124 events1321388 =
      true := by
  decide +kernel

private theorem floor_1321388 {x : ℝ} (hx : 1321388 ≤ x) (hy : x ≤ 1321389) :
    -126 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1321388 psi_ticks_1321388
      check_1321388 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1321389 :
    (1321265702344366124 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1321389 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1321388 (by decide)
      psi_ticks_1321388 check_1321388
  have ht :
    events1321388.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1321265702344366124 =
      1321265702344366124 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 111 proposed prime-power events for the signed walk. -/
private noncomputable def events1321389 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1321391 0x1812120c020a0c060e04061a0c0c061620041a040612020604120804080a08,
      k197PrimeRun 32 1321757 0xa020a020406080c1c380c0a080610140a0c0c081606181406120a2c060402,
      k197PrimeRun 32 1322173 0xe06120c041206060e22140a021008040204060e100614041e060210180204,
      k197PrimeRun 15 1322527 0x4080c1c140a0c0204020c160e10]

private theorem check_1321389 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-126000000000000) 1322727 1321389
        1321265702344366124 events1321389 =
      true := by
  decide +kernel

private theorem floor_1321389 {x : ℝ} (hx : 1321389 ≤ x) (hy : x ≤ 1322727) :
    -126 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1321389 psi_ticks_1321389
      check_1321389 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1322727 :
    (1322830212993202319 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1322727 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1321389 (by decide)
      psi_ticks_1321389 check_1321389
  have ht :
    events1321389.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1321265702344366124 =
      1322830212993202319 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 384 proposed prime-power events for the signed walk. -/
private noncomputable def events1322727 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1322731 0x21c06140a021810180e0a0c020c06040e060a0e040c06080c122e1202040c,
      k197PrimeRun 32 1323131 0x41a04141204140616141006120c0e040c1a1c060e0c16020a121406040206,
      k197PrimeRun 32 1323541 0x1a0a1e1a12041406100602123402122406040624021e0a14120c061006140a,
      k197PrimeRun 32 1324039 0x21e18060a0c1a0c04060c08220e34260610020c100c081c06140418080a0c,
      k197PrimeRun 22 1324567 0x1e140c0424020c040c021606020606100c02040204, [⟨1324801, 1151, 2⟩],
      k197PrimeRun 32 1324819 0x40c181e0e04061e140408160614101a0406200a0c060224062404120c060c,
      k197PrimeRun 32 1325273 0xa360e1806040218060a24020c0a0e160c080a0822120c021230121810060e,
      k197PrimeRun 32 1325773 0xc2a1e060a0e04180c08121204020604240810121202100c081e06063a0c12,
      k197PrimeRun 32 1326253 0xa080a06142416120804081804020c0610081e06180a06180606060e0a0612,
      k197PrimeRun 32 1326649 0x60414120414040e0c1c02060c0a1410020414060a18120c1a0a080a0e0604,
      k197PrimeRun 32 1327043 0x102c1c08361216080604060c022e0608161e060e100212160c0e160c081c14,
      k197PrimeRun 32 1327603 0xa020c0a1a220e040c0e281e020c0c0616080a1e0804060e0a321e062a0c10,
      k197PrimeRun 9 1328143 0x6060414040c0612]

private theorem check_1322727 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-126000000000000) 1328227 1322727
        1322830212993202319 events1322727 =
      true := by
  decide +kernel

private theorem floor_1322727 {x : ℝ} (hx : 1322727 ≤ x) (hy : x ≤ 1328227) :
    -126 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1322727 psi_ticks_1322727
      check_1322727 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1328227 :
    (1328236502034723848 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1328227 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1322727 (by decide)
      psi_ticks_1322727 check_1322727
  have ht :
    events1322727.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1322830212993202319 =
      1328236502034723848 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 181 proposed prime-power events for the signed walk. -/
private noncomputable def events1328227 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1328231 0x61e06081e0a18080a0e0604060c020418021e0a141e061c06060e120a2006,
      k197PrimeRun 32 1328671 0xc120606321e0c101a040c020c04021c021210140a0e061c080a02120c100c,
      k197PrimeRun 21 1329109 0xa12080c0610181a0406081c08101424120c0412, [⟨1329409, 1153, 2⟩],
      k197PrimeRun 32 1329437 0x10300c1404021c0c020a0204021c0c180608041406181c0804140a14161202,
      k197PrimeRun 32 1329871 0x3810080438040c08060a02041e141c12080a140c1e1606021e12040822081c,
      k197PrimeRun 31 1330397 0x100c2a02042012061c082a100c12021206120c060c0a12020606221e0c0e]

private theorem check_1328227 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-126000000000000) 1330862 1328227
        1328236502034723848 events1328227 =
      true := by
  decide +kernel

private theorem floor_1328227 {x : ℝ} (hx : 1328227 ≤ x) (hy : x ≤ 1330862) :
    -126 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1328227 psi_ticks_1328227
      check_1328227 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 160. -/
public theorem psi_ticks_1330862 :
    (1330781608791200676 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1330862 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1328227 (by decide)
      psi_ticks_1328227 check_1328227
  have ht :
    events1328227.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1328236502034723848 =
      1330781608791200676 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 160. -/
public theorem psi_gaussian_part160_0 {x : ℝ} (hl : 1311948 ≤ x) (hu : x ≤ 1321389) :
    -214 ≤ Chebyshev.psi x - x := by
  by_cases h1317227 : x ≤ 1317227
  · exact floor_1311948 hl h1317227
  by_cases h1321388 : x ≤ 1321388
  · exact floor_1317227 (le_of_not_ge h1317227) h1321388
  exact (by norm_num only : (-214 : ℝ) ≤ -126).trans (floor_1321388 (le_of_not_ge h1321388) hu)

/-- The signed Chebyshev bound on this part of compressed cell 160. -/
public theorem psi_gaussian_part160_1 {x : ℝ} (hl : 1321388 ≤ x) (hu : x ≤ 1330862) :
    -126 ≤ Chebyshev.psi x - x := by
  by_cases h1321389 : x ≤ 1321389
  · exact floor_1321388 hl h1321389
  by_cases h1322727 : x ≤ 1322727
  · exact floor_1321389 (le_of_not_ge h1321389) h1322727
  by_cases h1328227 : x ≤ 1328227
  · exact floor_1322727 (le_of_not_ge h1322727) h1328227
  exact floor_1328227 (le_of_not_ge h1328227) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
