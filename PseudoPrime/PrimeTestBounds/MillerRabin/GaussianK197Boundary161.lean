/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary160
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 161 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 15 proposed prime-power events for the signed walk. -/
private noncomputable def events1330862 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 15 1330867 0x4080a02101a2202040e0a182406]

private theorem check_1330862 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1331083 1330862
        1330781608791200676 events1330862 =
      true := by
  decide +kernel

private theorem psi_ticks_1331083 :
    (1330993130148218982 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1331083 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1330862 (by decide)
      psi_ticks_1330862 check_1330862
  have ht :
    events1330862.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1330781608791200676 =
      1330993130148218982 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 374 proposed prime-power events for the signed walk. -/
private noncomputable def events1331083 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1331093 0x1008121c0606140c1002041e080604021c060e0a080a02061014361e040c0e,
      k197PrimeRun 32 1331521 0x240061e140c0604060c0c1e080c1014060a0608160c020604080606121606,
      k197PrimeRun 32 1331929 0x200a080a120e0a061e02041a221806060c021018082a120c1e1c02120a0816,
      k197PrimeRun 32 1332427 0x1c02040612060e060c0a120216122a02100e04061e08060c0c0c120a060204,
      k197PrimeRun 32 1332803 0x8160c1a0c0c10020a02060c041a40081612060e0a08180414280606080a14,
      k197PrimeRun 32 1333271 0x180604080a060e1c080c040e0c041404061a16061a280612241a1216021002,
      k197PrimeRun 32 1333723 0xa020604060810060e3a060218040e1e0a080c06101a0a140408161a0a080a,
      k197PrimeRun 32 1334141 0x6020c0c1e100e0a06080c120a06060816020606040c020a021e0a0e22065c,
      k197PrimeRun 32 1334603 0x20a200a143a0c0e0a141026160e1e16300e06101a1804061202241e12041a,
      k197PrimeRun 32 1335233 0x604120206300618061e24041a120402100c080a0c060c0c1e020a12120206,
      k197PrimeRun 32 1335661 0xc221202060a020a060c020c18040822080a14100632060a1e020636061006,
      k197PrimeRun 22 1336121 0x402043c020406080c0c120a0c020a0602120a080c]

private theorem check_1331083 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-210000000000000) 1336362 1331083
        1330993130148218982 events1331083 =
      true := by
  decide +kernel

private theorem floor_1331083 {x : ℝ} (hx : 1331083 ≤ x) (hy : x ≤ 1336362) :
    -210 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1331083 psi_ticks_1331083
      check_1331083 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1336362 :
    (1336267824854156185 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1336362 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1331083 (by decide)
      psi_ticks_1331083 check_1331083
  have ht :
    events1331083.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1330993130148218982 =
      1336267824854156185 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 306 proposed prime-power events for the signed walk. -/
private noncomputable def events1336362 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1336393 0x2060c2212420e0c12060a06080a0c060e120a140606060c060604180c1206,
      k197PrimeRun 32 1336817 0x180204022212240e063c160e1e0414062202040806040c08120a0806040c2c,
      k197PrimeRun 32 1337299 0x120810120206040e0a021c0c1814121e0c040c0c081606060e040812060a12,
      k197PrimeRun 32 1337701 0xc0c323a020634081c1806020406023a020a081216260a0212041a16020616,
      k197PrimeRun 32 1338247 0x4320616080c1204121202061006080a1410060e0604060c060c0c14160816,
      k197PrimeRun 32 1338647 0x1a041802162612101a0406080c1c0c02060a0204061e020c061c18080a0806,
      k197PrimeRun 32 1339061 0x181e0610020a080a180e04020424261e060c04080c1e04061410020c0a1208,
      k197PrimeRun 32 1339523 0x204021c0e060a1a042004121e121202040e0408120c04080c061806042606,
      k197PrimeRun 32 1339931 0x218040204021e0a2606102a1406042406180c02160602060c0a1214041214,
      k197PrimeRun 18 1340363 0x1a041e1e06020c120c06160804060e1206]

private theorem check_1336362 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-210000000000000) 1340593 1336362
        1336267824854156185 events1336362 =
      true := by
  decide +kernel

private theorem floor_1336362 {x : ℝ} (hx : 1336362 ≤ x) (hy : x ≤ 1340593) :
    -210 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1336362 psi_ticks_1336362
      check_1336362 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 161. -/
public theorem psi_ticks_1340593 :
    (1340584585181758755 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1340593 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1336362 (by decide)
      psi_ticks_1336362 check_1336362
  have ht :
    events1336362.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1336267824854156185 =
      1340584585181758755 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 161. -/
public theorem psi_gaussian_part161_0 {x : ℝ} (hl : 1331083 ≤ x) (hu : x ≤ 1340593) :
    -210 ≤ Chebyshev.psi x - x := by
  by_cases h1336362 : x ≤ 1336362
  · exact floor_1331083 hl h1336362
  exact floor_1336362 (le_of_not_ge h1336362) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
