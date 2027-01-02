/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary161
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 162 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 7 proposed prime-power events for the signed walk. -/
private noncomputable def events1340593 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 7 1340617 0xe061c0e0c0a]

private theorem check_1340593 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1340702 1340593
        1340584585181758755 events1340593 =
      true := by
  decide +kernel

private theorem psi_ticks_1340702 :
    (1340683345851347799 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1340702 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1340593 (by decide)
      psi_ticks_1340593 check_1340593
  have ht :
    events1340593.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1340584585181758755 =
      1340683345851347799 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 349 proposed prime-power events for the signed walk. -/
private noncomputable def events1340702 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1340707 0x40810023004020a1a160c121a06060c12180a1806080c0a06080402041410,
      k197PrimeRun 32 1341103 0x6020408101e020a0c021206060418260c240a142202280806100e06181612,
      k197PrimeRun 32 1341577 0x22a061224100c081c0204060206160234081614041406060c0c3a02061e04,
      k197PrimeRun 32 1342063 0x18121204062a0804020a06020c061204060e12040e0a0e1c021006080a0204,
      k197PrimeRun 32 1342409 0x141c022e020a020c0418021c02060406122a12020414100c12020604380a0e,
      k197PrimeRun 32 1342871 0xa060c2406180e10060e1630200a0c020a0e041406100e040636020a0e0606,
      k197PrimeRun 32 1343333 0x14061c0804081002181e040e0a02121e120a0c020a24080a1802040e120a08,
      k197PrimeRun 32 1343747 0xc060606180e28140a0e0c0618040c08061018060c06060e0a3e0a0216080c,
      k197PrimeRun 32 1344199 0x2604140628020604060e0a32060c041802043204020c1e0c0a12081c0c2c1c,
      k197PrimeRun 32 1344727 0xe0a0c261c0e04060e041e1e02042406021e0a021c06021602040c020c1810,
      k197PrimeRun 29 1345177 0x6120a08041e1a0a0e04020a123e0c062802041404021c020a02161e]

private theorem check_1340702 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-273000000000000) 1345593 1340702
        1340683345851347799 events1340702 =
      true := by
  decide +kernel

private theorem floor_1340702 {x : ℝ} (hx : 1340702 ≤ x) (hy : x ≤ 1345593) :
    -273 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1340702 psi_ticks_1340702
      check_1340702 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1345593 :
    (1345607905140297036 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1345593 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1340702 (by decide)
      psi_ticks_1340702 check_1340702
  have ht :
    events1340702.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1340683345851347799 =
      1345607905140297036 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 267 proposed prime-power events for the signed walk. -/
private noncomputable def events1345593 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1345621 0x1212060a0e100612020a08180a143018040204121a160c0602181002100606,
      k197PrimeRun 32 1346063 0x42a0804120e0a122a080606040c0816022418063c0a0c02100e0604022214,
      k197PrimeRun 32 1346539 0x6060a060e04022a0a1214120c04361406040e12121816060c06140a02181c,
      k197PrimeRun 32 1347001 0xc18141006020c240406022404020a0e28020a02122a160e0a0c0e1822060c,
      k197PrimeRun 32 1347473 0x101212080c043c1a0a0c020406120614061c0c1e0e060618120c041a280608,
      k197PrimeRun 32 1347967 0xe121006060210061a1204261810080c2214180412260a0c12060e0c0c1204,
      k197PrimeRun 32 1348483 0x100216020432180c0a0e0636241002160e06040c08040206041406040e0406,
      k197PrimeRun 32 1348891 0x161e061e120e0c120c1c02040e0a200a0e0406240e101a04060c0206120c0a,
      k197PrimeRun 11 1349357 0x23a0230100608160806]

private theorem check_1345593 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-273000000000000) 1349648 1345593
        1345607905140297036 events1345593 =
      true := by
  decide +kernel

private theorem floor_1345593 {x : ℝ} (hx : 1345593 ≤ x) (hy : x ≤ 1349648) :
    -273 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1345593 psi_ticks_1345593
      check_1345593 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1349648 :
    (1349376290699149123 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1349648 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1345593 (by decide)
      psi_ticks_1345593 check_1345593
  have ht :
    events1345593.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1345607905140297036 =
      1349376290699149123 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1349648 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1349648 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-273000000000000) 1349649 1349648
        1349376290699149123 events1349648 =
      true := by
  decide +kernel

private theorem floor_1349648 {x : ℝ} (hx : 1349648 ≤ x) (hy : x ≤ 1349649) :
    -273 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1349648 psi_ticks_1349648
      check_1349648 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1349649 :
    (1349376290699149123 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1349649 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1349648 (by decide)
      psi_ticks_1349648 check_1349648
  have ht :
    events1349648.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1349376290699149123 =
      1349376290699149123 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 42 proposed prime-power events for the signed walk. -/
private noncomputable def events1349649 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1349651 0x604021206061008101e060e0a0e0606182812022214101806060e040c0212,
      k197PrimeRun 10 1350061 0x121a10360608121c0c]

private theorem check_1349649 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-303000000000000) 1350247 1349649
        1349376290699149123 events1349649 =
      true := by
  decide +kernel

private theorem floor_1349649 {x : ℝ} (hx : 1349649 ≤ x) (hy : x ≤ 1350247) :
    -303 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1349649 psi_ticks_1349649
      check_1349649 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 162. -/
public theorem psi_ticks_1350247 :
    (1349969144463903044 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1350247 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1349649 (by decide)
      psi_ticks_1349649 check_1349649
  have ht :
    events1349649.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1349376290699149123 =
      1349969144463903044 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 162. -/
public theorem psi_gaussian_part162_0 {x : ℝ} (hl : 1340702 ≤ x) (hu : x ≤ 1349649) :
    -273 ≤ Chebyshev.psi x - x := by
  by_cases h1345593 : x ≤ 1345593
  · exact floor_1340702 hl h1345593
  by_cases h1349648 : x ≤ 1349648
  · exact floor_1345593 (le_of_not_ge h1345593) h1349648
  exact floor_1349648 (le_of_not_ge h1349648) hu

/-- The signed Chebyshev bound on this part of compressed cell 162. -/
public theorem psi_gaussian_part162_1 {x : ℝ} (hl : 1349648 ≤ x) (hu : x ≤ 1350247) :
    -303 ≤ Chebyshev.psi x - x := by
  by_cases h1349649 : x ≤ 1349649
  · exact (by norm_num only : (-303 : ℝ) ≤ -273).trans (floor_1349648 hl h1349649)
  exact floor_1349649 (le_of_not_ge h1349649) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
