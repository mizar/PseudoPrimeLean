/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary143
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk
import all PseudoPrime.PrimeTestBounds.MillerRabin.SignedPsiRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Psi961539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch991539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch996539

/-! # Signed Chebyshev bound across one million for the next compressed cell -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def start986539 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨986539, 986240342261767815, 986247008254562085, 1095517575725254, 1095530504794266⟩

private theorem start_986539_valid : AnalyticNumberTheory.JointChebyshev.Valid start986539 :=
  seed_986539

private def start991539 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨991539, 991140935656725200, 991147608655976359, 1095517575725254, 1095530504794266⟩

private theorem start_991539_valid : AnalyticNumberTheory.JointChebyshev.Valid start991539 :=
  (AnalyticNumberTheory.JointChebyshev.batch986539 start_986539_valid).1

private def start996539 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨996539, 996077836842586904, 996084532522276670, 1102422326452684, 1102435268224133⟩

private theorem start_996539_valid : AnalyticNumberTheory.JointChebyshev.Valid start996539 :=
  (AnalyticNumberTheory.JointChebyshev.batch991539 start_991539_valid).1

private def start1000000 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨1000000, 999586518104918955, 999593238652839812, 1102422326452684, 1102435268224133⟩

private theorem start_1000000_valid : AnalyticNumberTheory.JointChebyshev.Valid start1000000 :=
  (AnalyticNumberTheory.JointChebyshev.batch996539 start_996539_valid).1

private theorem signed_144_986539 {x : ℝ} (hx : 986539 ≤ x) (hy : x ≤ 991539) :
    -543 ≤ Chebyshev.psi x - x := by
  let row : SignedPsiRow := ⟨986539, 991539, -543000000000000⟩
  have h :=
    signed_row_of_walk (rs := [row]) (fallback := -1000000000000000) (a := 986539) (b := 991540)
      (k := 5001) (r := row) (by decide) start_986539_valid (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) hx hy
  norm_num only [row, AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem signed_144_991539 {x : ℝ} (hx : 991539 ≤ x) (hy : x ≤ 996539) :
    -543 ≤ Chebyshev.psi x - x := by
  let row : SignedPsiRow := ⟨991539, 996539, -543000000000000⟩
  have h :=
    signed_row_of_walk (rs := [row]) (fallback := -1000000000000000) (a := 991539) (b := 996540)
      (k := 5001) (r := row) (by decide) start_991539_valid (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) hx hy
  norm_num only [row, AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem signed_144_996539 {x : ℝ} (hx : 996539 ≤ x) (hy : x ≤ 1000000) :
    -543 ≤ Chebyshev.psi x - x := by
  let row : SignedPsiRow := ⟨996539, 1000000, -543000000000000⟩
  have h :=
    signed_row_of_walk (rs := [row]) (fallback := -1000000000000000) (a := 996539) (b := 1000001)
      (k := 3462) (r := row) (by decide) start_996539_valid (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) hx hy
  norm_num only [row, AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The 566 proposed prime-power events for the signed walk. -/
private noncomputable def events144 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1000003 0x40c0e0a18140a0c021014041212020c0606040c0c08120c0412122a02041e,
      k197PrimeRun 32 1000403 0x21224100e280218060c0a02100c12020a140a021e06041e32041802040e06,
      k197PrimeRun 32 1000859 0x1e1216060e040e061e100e0402060c1c0e04060e04120804260a020c121c02,
      k197PrimeRun 32 1001279 0xa081c0612060c0212041a0a18080c10140a0c02060c10061404020a080c0c,
      k197PrimeRun 32 1001659 0xa0806040c0c201c060204180606081648080a0c0206040e28140a1a040e0a,
      k197PrimeRun 32 1002109 0xa06060e0a061206181a10020a0204022a0a1a04020a060e2412160206160c,
      k197PrimeRun 32 1002511 0x80604021e04080c0a0e0402100c120206041e1a061804240608101a040606,
      k197PrimeRun 32 1002887 0x1e100c060e122802063408160206060604260a14100216062a020c040e0606,
      k197PrimeRun 32 1003349 0x606080412120e300406020a080c28061a0a26061e10060e100c0204020a02,
      k197PrimeRun 32 1003757 0xc2a06140412021c0c0e0604140640060e0c1204020a080a2616021e100806,
      k197PrimeRun 32 1004233 0xa06020a02063420060a0e0a1a1206100804080c1c1e0828060e0a06080628,
      k197PrimeRun 32 1004723 0x1a120a02180616060216080c0a06061406040e2e06081e4c12120c0204060e,
      k197PrimeRun 32 1005203 0x20a0e180a0c0e0a12020a0e041212020c0a120e041406121c020a06060806,
      k197PrimeRun 32 1005581 0x4181a100e040e120c160612021c3206063c0a2a081602100e04061202180c,
      k197PrimeRun 32 1006123 0x18060a0c02040216020402160c0e040804060c0218040c0602060a02040e0a,
      k197PrimeRun 32 1006393 0x1008063010020c120c120a3c0e0414041406180c040c12060e160206160828,
      k197PrimeRun 32 1006879 0xa0230060c1c18060c18080a02120a08160c18021e04080a140c0424060804,
      k197PrimeRun 22 1007317 0x260a0228081608160e1008120c0c100e0616060e16]

private theorem events144_checked :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-543000000000000) 1007647 999999
        999586518104918955 events144 =
      true := by
  decide +kernel

/-- The exit prefix from cell 144 seeds the next signed Chebyshev batch. -/
public theorem psi_ticks_1007647 :
    (1007408222747170606 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1007647 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events144 (a := 999999) (ticks :=
      999586518104918955) (by decide) start_1000000_valid.2.psiLo events144_checked
  have ht :
    events144.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        999586518104918955 =
      1007408222747170606 := by
    decide +kernel
  rw [ht] at h
  exact h

private theorem signed_144_1000000 {x : ℝ} (hx : 1000000 ≤ x) (hy : x ≤ 1007647) :
    -543 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound (floor := -543000000000000) (stop :=
      1007647) events144 start_1000000_valid.2.psiLo events144_checked
      ((by norm_num only : (999999 : ℝ) ≤ 1000000).trans hx) hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- Across the squared cutoffs of compressed cell 144, the one-sided prefix
walk proves a lower bound for the signed Chebyshev error. -/
public theorem psi_k197_cell144 {x : ℝ} (hx : 991226 ≤ x) (hy : x ≤ 1007647) :
    -543 ≤ Chebyshev.psi x - x := by
  by_cases h1 : x ≤ 991539
  · exact signed_144_986539 ((by norm_num only : (986539 : ℝ) ≤ 991226).trans hx) h1
  by_cases h2 : x ≤ 996539
  · exact signed_144_991539 (le_of_not_ge h1) h2
  by_cases h3 : x ≤ 1000000
  · exact signed_144_996539 (le_of_not_ge h2) h3
  exact signed_144_1000000 (le_of_not_ge h3) hy

end PseudoPrime.PrimeTestBounds.MillerRabin
