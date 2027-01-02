/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary162
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 163 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 9 proposed prime-power events for the signed walk. -/
private noncomputable def events1350247 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 9 1350257 0x20a0c02041a0a14]

private theorem check_1350247 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1350356 1350247
        1349969144463903044 events1350247 =
      true := by
  decide +kernel

private theorem psi_ticks_1350356 :
    (1350096187062590006 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1350356 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1350247 (by decide)
      psi_ticks_1350247 check_1350247
  have ht :
    events1350247.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1349969144463903044 =
      1350096187062590006 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 169 proposed prime-power events for the signed walk. -/
private noncomputable def events1350356 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1350367 0x2060c160606141e0612100e1e0a020a080c0a02160e04020a082e14040606,
      k197PrimeRun 32 1350761 0x18040204060c0606080a0816020a082a1002301204061a0604180e0a14060c,
      k197PrimeRun 32 1351169 0x202a04020c0640141002040e060a0e2e12120206100e040204021c0e100c02,
      k197PrimeRun 32 1351639 0xe1848060a020c0a081c02060c042c0a020408100e10021e042408061e0418,
      k197PrimeRun 32 1352111 0x201e0c0402161e060c020a0c1e0612020c0a0c1e120204020a1404121a0408,
      k197PrimeRun 2 1352543 0xe, [⟨1352569, 1163, 2⟩], k197PrimeRun 6 1352597 0xc100e1c02]

private theorem check_1350356 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-283000000000000) 1352747 1350356
        1350096187062590006 events1350356 =
      true := by
  decide +kernel

private theorem floor_1350356 {x : ℝ} (hx : 1350356 ≤ x) (hy : x ≤ 1352747) :
    -283 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1350356 psi_ticks_1350356
      check_1350356 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1352747 :
    (1352474851669719458 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1352747 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1350356 (by decide)
      psi_ticks_1350356 check_1350356
  have ht :
    events1350356.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1350096187062590006 =
      1352474851669719458 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1352747 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1352747 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-275000000000000) 1352748 1352747
        1352474851669719458 events1352747 =
      true := by
  decide +kernel

private theorem floor_1352747 {x : ℝ} (hx : 1352747 ≤ x) (hy : x ≤ 1352748) :
    -275 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1352747 psi_ticks_1352747
      check_1352747 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1352748 :
    (1352474851669719458 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1352748 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1352747 (by decide)
      psi_ticks_1352747 check_1352747
  have ht :
    events1352747.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1352474851669719458 =
      1352474851669719458 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 172 proposed prime-power events for the signed walk. -/
private noncomputable def events1352748 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1352749 0x1e100e0a0c0806060a08060624040e0a0c080a020c0a2004140402040c0804,
      k197PrimeRun 32 1353091 0xc1e4008100e10240e06062a120a080c04080a02100210021812062404200a,
      k197PrimeRun 32 1353607 0x604021806040612201008060618120c12121804140a1406060c0a260c1006,
      k197PrimeRun 32 1354021 0xa4e021e0c0606040c0e040c0216141002160e0c16061a2e0c060606080610,
      k197PrimeRun 32 1354487 0x60402061e0c0c180c1204060222241e18180c020c22020c060c181816020c,
      k197PrimeRun 12 1354957 0x20a06181208101a220618]

private theorem check_1352748 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-275000000000000) 1355142 1352748
        1352474851669719458 events1352748 =
      true := by
  decide +kernel

private theorem floor_1352748 {x : ℝ} (hx : 1352748 ≤ x) (hy : x ≤ 1355142) :
    -275 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1352748 psi_ticks_1352748
      check_1352748 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 163. -/
public theorem psi_gaussian_part163_0 {x : ℝ} (hl : 1350356 ≤ x) (hu : x ≤ 1352748) :
    -283 ≤ Chebyshev.psi x - x := by
  by_cases h1352747 : x ≤ 1352747
  · exact floor_1350356 hl h1352747
  exact (by norm_num only : (-283 : ℝ) ≤ -275).trans (floor_1352747 (le_of_not_ge h1352747) hu)

/-- The signed Chebyshev bound on this part of compressed cell 163. -/
public theorem psi_gaussian_part163_1 {x : ℝ} (hl : 1352747 ≤ x) (hu : x ≤ 1355142) :
    -275 ≤ Chebyshev.psi x - x := by
  by_cases h1352748 : x ≤ 1352748
  · exact floor_1352747 hl h1352748
  exact floor_1352748 (le_of_not_ge h1352748) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
