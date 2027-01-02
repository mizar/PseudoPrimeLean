/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary148
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 149 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 17 proposed prime-power events for the signed walk. -/
private noncomputable def events1092924 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 17 1092929 0x4120216120204021c1a0a06020c1020]

private theorem check_1092924 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1093144 1092924
        1092523256906886161 events1092924 =
      true := by
  decide +kernel

private theorem psi_ticks_1093144 :
    (1092759632977105356 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1093144 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1092924 (by decide)
      psi_ticks_1092924 check_1092924
  have ht :
    events1092924.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1092523256906886161 =
      1092759632977105356 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 388 proposed prime-power events for the signed walk. -/
private noncomputable def events1093144 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1093159 0xc0406020c18062e0e1206041212061a04140a08060a1806060e1602160e04,
      k197PrimeRun 32 1093571 0x81014060c121804060e220c18020408060a061212020c04061202042a0e06,
      k197PrimeRun 32 1093957 0x620060c16061e1a1c1a160e040c020616020a0816020a12120c020402160c,
      k197PrimeRun 32 1094407 0x240a0804060c020c180406141e060a06020604080c1c120c08040804140604,
      k197PrimeRun 32 1094759 0x4082a1c14041202041418100e06061210020a0e0a06260a021606020a120e,
      k197PrimeRun 32 1095209 0x20c0c060a0c1a0c0406140c060406061802340618061a1e0604080a06020c,
      k197PrimeRun 32 1095613 0x41a2a0a12020c10183008040602060c0a12020a021c0c0606080616142812,
      k197PrimeRun 32 1096079 0x2208060408041a180418060e060a0c021614121630120c1a041208061c0212,
      k197PrimeRun 32 1096549 0xc020a0620240c0a020616020c0a0e0618160e180c1222080a0c1a16020604,
      k197PrimeRun 32 1096999 0x406200412081c0218041a1e100c060e0a2004021c020a140c120c0a0c080a,
      k197PrimeRun 32 1097441 0xa080a021e160608280e0c060c1e0a060212061c2a08060406140c12161202,
      k197PrimeRun 32 1097891 0x1c020a0e12240c0a080a020424120c0c081804240e0622240e0a0e06060402,
      k197PrimeRun 4 1098373 0x41206]

private theorem check_1093144 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-424000000000000) 1098424 1093144
        1092759632977105356 events1093144 =
      true := by
  decide +kernel

private theorem floor_1093144 {x : ℝ} (hx : 1093144 ≤ x) (hy : x ≤ 1098424) :
    -424 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1093144 psi_ticks_1093144
      check_1093144 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1098424 :
    (1098155510845149588 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1098424 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1093144 (by decide)
      psi_ticks_1093144 check_1093144
  have ht :
    events1093144.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1092759632977105356 =
      1098155510845149588 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 397 proposed prime-power events for the signed walk. -/
private noncomputable def events1098424 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1098439 0x60e6a0e0c120c04320616021210061212080a14340816021c020a060c0804,
      k197PrimeRun 32 1098989 0xa02100216061a0a0e04140a120c0218181204062012040e0610021606142a,
      k197PrimeRun 32 1099433 0xc0e100c02040606181214100606021e100e0c06120406060806040218041a,
      k197PrimeRun 32 1099793 0x804060c0210081608041a0c0a020c040e0c240418063c08100212060a0806,
      k197PrimeRun 15 1100213 0x6041404200a0818060c0c061806, [⟨1100401, 1049, 2⟩],
      k197PrimeRun 32 1100419 0x60c020402180a0e06041a40021c0c1e140a0c0c0e1e0406140c0414040216,
      k197PrimeRun 32 1100887 0xe0c06160812040c08101e1812120e0a1a1012060606145e1e0e0c0c0a0606,
      k197PrimeRun 32 1101407 0x606120a24060210021608160614060a060c1a0c04060224061c06020a0c02,
      k197PrimeRun 32 1101781 0x240e060c060408041e062a0624060e062208120406020c10120c140c1c0816,
      k197PrimeRun 32 1102243 0xa06500c040e060a0e280212060a060c02100e04380414060616080c060406,
      k197PrimeRun 32 1102681 0xc080a080c0c040c0c1212020a080412080610080a380a0e0402060c10020a,
      k197PrimeRun 32 1103041 0x16080610060c0c42120c021e100c021614180a0c080c1c0e0a0804060e1c12,
      k197PrimeRun 29 1103533 0xc08041a0a06082e06121e0c0e183c0604080406080c040602120c10]

private theorem check_1098424 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-424000000000000) 1103924 1098424
        1098155510845149588 events1098424 =
      true := by
  decide +kernel

private theorem floor_1098424 {x : ℝ} (hx : 1098424 ≤ x) (hy : x ≤ 1103924) :
    -424 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1098424 psi_ticks_1098424
      check_1098424 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1103924 :
    (1103671585025853894 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1103924 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1098424 (by decide)
      psi_ticks_1098424 check_1098424
  have ht :
    events1098424.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1098155510845149588 =
      1103671585025853894 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 412 proposed prime-power events for the signed walk. -/
private noncomputable def events1103924 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1103933 0x4140a0c0c0c0e042a06140408060a0e16120212060606041226181c020630,
      k197PrimeRun 15 1104379 0xa1e02181006140c1e1204120618, [⟨1104601, 1051, 2⟩],
      k197PrimeRun 32 1104613 0x412060e0a0c18140a020a0e0604060c021002060402061804140c0a022806,
      k197PrimeRun 32 1104947 0x1e0a2c04020406122604061e0e040606081006080610202a04021c0e0a320c,
      k197PrimeRun 32 1105441 0x6141c022e120216080a020a0c08060402040e06040816020a12060c260610,
      k197PrimeRun 32 1105823 0x60a0e060c0412020a0816081c020c12281e022202121806160804060c0e18,
      k197PrimeRun 32 1106257 0x10121802061c1806140c041212020c0616021206040c0614122e06120e0c0a,
      k197PrimeRun 32 1106689 0x121e0402100c14061014040e0c040e120a1e0c020a06140c0a0804060e0634,
      k197PrimeRun 32 1107107 0xa02101a040c08060a080c1c060e0a080c062406160230340e041a060a3002,
      k197PrimeRun 32 1107583 0x1c0e060c3408060604140c1c021c0c080604020406080a0c18062a023a1a0a,
      k197PrimeRun 32 1108057 0xa0614041a1c0602041410082e08060c0c061006140a02161404140c12040c,
      k197PrimeRun 32 1108469 0x606080604020a06080604021c1e0e0a0618060204060210061e060c020a08,
      k197PrimeRun 32 1108771 0x1808060c0c160816060224060438180c1602041a0a300204242c040210140a,
      k197PrimeRun 12 1109287 0xa020606180c0414121204]

private theorem check_1103924 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-424000000000000) 1109424 1103924
        1103671585025853894 events1103924 =
      true := by
  decide +kernel

private theorem floor_1103924 {x : ℝ} (hx : 1103924 ≤ x) (hy : x ≤ 1109424) :
    -424 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1103924 psi_ticks_1103924
      check_1103924 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1109424 :
    (1109398379818497704 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1109424 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1103924 (by decide)
      psi_ticks_1103924 check_1103924
  have ht :
    events1103924.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1103671585025853894 =
      1109398379818497704 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 65 proposed prime-power events for the signed walk. -/
private noncomputable def events1109424 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1109431 0x60c080a0c1208160206160c0c0e3c0a0e0a12021e121c02120412020c042a,
      k197PrimeRun 32 1109891 0x41212020a0c12021612062a0e2206180e0c10141204060614241e0c060606,
      k197PrimeRun 1 1110367 0x0]

private theorem check_1109424 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-424000000000000) 1110396 1109424
        1109398379818497704 events1109424 =
      true := by
  decide +kernel

private theorem floor_1109424 {x : ℝ} (hx : 1109424 ≤ x) (hy : x ≤ 1110396) :
    -424 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1109424 psi_ticks_1109424
      check_1109424 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 149. -/
public theorem psi_ticks_1110396 :
    (1110303165515533415 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1110396 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1109424 (by decide)
      psi_ticks_1109424 check_1109424
  have ht :
    events1109424.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1109398379818497704 =
      1110303165515533415 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 149. -/
public theorem psi_gaussian_part149_0 {x : ℝ} (hl : 1093144 ≤ x) (hu : x ≤ 1110396) :
    -424 ≤ Chebyshev.psi x - x := by
  by_cases h1098424 : x ≤ 1098424
  · exact floor_1093144 hl h1098424
  by_cases h1103924 : x ≤ 1103924
  · exact floor_1098424 (le_of_not_ge h1098424) h1103924
  by_cases h1109424 : x ≤ 1109424
  · exact floor_1103924 (le_of_not_ge h1103924) h1109424
  exact floor_1109424 (le_of_not_ge h1109424) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
