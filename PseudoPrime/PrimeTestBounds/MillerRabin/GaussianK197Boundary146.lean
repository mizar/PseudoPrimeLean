/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary145
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 146 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 37 proposed prime-power events for the signed walk. -/
private noncomputable def events1041118 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1041119 0x240a0216063018060e0c06041206020c100c021002122202040c020c0a0602,
      k197PrimeRun 5 1041511 0x6180c06]

private theorem check_1041118 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-800000000000000) 1041561 1041118
        1040938690913544724 events1041118 =
      true := by
  decide +kernel

private theorem psi_ticks_1041561 :
    (1041451362575704204 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1041561 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1041118 (by decide)
      psi_ticks_1041118 check_1041118
  have ht :
    events1041118.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1040938690913544724 =
      1041451362575704204 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 390 proposed prime-power events for the signed walk. -/
private noncomputable def events1041561 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1041563 0x8160c1e0c0e04140606040c0c061e06081614061e1c02120a180222060608,
      k197PrimeRun 32 1042001 0x1208040c1802162402040810021e1206042a080a020c060408040626041214,
      k197PrimeRun 2 1042427 0xc, [⟨1042441, 1021, 2⟩],
      k197PrimeRun 32 1042451 0x204240c0c080a1412161a18060a060630020c0a020a0e06062a0604201212,
      k197PrimeRun 32 1042931 0x1808121c0c0c06020c3a0804080a08060406240e0402160624180c0e240c12,
      k197PrimeRun 32 1043453 0x2063a0606020606041416121406121612020402041e0e0c0a080c0c0a0c0e,
      k197PrimeRun 32 1043843 0xa08100606020c060c0a0624060c1a0c1204260c12160602160218040c0806,
      k197PrimeRun 32 1044247 0x180a061a040e0a1e0c081e160608061c0c06080c040e06042c0a02040c0e0a,
      k197PrimeRun 32 1044689 0x121006080a061a1e0a26040c120804080616021c020c060a020a0204061e08,
      k197PrimeRun 32 1045063 0x122a040c020c040218121c0c021e042004080618060a1a0402160606061e12,
      k197PrimeRun 32 1045493 0x1238042c120c0a120224180a02240c100c080a0c0e22020c0a02040e06100e,
      k197PrimeRun 32 1045987 0x2220e06041202120412420612021e040c0206043c0620040810020412200a,
      k197PrimeRun 32 1046459 0x81210141e040e1006140a060c440a0e06041202100e1c020a08161e081626,
      k197PrimeRun 3 1046977 0x610]

private theorem check_1041561 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-440000000000000) 1047000 1041561
        1041451362575704204 events1041561 =
      true := by
  decide +kernel

private theorem floor_1041561 {x : ℝ} (hx : 1041561 ≤ x) (hy : x ≤ 1047000) :
    -440 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1041561 psi_ticks_1041561
      check_1041561 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1047000 :
    (1046849362912130677 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1047000 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1041561 (by decide)
      psi_ticks_1041561 check_1041561
  have ht :
    events1041561.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1041451362575704204 =
      1046849362912130677 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 426 proposed prime-power events for the signed walk. -/
private noncomputable def events1047000 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1047031 0x61a12060402041206020a18080a1e02181012060204080c0a080c1012020a,
      k197PrimeRun 32 1047379 0x2a060a0c0e10080a020a0212040e04023a021c080c06160c080c0a02301c0c,
      k197PrimeRun 32 1047833 0x2a02041404320a02043c0c0206100e04020a080a080a140c06240402161208,
      k197PrimeRun 18 1048273 0x20c0a200a3c0e0a20041406040e221212, [⟨1048576, 2, 20⟩],
      k197PrimeRun 32 1048583 0xc141c2c0a0c06020c0a140a081608060a182604080616141c060e04080c06,
      k197PrimeRun 32 1049039 0x1608101a3006241012180c0812120604021c020406020c1008040c0e06060c,
      k197PrimeRun 32 1049471 0x406060c12121a1e0a140402040e18100c08041e140c0406080a0c0e040602,
      k197PrimeRun 32 1049843 0x1c0c02060420061602100c38041a0c0a12020c160e0a0c2a02061c02040806,
      k197PrimeRun 32 1050307 0x1e08041a040204060e5214121e280e061e1006020c060a1e18120c0608060a,
      k197PrimeRun 32 1050817 0xa08061e420414040204083a020a1218080a02040614100c240c020c220222,
      k197PrimeRun 32 1051313 0x1e080c220e060412020c060a140c0604062408120a020a2406080c18280e06,
      k197PrimeRun 32 1051759 0x12260412080c101416020c240408120408160e0a0e0a1e02120a0816081204,
      k197PrimeRun 32 1052203 0x14240604020a0e04022a0a060e16060e04500402060c0a0c06020a20060a12,
      k197PrimeRun 23 1052663 0xc0a202802040c081620060a02041e14040c0c0c0e1e]

private theorem check_1047000 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-440000000000000) 1053000 1047000
        1046849362912130677 events1047000 =
      true := by
  decide +kernel

private theorem floor_1047000 {x : ℝ} (hx : 1047000 ≤ x) (hy : x ≤ 1053000) :
    -440 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1047000 psi_ticks_1047000
      check_1047000 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1053000 :
    (1052742358090466611 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1053000 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1047000 (by decide)
      psi_ticks_1047000 check_1047000
  have ht :
    events1047000.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1046849362912130677 =
      1052742358090466611 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 381 proposed prime-power events for the signed walk. -/
private noncomputable def events1053000 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1053007 0x14060c1c0e0612160e1c1208160804021824060a024c060806040804062016,
      k197PrimeRun 32 1053491 0x8065a24060408280c080a020a0e060a064a180406020a0e060c0a12020c06,
      k197PrimeRun 32 1053971 0x604060c060222080c0418060c020a080a02242a120c0c060a1406040c0212,
      k197PrimeRun 32 1054363 0x240a0204260606120a120c020a0e061c12080622061410020a061e0c080406,
      k197PrimeRun 32 1054813 0x2202060a1202280216180204181e060e06121618240614041206320a0c0c06,
      k197PrimeRun 32 1055321 0xc1e04061218123c0206060618180c1c020c122208060a06080c1008040c1a,
      k197PrimeRun 32 1055801 0x80c24041410020a0804021c0c1a0c0a0c080610060e040c0e040c0c0c1208,
      k197PrimeRun 32 1056173 0x80616140c100c020a06142a1606020a080618060618060a021606180e1806,
      k197PrimeRun 32 1056589 0x40e060a200c0a140c061216081e04061e0e062212020c2808121206040e0a,
      k197PrimeRun 32 1057051 0x10140a2604020a380a120204140636100c08160c0e04240212061c0c180624,
      k197PrimeRun 32 1057579 0xa02100c120606200c0a0e041a16181a1c0c0224041212060e0a0212060418,
      k197PrimeRun 29 1058027 0x60204180c020a1a101806081606121808120402041a0a0e1012120e]

private theorem check_1053000 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-440000000000000) 1058398 1053000
        1052742358090466611 events1053000 =
      true := by
  decide +kernel

private theorem floor_1053000 {x : ℝ} (hx : 1053000 ≤ x) (hy : x ≤ 1058398) :
    -440 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1053000 psi_ticks_1053000
      check_1053000 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 146. -/
public theorem psi_ticks_1058398 :
    (1058026722301870374 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1058398 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1053000 (by decide)
      psi_ticks_1053000 check_1053000
  have ht :
    events1053000.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1052742358090466611 =
      1058026722301870374 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev lower bound on the squared cutoffs of compressed cell 146. -/
public theorem psi_k197_cell146 {x : ℝ} (hl : 1041561 ≤ x) (hu : x ≤ 1058398) :
    -440 ≤ Chebyshev.psi x - x := by
  by_cases h1047000 : x ≤ 1047000
  · exact floor_1041561 hl h1047000
  by_cases h1053000 : x ≤ 1053000
  · exact floor_1047000 (le_of_not_ge h1047000) h1053000
  exact floor_1053000 (le_of_not_ge h1053000) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
