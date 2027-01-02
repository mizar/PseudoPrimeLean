/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary153
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 154 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 33 proposed prime-power events for the signed walk. -/
private noncomputable def events1199607 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1199617 0x6181018060e0a060e16060c060e060c0c0c0a30080c0a06060e041e060204,
      k197PrimeRun 1 1200007 0x0]

private theorem check_1199607 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1200051 1199607
        1200104140877214415 events1199607 =
      true := by
  decide +kernel

private theorem psi_ticks_1200051 :
    (1200566063856380948 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1200051 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1199607 (by decide)
      psi_ticks_1199607 check_1199607
  have ht :
    events1199607.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1200104140877214415 =
      1200566063856380948 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 345 proposed prime-power events for the signed walk. -/
private noncomputable def events1200051 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1200061 0xa0818060c06280e060604020a020a08120a0636142a04080c06161e1a0610,
      k197PrimeRun 32 1200527 0xc1e0a0606080c1c02040e1e0616020a141c0c2604060c061e061a04180236,
      k197PrimeRun 32 1201003 0x1e3a2c0a120218160e060c0c10120c080a0c180608060a0e0c0c0610060210,
      k197PrimeRun 32 1201481 0x140a24140a020c1014063a14060408042c0604201210080616080a14040602,
      k197PrimeRun 32 1201961 0x8040e0a18080a0c080a021c081e0612160812040e06100c020406080a1e08,
      k197PrimeRun 32 1202347 0x606100804081c0234380402120622080c2a06040e060402180a0806241810,
      k197PrimeRun 32 1202827 0x4141e04080406120e120a02160614180a30200a0e04143a0e04060806060a,
      k197PrimeRun 5 1203329 0x2100c02, [⟨1203409, 1097, 2⟩],
      k197PrimeRun 32 1203421 0x80a06020c061012060228021606141608041a0a0e181810061404060e0610,
      k197PrimeRun 32 1203827 0x1c180c180c02100c02160e063c1210200c0604080a020a060c02060618160e,
      k197PrimeRun 32 1204279 0x280c120c120c141014060a0e16200a0c0e10061202041a0c0c1c061a1c140a,
      k197PrimeRun 19 1204783 0x8040822142e0c021e2e080a020c240a1a04]

private theorem check_1200051 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-11000000000000) 1205107 1200051
        1200566063856380948 events1200051 =
      true := by
  decide +kernel

private theorem floor_1200051 {x : ℝ} (hx : 1200051 ≤ x) (hy : x ≤ 1205107) :
    -11 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1200051 psi_ticks_1200051
      check_1200051 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1205107 :
    (1205389046902948900 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1205107 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1200051 (by decide)
      psi_ticks_1200051 check_1200051
  have ht :
    events1200051.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1200566063856380948 =
      1205389046902948900 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 375 proposed prime-power events for the signed walk. -/
private noncomputable def events1205107 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1205117 0x122e06080a020a0e18100204080c0a1a180a262e061e06140c28060e240402,
      k197PrimeRun 32 1205629 0xa1a040e160812041a12040830182806060e04120e04060e0c0c060a06080a,
      k197PrimeRun 32 1206059 0x60c101a10080618060612040c1e0e041e060e0a0c0608040c0614122a0a02,
      k197PrimeRun 32 1206479 0x481c0e12120a080402060c060c0a080a020a08042a122006040e0a0e0a2012,
      k197PrimeRun 32 1206973 0xc080c0c0604021018080a0c0e0c340c0e0a0204060e040e240406061a1606,
      k197PrimeRun 32 1207379 0x180e0a06142a480c0618061612201618063c080a080a0c2a06020a0c0e1008,
      k197PrimeRun 32 1207961 0xc101e260402120a1a0402120a140c120a120e0418140c1806040204240212,
      k197PrimeRun 32 1208407 0x360a0e060a0c081006020c240a181208040e06063c120408280e2e0e180a06,
      k197PrimeRun 32 1208939 0x60a1a18060408120c060a0e0a080a120c0c12080618040614180c0a321002,
      k197PrimeRun 32 1209367 0x21c02060a06121e020a1a1810020c1e04060e0612161a04120606140a300c,
      k197PrimeRun 32 1209821 0xc12040e1008060c1804140a1a10020a0210021018060e0c102a0606180c14,
      k197PrimeRun 23 1210259 0x3008121810061212020c10020604020406080a123e1e]

private theorem check_1205107 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-11000000000000) 1210607 1205107
        1205389046902948900 events1205107 =
      true := by
  decide +kernel

private theorem floor_1205107 {x : ℝ} (hx : 1205107 ≤ x) (hy : x ≤ 1210607) :
    -11 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1205107 psi_ticks_1205107
      check_1205107 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1210607 :
    (1210640680565390054 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1210607 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1205107 (by decide)
      psi_ticks_1205107 check_1205107
  have ht :
    events1205107.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1205389046902948900 =
      1210640680565390054 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 409 proposed prime-power events for the signed walk. -/
private noncomputable def events1210607 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1210609 0xc14120a060c12060e040204021c0c0c02100206060a18061e064802061204,
      k197PrimeRun 32 1211027 0xc0c22140c040e04082a06160816021222141008040c1a3604021602060c0c,
      k197PrimeRun 32 1211503 0x60a080a0c061404060804120c0c080a0204061208120402041e0e0606061c,
      k197PrimeRun 32 1211827 0xa18080a0e061608040e181c02102a08061806060c10320a020a0e22060e10,
      k197PrimeRun 32 1212301 0x120a06060e060616081c022a121e041e08061e040204061a04180c0e100c12,
      k197PrimeRun 32 1212769 0x6120608100606020c12101e0c0804020a120c140402040816061206060804,
      k197PrimeRun 32 1213097 0x40c0e120c22020c120c0c300c0a120c1a1e0c060c1c18061e020a0804140c,
      k197PrimeRun 32 1213591 0x4080a0804020a12062004081c141204020a0614300c0406080a020414060a,
      k197PrimeRun 32 1213951 0x60608160e182212080c18100216080610081204060e0414101e08100c1e1e,
      k197PrimeRun 32 1214417 0x34120606081218040c0206040210021006180e0606220e1e060c0c060c0a0e,
      k197PrimeRun 32 1214827 0xc200a140c18060604180c12140420120c2404060804020a0e0a0e12181216,
      k197PrimeRun 32 1215299 0x18020a06020624040e10200c0a022206060c02040c0e0a0618080a14120a02,
      k197PrimeRun 25 1215679 0x41202181608045604021212160606080c28080a1a181018]

private theorem check_1210607 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-11000000000000) 1216107 1210607
        1210640680565390054 events1210607 =
      true := by
  decide +kernel

private theorem floor_1210607 {x : ℝ} (hx : 1210607 ≤ x) (hy : x ≤ 1216107) :
    -11 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1210607 psi_ticks_1210607
      check_1210607 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1216107 :
    (1216370304040720745 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1216107 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1210607 (by decide)
      psi_ticks_1210607 check_1210607
  have ht :
    events1210607.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1210640680565390054 =
      1216370304040720745 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 150 proposed prime-power events for the signed walk. -/
private noncomputable def events1216107 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1216109 0x610020c040e16121e080a080c041806080616020a023c041824241a04180e,
      k197PrimeRun 3 1216591 0x20a, [⟨1216609, 1103, 2⟩],
      k197PrimeRun 32 1216619 0x6080c0a0e0c0a0c02180a18080412020612100806100e0408160c06120c3e,
      k197PrimeRun 32 1217033 0x2a160c080604021c081c0e0606100c081804020a0c06060e040c0608060414,
      k197PrimeRun 32 1217399 0x21204260c06160c20040608060c041e3818040c0c1a060402041814060a08,
      k197PrimeRun 18 1217861 0xa202e1a1c0c0e1006080606040e040620]

private theorem check_1216107 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-11000000000000) 1218134 1216107
        1216370304040720745 events1216107 =
      true := by
  decide +kernel

private theorem floor_1216107 {x : ℝ} (hx : 1216107 ≤ x) (hy : x ≤ 1218134) :
    -11 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1216107 psi_ticks_1216107
      check_1216107 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 154. -/
public theorem psi_ticks_1218134 :
    (1218465096793127996 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1218134 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1216107 (by decide)
      psi_ticks_1216107 check_1216107
  have ht :
    events1216107.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1216370304040720745 =
      1218465096793127996 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 154. -/
public theorem psi_gaussian_part154_0 {x : ℝ} (hl : 1200051 ≤ x) (hu : x ≤ 1218134) :
    -11 ≤ Chebyshev.psi x - x := by
  by_cases h1205107 : x ≤ 1205107
  · exact floor_1200051 hl h1205107
  by_cases h1210607 : x ≤ 1210607
  · exact floor_1205107 (le_of_not_ge h1205107) h1210607
  by_cases h1216107 : x ≤ 1216107
  · exact floor_1210607 (le_of_not_ge h1210607) h1216107
  exact floor_1216107 (le_of_not_ge h1216107) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
