/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary154
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 155 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 16 proposed prime-power events for the signed walk. -/
private noncomputable def events1218134 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 16 1218157 0x61a040e0606041a0a020a02120c0a]

private theorem check_1218134 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1218354 1218134
        1218465096793127996 events1218134 =
      true := by
  decide +kernel

private theorem psi_ticks_1218354 :
    (1218689303391194297 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1218354 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1218134 (by decide)
      psi_ticks_1218134 check_1218134
  have ht :
    events1218134.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1218465096793127996 =
      1218689303391194297 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 369 proposed prime-power events for the signed walk. -/
private noncomputable def events1218354 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1218367 0x8060c1608041212081e04120e10120c0c02182e0e06040608100c140a0810,
      k197PrimeRun 32 1218821 0x4020412081e0418241e12060c02120a143a0c02240408120a020a2a061808,
      k197PrimeRun 32 1219313 0xc06040e181006060206041406061e1c2a060c02060c0c0414160c2a08061e,
      k197PrimeRun 32 1219747 0x2241c02040602120c0604120c02060a020a0204060614040e040204140a06,
      k197PrimeRun 32 1220041 0x606221808540a0602340e0c1218060a060e06123406020a2420183016061e,
      k197PrimeRun 32 1220689 0x4120c140a1a0a020c101a0a0e060436060e1002040e06040c120e0c060c0a,
      k197PrimeRun 32 1221089 0x60414041e0606080610061e0804064a0a260408100218041a04200c061008,
      k197PrimeRun 32 1221541 0x810200c16140a2c0a1e020a120218060a022a2808060c0a1e08041e02060a,
      k197PrimeRun 32 1222037 0xe0a0e060a0c2616021014421c080408060c0a020a20100c021c202206080c,
      k197PrimeRun 32 1222561 0xc12041424061002120a0c0c080c06160606180c020c10080a1e02040e1006,
      k197PrimeRun 32 1222957 0x180616060c021c02101a061804061202100c1e1a0a0612080c0a08120a1a0a,
      k197PrimeRun 17 1223419 0x1e0c0412080c10062402120c0a020a12]

private theorem check_1218354 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-241000000000000) 1223634 1218354
        1218689303391194297 events1218354 =
      true := by
  decide +kernel

private theorem floor_1218354 {x : ℝ} (hx : 1218354 ≤ x) (hy : x ≤ 1223634) :
    -241 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1218354 psi_ticks_1218354
      check_1218354 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1223634 :
    (1223860903109445452 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1223634 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1218354 (by decide)
      psi_ticks_1218354 check_1218354
  have ht :
    events1218354.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1218689303391194297 =
      1223860903109445452 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 388 proposed prime-power events for the signed walk. -/
private noncomputable def events1223634 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1223683 0xc140a021206160224060a180c021218120c04065004060e0412081e040204,
      k197PrimeRun 32 1224131 0x2c043002062202180a0e2a0a081e0c060a020a021206040c0e0a18060e1002,
      k197PrimeRun 30 1224599 0xa12080a060e0a180614040212060402061c0e2a04181e060218042426,
      [⟨1225043, 107, 3⟩],
      k197PrimeRun 32 1225061 0x320c10080c1e040810060e162604241a041802040606020a02040608060606,
      k197PrimeRun 32 1225493 0x8040816201e120a1e0204140c0418060e16120c020a02060c120c0c0a0608,
      k197PrimeRun 32 1225897 0x2041e0614180412020a3e060a0e04060e0a0c1e0c0210120e1006080a020a,
      k197PrimeRun 32 1226311 0x81002040e0c16060c02100c18080a081c021204080a2c1e0a18060602120a,
      k197PrimeRun 32 1226711 0xa06080a021c023006360a06123c0818060406140a0e04020c06040c1a1c02,
      k197PrimeRun 32 1227173 0xa0212180a0c1238040c082a0616061a06181c1a10080604120216061e3c08,
      k197PrimeRun 32 1227719 0x120406060e180a08460804081204020418060e0c0618060a18060804201c32,
      k197PrimeRun 32 1228187 0xc041404020412120c1e02100c1e0204021216120612060c0e041a04181a06,
      k197PrimeRun 32 1228589 0x21c0618020a020606120c100206160c08043006141630020c160614120a0e,
      k197PrimeRun 5 1229071 0x12141006]

private theorem check_1223634 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-241000000000000) 1229134 1223634
        1223860903109445452 events1223634 =
      true := by
  decide +kernel

private theorem floor_1223634 {x : ℝ} (hx : 1223634 ≤ x) (hy : x ≤ 1229134) :
    -241 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1223634 psi_ticks_1223634
      check_1223634 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1229134 :
    (1229291154120634167 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1229134 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1223634 (by decide)
      psi_ticks_1223634 check_1223634
  have ht :
    events1223634.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1223860903109445452 =
      1229291154120634167 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 377 proposed prime-power events for the signed walk. -/
private noncomputable def events1229134 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1229141 0x6160806042a1404080a0602160c06020c1206040c140a0e04060204260a08,
      k197PrimeRun 22 1229519 0x42a14180a1e0c0c0c121a100e10141012021e0a02, [⟨1229881, 1109, 2⟩],
      k197PrimeRun 32 1229897 0x4060602120a261608060418120c022814240426060a0e060c1810021c0806,
      k197PrimeRun 32 1230349 0x26161208040c26161e06021e0c1018080a081e0c0a081c200a0c0204020412,
      k197PrimeRun 32 1230863 0x10021606020610061e0c021c0602120a0c020a2402041e12081c061a0a0206,
      k197PrimeRun 32 1231261 0x80a021806220218060c0a02041e020a180602161202120604060212060a06,
      k197PrimeRun 32 1231613 0x40c061412360606040e100c020c0a080c060a0e04140c0c0c060412062012,
      k197PrimeRun 32 1232069 0x60432100810060e060a08040c18020c0c1c08161a1006080c120c52060c02,
      k197PrimeRun 32 1232563 0x61a1c141002041e0620100e1c02060c1608041a3406180618022806081e0a,
      k197PrimeRun 32 1233097 0xc040e0c041422020402162004020a2a060c2604080a2016060224160e0604,
      k197PrimeRun 32 1233563 0xe0a24021222140610080c24460210020a1e0c3806061608040806060a0806,
      k197PrimeRun 32 1234067 0x1a1e0406060e0630181618020c0c1002101826120a0204062c280e10080a20,
      k197PrimeRun 2 1234613 0xe]

private theorem check_1229134 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-241000000000000) 1234634 1229134
        1229291154120634167 events1229134 =
      true := by
  decide +kernel

private theorem floor_1229134 {x : ℝ} (hx : 1229134 ≤ x) (hy : x ≤ 1234634) :
    -241 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1229134 psi_ticks_1229134
      check_1229134 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1234634 :
    (1234571178347605125 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1234634 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1229134 (by decide)
      psi_ticks_1229134 check_1229134
  have ht :
    events1229134.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1229291154120634167 =
      1234571178347605125 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 127 proposed prime-power events for the signed walk. -/
private noncomputable def events1234634 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1234657 0x60a14160e061e160210320c10140a020412060e0a020a080a020a1a12101e,
      k197PrimeRun 32 1235131 0x40e0a02100c021c060e0624060c061006120c0206043008060a080a080406,
      k197PrimeRun 32 1235497 0x6041e0e04141204080c22020a0e040c021c320a200a06023a14041e240204,
      k197PrimeRun 31 1235999 0xc08060a1a0a020c120a14160e2e080c0a3014060412081e0a0254043812]

private theorem check_1234634 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-241000000000000) 1236575 1234634
        1234571178347605125 events1234634 =
      true := by
  decide +kernel

private theorem floor_1234634 {x : ℝ} (hx : 1234634 ≤ x) (hy : x ≤ 1236575) :
    -241 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1234634 psi_ticks_1234634
      check_1234634 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 155. -/
public theorem psi_ticks_1236575 :
    (1236352611338535902 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1236575 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1234634 (by decide)
      psi_ticks_1234634 check_1234634
  have ht :
    events1234634.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1234571178347605125 =
      1236352611338535902 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 155. -/
public theorem psi_gaussian_part155_0 {x : ℝ} (hl : 1218354 ≤ x) (hu : x ≤ 1236575) :
    -241 ≤ Chebyshev.psi x - x := by
  by_cases h1223634 : x ≤ 1223634
  · exact floor_1218354 hl h1223634
  by_cases h1229134 : x ≤ 1229134
  · exact floor_1223634 (le_of_not_ge h1223634) h1229134
  by_cases h1234634 : x ≤ 1234634
  · exact floor_1229134 (le_of_not_ge h1229134) h1234634
  exact floor_1234634 (le_of_not_ge h1234634) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
