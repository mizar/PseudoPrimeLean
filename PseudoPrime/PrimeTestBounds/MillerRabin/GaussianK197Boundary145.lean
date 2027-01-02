/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary144
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 145 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 23 proposed prime-power events for the signed walk. -/
private noncomputable def events1007647 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 23 1007651 0x41e080606060c120408060412020604080a080a021e]

private theorem check_1007647 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1007866 1007647
        1007408222747170606 events1007647 =
      true := by
  decide +kernel

private theorem psi_ticks_1007866 :
    (1007726157192264724 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1007866 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1007647 (by decide)
      psi_ticks_1007647 check_1007647
  have ht :
    events1007647.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1007408222747170606 =
      1007726157192264724 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 383 proposed prime-power events for the signed walk. -/
private noncomputable def events1007866 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1007873 0x60a080604060e0a060606181a1e3a0204060e040c18060c0212060c1e040e,
      k197PrimeRun 32 1008317 0x2a2a040204120210081006180e04061a100e040c020a020616061406100806,
      k197PrimeRun 32 1008719 0x1218240c0c1e10020604200a0e0a020a1e0804020402160c08100c02061e18,
      k197PrimeRun 32 1009153 0x41a120610120c0e0408040e160210020a021e0c04061e060206041a040204,
      k197PrimeRun 32 1009499 0xe0a12081c0e1006120c140622060e3a120206060a060c081c0e1606180602,
      k197PrimeRun 32 1009963 0x6061e080408041a18041820061c1a2202160c180c022e020c241e0604021c,
      k197PrimeRun 32 1010491 0x4021014120a180c06080c04080604021c021e040c2c0406260c121e0a080a,
      k197PrimeRun 32 1010917 0xc2a08040620060408041a180418021e100c0206041e08100c080a02181c0c,
      k197PrimeRun 32 1011349 0x12100e0c040e1614060412080a1e020a020418060e1e420c180a060e060c0a,
      k197PrimeRun 32 1011799 0xc040c0c060c0c0c0e1e060406081e060c16021c060c0e04061418043e0a12,
      k197PrimeRun 32 1012241 0x120e0a0218040606120812060a08060a020a0c02120604300e120a0c060212,
      k197PrimeRun 31 1012597 0x40c0e240c102a1e0212161202060c120c040e04080c10061404020c1204]

private theorem check_1007866 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1013000 1007866
        1007726157192264724 events1007866 =
      true := by
  decide +kernel

private theorem floor_1007866 {x : ℝ} (hx : 1007866 ≤ x) (hy : x ≤ 1013000) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1007866 psi_ticks_1007866
      check_1007866 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1013000 :
    (1013021475732215931 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1013000 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1007866 (by decide)
      psi_ticks_1007866 check_1007866
  have ht :
    events1007866.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1007726157192264724 =
      1013021475732215931 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 427 proposed prime-power events for the signed walk. -/
private noncomputable def events1013000 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1013003 0x2041802180628021c021630081e0c0c040e0a020a18062c0a500a0c0c1406,
      k197PrimeRun 32 1013563 0x1606020c1c0804060608061612061a0c0c04020c0c060a1e0c021206160c06,
      k197PrimeRun 32 1013923 0x1204060c02100e1804021c1e0204140c04080c06040608181c1808160e3c0a,
      k197PrimeRun 32 1014361 0xc041e08100e060c0a0216141c080a0e18160e0a08121c06120c063608120a,
      k197PrimeRun 32 1014863 0x282046081c0804140c041a040c080606040608041e1410140c2212020a0806,
      k197PrimeRun 32 1015361 0xe0c061e2218021e0a020a0812060a0602120a08040602120a0e0622020402,
      k197PrimeRun 32 1015727 0xc16060e10021206040c02120a0e3006060a060e06120a0e060a2c1006080c,
      k197PrimeRun 32 1016137 0x10080402281e08240c120412021c0c02100224281a06040612021c0e060a06,
      k197PrimeRun 32 1016599 0xa1404240c0c060c02060c120a021e060432060604180c062a081216140a0c,
      k197PrimeRun 32 1017043 0x22e0806060a080612060408040602061032120a060e061012080c16141012,
      k197PrimeRun 32 1017449 0x816020604140a120c06201c02060a140a1802180604063006020c3a020618,
      k197PrimeRun 8 1017923 0x24020c0a26061e, [⟨1018081, 1009, 2⟩],
      k197PrimeRun 32 1018091 0x81e18101e180c0618080a080a36141804080a14120618060a0618360e0c06,
      k197PrimeRun 32 1018643 0x60e0a080c0618040e0a060e2a040204120c08061e0412020c120604120206,
      k197PrimeRun 2 1018993 0x6]

private theorem check_1013000 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1019000 1013000
        1013021475732215931 events1013000 =
      true := by
  decide +kernel

private theorem floor_1013000 {x : ℝ} (hx : 1013000 ≤ x) (hy : x ≤ 1019000) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1013000 psi_ticks_1013000
      check_1013000 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1019000 :
    (1018920570651049725 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1019000 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1013000 (by decide)
      psi_ticks_1013000 check_1013000
  have ht :
    events1013000.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1013021475732215931 =
      1018920570651049725 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 439 proposed prime-power events for the signed walk. -/
private noncomputable def events1019000 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1019023 0x140a020c161404020c0a201008060604060e1c0c14042c0a1a1006020a1a0a,
      k197PrimeRun 32 1019449 0x12120c18060a020606040c02060618060a0816360e0c040216061808040e04,
      k197PrimeRun 32 1019827 0xc0e0a3c060e061804081602120a06060e0a0204061e2c18041a0c04080a0c,
      k197PrimeRun 32 1020269 0x2202120610240c140a061a100c0c1a2206140c0606060c0a120810081c0818,
      k197PrimeRun 32 1020751 0x608061818120406020a02040606021c12060e0c1c0606020c040218121606,
      k197PrimeRun 32 1021091 0xc0e10060804022202041802040602060c0a02060a1a121018021c02041e02,
      k197PrimeRun 32 1021441 0xc0a12120c0c0618080610120606240e180a020a18062c060a143604140610,
      k197PrimeRun 32 1021961 0x4020424260c280206061c080a08040c1a0408060a1e0c0c06141006260a02,
      k197PrimeRun 32 1022389 0x61018180c200a120c0606180e06041214122a0c06040204020a1812060e28,
      k197PrimeRun 32 1022849 0x4021c020612041a06041e1a0612040c1406041226040e1e04120c080a0c14,
      k197PrimeRun 32 1023277 0x2162c0a2a18060e060a14160c14062a06041202160608180c04020a020a0c,
      k197PrimeRun 32 1023731 0x2a12060c0c08300408040e0c1e0a1e0e0418020402460e060c060c34121202,
      k197PrimeRun 32 1024277 0x418061e1812020a02120c180c1e042c06060a0c080c1612020a060206061e,
      k197PrimeRun 23 1024703 0xa1806060804080a0c08120c120a1418101a1c080a08]

private theorem check_1019000 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1025000 1019000
        1018920570651049725 events1019000 =
      true := by
  decide +kernel

private theorem floor_1019000 {x : ℝ} (hx : 1019000 ≤ x) (hy : x ≤ 1025000) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1019000 psi_ticks_1019000
      check_1019000 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1025000 :
    (1024995105279471594 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1025000 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1019000 (by decide)
      psi_ticks_1019000 check_1019000
  have ht :
    events1019000.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1018920570651049725 =
      1024995105279471594 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 440 proposed prime-power events for the signed walk. -/
private noncomputable def events1025000 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1025009 0x40e06181602060606041208160606240804020a1206020c060c22080a080c,
      k197PrimeRun 32 1025383 0x16120206220e180a060c12020a20120a080618040614061210180204060e0a,
      k197PrimeRun 27 1025803 0x18040c08121c0c120204060248120a0c06020c06040e22140c04,
      [⟨1026169, 1013, 2⟩],
      k197PrimeRun 32 1026197 0x402040e101a280216080a0c0e06060a080c0c1c120e0624040216020a1202,
      k197PrimeRun 32 1026593 0x418020c0a2004021804020c0c1c06060e04120c081e0418181e0204060644,
      k197PrimeRun 32 1027051 0x2040c0c2006040812221a0a021e0c1014120c04080a08120a0e0a021e1e10,
      k197PrimeRun 32 1027493 0x10122628081e0c2a0c0406120204020c0c0a0e0a0608241e10061812021c1a,
      k197PrimeRun 32 1028011 0x20a08061e0a140c0a0806060a0228080c0c040606020a08120c0412060606,
      k197PrimeRun 32 1028333 0x1e061c061a040c0c020a36020c06101e1410020a0804301e0602221a120438,
      k197PrimeRun 32 1028893 0x810120c0e0c04260a080c0c0a060c1a0406420e0a0c02120c0c040c02240a,
      k197PrimeRun 32 1029337 0x82406041a10080a060806100e060604120c060806221802041416020a0804,
      k197PrimeRun 32 1029731 0x141602060c0a06020406021e06100e0a06081618021612020c0414240a0614,
      k197PrimeRun 11 1030121 0x62c0616060c14180420, [⟨1030301, 101, 3⟩],
      k197PrimeRun 32 1030307 0x61804080a0210141626040212240c1c060812122a0a020a0c062a0804082a,
      k197PrimeRun 16 1030801 0x61e0602100e1e100614100806060a]

private theorem check_1025000 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1031000 1025000
        1024995105279471594 events1025000 =
      true := by
  decide +kernel

private theorem floor_1025000 {x : ℝ} (hx : 1025000 ≤ x) (hy : x ≤ 1031000) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1025000 psi_ticks_1025000
      check_1025000 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1031000 :
    (1031069911043519117 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1031000 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1025000 (by decide)
      psi_ticks_1025000 check_1025000
  have ht :
    events1025000.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1024995105279471594 =
      1031069911043519117 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 431 proposed prime-power events for the signed walk. -/
private noncomputable def events1031000 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1031003 0x60402100e10080a020c2a0a180e0a080a020c242a1c14041202241804062c,
      k197PrimeRun 32 1031507 0x2808123a0c2a200612043002060c0a020c0a1e082404060e10200c10020a0e,
      k197PrimeRun 32 1032049 0x6180406180e0c0a060e041802060c0a0c080c1c1a0c0a1202281418240412,
      k197PrimeRun 32 1032509 0x1c02040602061e04061e0c0c0c060c08040e041e061a040606120c1e0e1002,
      k197PrimeRun 32 1032887 0x2180406060810023022080a200c1c140a060204140406140628020a062a0e,
      k197PrimeRun 32 1033343 0x80c04021e1c0222081204140a080604140606060a0e04021c06060c060e06,
      k197PrimeRun 32 1033693 0xe060604141804121e02280212061024183c18020c16060804060612080a30,
      k197PrimeRun 32 1034207 0x60a0e12240a0c020a0210121820061602040e1006081c1e020a02040c020c,
      k197PrimeRun 32 1034599 0xe04061806020a26180c040204080c04061212080c042402163006020c1612,
      k197PrimeRun 32 1035019 0x21002160e04061404121202120a0c180e060a061e0e06041820181e101218,
      k197PrimeRun 32 1035473 0xe060420181828260a1202120a1a300a080406120608120a08100e061c1406,
      k197PrimeRun 32 1035977 0x804080c0a0614040608040212060a1e140a18080408101404021c0c180218,
      k197PrimeRun 32 1036349 0x6120a02060412300c02060c120c0622121806120e06160c30141602040c02,
      k197PrimeRun 15 1036799 0x20c16060816081e06041416021e]

private theorem check_1031000 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1037000 1031000
        1031069911043519117 events1031000 =
      true := by
  decide +kernel

private theorem floor_1031000 {x : ℝ} (hx : 1031000 ≤ x) (hy : x ≤ 1037000) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1031000 psi_ticks_1031000
      check_1031000 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1037000 :
    (1037038833876325889 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1037000 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1031000 (by decide)
      psi_ticks_1031000 check_1031000
  have ht :
    events1031000.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1031069911043519117 =
      1037038833876325889 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 282 proposed prime-power events for the signed walk. -/
private noncomputable def events1037000 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1037041 0x80a081806041a0a36080a020a0e0604140c0c10144606080622020616060c,
      k197PrimeRun 32 1037503 0x6100c0c0e0a0e06101a0c120a18080606063a020414041a10121a04061422,
      k197PrimeRun 30 1037983 0x80a0804260604060218100206040c1e0e10082a041a04020c0a021012,
      [⟨1038361, 1019, 2⟩],
      k197PrimeRun 32 1038383 0x6281a04060e1002121c060806040210020a1a180a0614060a180e1c0c1208,
      k197PrimeRun 32 1038811 0xe120a1e142a12100e0c10021c0c02180402040c0e06300c0418203006040c,
      k197PrimeRun 32 1039327 0xe06120a14061e340e0a06141804320a061404200408062202062224020610,
      k197PrimeRun 32 1039891 0x8100c0206100602060c16060c080412020a0206160816141e060c0a140406,
      k197PrimeRun 32 1040311 0x61602100e2e0c02061620100210200a120e0622021c080414060a120e0c10,
      k197PrimeRun 27 1040779 0x120806243408160804080a1e080a080c04180606080604060e04]

private theorem check_1037000 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-268000000000000) 1041118 1037000
        1037038833876325889 events1037000 =
      true := by
  decide +kernel

private theorem floor_1037000 {x : ℝ} (hx : 1037000 ≤ x) (hy : x ≤ 1041118) :
    -268 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1037000 psi_ticks_1037000
      check_1037000 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The exit prefix for the batch following compressed cell 145. -/
public theorem psi_ticks_1041118 :
    (1040938690913544724 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1041118 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1037000 (by decide)
      psi_ticks_1037000 check_1037000
  have ht :
    events1037000.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1037038833876325889 =
      1040938690913544724 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev lower bound on all squared cutoffs of compressed cell 145. -/
public theorem psi_k197_cell145 {x : ℝ} (hl : 1007866 ≤ x) (hu : x ≤ 1041118) :
    -268 ≤ Chebyshev.psi x - x := by
  by_cases h1013000 : x ≤ 1013000
  · exact floor_1007866 hl h1013000
  by_cases h1019000 : x ≤ 1019000
  · exact floor_1013000 (le_of_not_ge h1013000) h1019000
  by_cases h1025000 : x ≤ 1025000
  · exact floor_1019000 (le_of_not_ge h1019000) h1025000
  by_cases h1031000 : x ≤ 1031000
  · exact floor_1025000 (le_of_not_ge h1025000) h1031000
  by_cases h1037000 : x ≤ 1037000
  · exact floor_1031000 (le_of_not_ge h1031000) h1037000
  exact floor_1037000 (le_of_not_ge h1037000) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
