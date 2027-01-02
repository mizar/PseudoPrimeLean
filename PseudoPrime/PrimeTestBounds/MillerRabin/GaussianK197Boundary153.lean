/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary152
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 153 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 19 proposed prime-power events for the signed walk. -/
private noncomputable def events1163641 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 19 1163651 0x60c0a1e08180610120204020c0a12080a02]

private theorem check_1163641 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1163861 1163641
        1163840898845280702 events1163641 =
      true := by
  decide +kernel

private theorem psi_ticks_1163861 :
    (1164106274660113982 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1163861 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1163641 (by decide)
      psi_ticks_1163641 check_1163641
  have ht :
    events1163641.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1163840898845280702 =
      1164106274660113982 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 373 proposed prime-power events for the signed walk. -/
private noncomputable def events1163861 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1163873 0x2a1814242220040e04060c0206480a0e0604180e1c08040c06021618200c06,
      k197PrimeRun 32 1164413 0x804082a122a120c120c06060a08060402100e180c0a080612121606020c06,
      k197PrimeRun 32 1164817 0x804020424080c061216020a0c06020c2404060c0c0e0c04261e0a060c0c0c,
      k197PrimeRun 32 1165207 0xa02060a1418183c043002122812061a160212100204082e02160632060604,
      k197PrimeRun 32 1165751 0x60804061a100e061c0228020606040c020a060e100c0c0c060804140a0c1a,
      k197PrimeRun 32 1166131 0xa02040e100204140a0e041a0c1c020a080a181e060c18320a08063c06060a,
      k197PrimeRun 32 1166597 0x2802181210061202182a04080a060614061606200c060a1a0a0e1816080606,
      k197PrimeRun 32 1167059 0x842041406160c12200a02120c0a0e040c1a0a08100602101a0a0e04380612,
      k197PrimeRun 32 1167559 0x1410060602060a020a0c08120a20160204020408160806100e0a0e0c060a0c,
      k197PrimeRun 32 1167899 0x2404060c020a0812280c0204020a2c040e12122832040818061c141012060e,
      k197PrimeRun 32 1168399 0xc060a020a140a120806061e0a1236020a060242100e1608060a0e0c280804,
      k197PrimeRun 21 1168877 0x632161e02040606020c0a120c18020408161202]

private theorem check_1163861 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1169141 1163861
        1164106274660113982 events1163861 =
      true := by
  decide +kernel

private theorem floor_1163861 {x : ℝ} (hx : 1163861 ≤ x) (hy : x ≤ 1169141) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1163861 psi_ticks_1163861
      check_1163861 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1169141 :
    (1169316911603721637 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1169141 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1163861 (by decide)
      psi_ticks_1163861 check_1163861
  have ht :
    events1163861.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1164106274660113982 =
      1169316911603721637 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 387 proposed prime-power events for the signed walk. -/
private noncomputable def events1169141 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1169149 0x182a08160e0414041e02060a12020c1006060e041e0c0c0804083a08060616,
      k197PrimeRun 32 1169591 0x12080408044406041e14062e12080c1606020c061c1a040608160e06180a02,
      k197PrimeRun 32 1170061 0xa1a0a080628180c0c140c062206141218060a14061c0204020c0a02121606,
      k197PrimeRun 32 1170511 0x4140c0a081006021c180608040218040c060c082208060a02120a0c120606,
      k197PrimeRun 32 1170863 0x3218122208060a020a1806020a380a06060224040804120602340818062a24,
      k197PrimeRun 32 1171399 0xe0a020a0c060c181a161e0818040e120a0c120804140606280e0c04140616,
      k197PrimeRun 32 1171847 0x26060c04181a1c2024041a0c0610120204020c0a080a020a020a1a04063614,
      k197PrimeRun 32 1172329 0x241a04020a0804024e061e040204021c060618060e040e0c06040608101a16,
      k197PrimeRun 32 1172777 0x80a080a061e06142a101e0c080c1602040e060408120a1a220e0c04060e06,
      k197PrimeRun 32 1173223 0x6224e0e18040204021c020a02120a1e1218061a06041818062a1202161410,
      k197PrimeRun 32 1173779 0x121608162a06020c0618120406260412020c06041422021c0c0c0210081008,
      k197PrimeRun 32 1174213 0x120c16120c0c080a020a08060c0a12180c1a1602060c0c061c06080c0a0612,
      k197PrimeRun 3 1174603 0x810]

private theorem check_1169141 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1174641 1169141
        1169316911603721637 events1169141 =
      true := by
  decide +kernel

private theorem floor_1169141 {x : ℝ} (hx : 1169141 ≤ x) (hy : x ≤ 1174641) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1169141 psi_ticks_1169141
      check_1169141 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1174641 :
    (1174724893821128075 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1174641 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1169141 (by decide)
      psi_ticks_1169141 check_1169141
  have ht :
    events1169141.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1169316911603721637 =
      1174724893821128075 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 413 proposed prime-power events for the signed walk. -/
private noncomputable def events1174641 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1174669 0x200a08121e0412021e061006080420121c080a020c0604140c060c16060804,
      k197PrimeRun 32 1175077 0x8280c0c0e040c1e140402041202101202361e0a0806181c12180614100816,
      k197PrimeRun 32 1175579 0x60e0c1c0c1e08100c020606040c0216180e06060618040612081804061a0c,
      k197PrimeRun 32 1175963 0x6060e0a06081e1e102610021e040e0a1a0a0608180616140a020622080c06,
      k197PrimeRun 32 1176407 0x2a100e0406080c1e1804081c0218060a1806020a061a1804080c2e0e100c0e,
      k197PrimeRun 32 1176871 0x4060e040c06140a0c020406121a0a060e061e0a080a1a220204061a0c120a,
      k197PrimeRun 32 1177277 0x6060e100e100e10020604261606020c1006080a081606060e061c0c38280e,
      k197PrimeRun 32 1177733 0x120a080a0c0e120a120206100e060a26100c021218040e102a20060c0a0206,
      k197PrimeRun 32 1178161 0x80c040c2604120e1e18100602061032180406180206040e06060408100606,
      k197PrimeRun 32 1178591 0x4060e0c060c0c0a24080a1806240e0a1802060406020a140a12080a020c12,
      k197PrimeRun 32 1178971 0x42a060206040218040206120406021c140a0e06160216123e1c08120c0406,
      k197PrimeRun 32 1179389 0x606082a040e160612381c0804260a060c02100204141c0818280602060a0e,
      k197PrimeRun 29 1179863 0x80c04060c06060e100e0c0408060412020a02040c0e121606120e06]

private theorem check_1174641 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1180141 1174641
        1174724893821128075 events1174641 =
      true := by
  decide +kernel

private theorem floor_1174641 {x : ℝ} (hx : 1174641 ≤ x) (hy : x ≤ 1180141) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1174641 psi_ticks_1174641
      check_1174641 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1180141 :
    (1180498165609679128 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1180141 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1174641 (by decide)
      psi_ticks_1174641 check_1174641
  have ht :
    events1174641.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1174724893821128075 =
      1180498165609679128 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 401 proposed prime-power events for the signed walk. -/
private noncomputable def events1180141 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1180159 0x6280e1c020a120c0e101e14040e0c060a080412260a181a0604020412300c,
      k197PrimeRun 32 1180643 0x4060e06120a0204060e040e0604021c0804081c0e180604020c10021e040e,
      k197PrimeRun 32 1180979 0x18064e080a02100c0c02041a1c06060e0c12040c26062404020c1006140a08,
      k197PrimeRun 11 1181443 0x20c16080c061c020a12, [⟨1181569, 1087, 2⟩],
      k197PrimeRun 32 1181573 0x40c14060c0624040c0e040c02283e040204081c0206160212220e10061e08,
      k197PrimeRun 32 1182031 0x8100c020a02060a080a060e1e0604020a2a02040204182a360e0a0c301e0c,
      k197PrimeRun 32 1182491 0x1c0210080414161e1a04060e04061202220606020a021230120c2208120c12,
      k197PrimeRun 32 1182953 0xc043602060406141c020a0212120402060a1202120a0e16180204180e160e,
      k197PrimeRun 32 1183381 0x120a020a060e0604060e0c0a4a060a12080a14040636061404180c020c040c,
      k197PrimeRun 32 1183811 0x220216060e06041a0a0204080a0c240806040c0c080a080406142422061802,
      k197PrimeRun 32 1184219 0x24020a020a1412060a020a020618060a020c160806060a120c0e0408161a18,
      k197PrimeRun 32 1184609 0xe0c06360414061c020a0e0604140a0c0e1c02280618080a080a300c080a2c,
      k197PrimeRun 32 1185109 0x12081c0c0e04180618240e06060a061206080a0606080c06283c0230040e04,
      k197PrimeRun 5 1185589 0xe06100c]

private theorem check_1180141 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1185641 1180141
        1180498165609679128 events1180141 =
      true := by
  decide +kernel

private theorem floor_1180141 {x : ℝ} (hx : 1180141 ≤ x) (hy : x ≤ 1185641) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1180141 psi_ticks_1180141
      check_1180141 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1185641 :
    (1186098542658253622 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1185641 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1180141 (by decide)
      psi_ticks_1180141 check_1180141
  have ht :
    events1180141.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1180498165609679128 =
      1186098542658253622 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 402 proposed prime-power events for the signed walk. -/
private noncomputable def events1185641 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1185643 0x4121a1602160e04060c0c08180406140604261c0e0406080606060a020c04,
      k197PrimeRun 32 1186033 0x1c30021c08061816020c101e200a120e240c16140604060c140c0406060210,
      k197PrimeRun 32 1186519 0xe0616080a1a06342006041802041214120a0228020414101a0a1808102016,
      k197PrimeRun 32 1187047 0x60218040e0606040c02120406021608121606061a0c160812180604122604,
      k197PrimeRun 32 1187429 0x60c021002280c0812060a06020a021e120a062414060a0c1e02120a081218,
      k197PrimeRun 32 1187863 0x6041a120a0210024c020c0a0804080c0a0602060c22060206160e0a0e0604,
      k197PrimeRun 32 1188247 0x81012060c0e0616020418021014222c04140c1002062e0e04020a0806040c,
      k197PrimeRun 32 1188667 0x60c101e0204180c0e040c0e041a0a060e122a060a02341206200406200a0c,
      k197PrimeRun 32 1189151 0x60418020a0e46020a0210240e101a1606060e0c1806280c06140412080408,
      k197PrimeRun 32 1189621 0xc20220e0c0604060c081c0c0810060c1a0402062208061e16020c04020406,
      k197PrimeRun 17 1190023 0x10020c0c2418120a063e0a0216060c06, [⟨1190281, 1091, 2⟩],
      k197PrimeRun 32 1190291 0xa060e0412021c1808061614040e2814040210020c040614120c24160c2414,
      k197PrimeRun 32 1190773 0xc0a020406080a02101e0c06021c1e020412060c0c0218160e060a0c021210]

private theorem check_1185641 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1191141 1185641
        1186098542658253622 events1185641 =
      true := by
  decide +kernel

private theorem floor_1185641 {x : ℝ} (hx : 1185641 ≤ x) (hy : x ≤ 1191141) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1185641 psi_ticks_1185641
      check_1185641 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1191141 :
    (1191714770414609745 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1191141 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1185641 (by decide)
      psi_ticks_1185641 check_1185641
  have ht :
    events1185641.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1186098542658253622 =
      1191714770414609745 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 391 proposed prime-power events for the signed walk. -/
private noncomputable def events1191141 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1191149 0xa18060804080c0a1e1218120816241406061c0c080a061e1a0c0a0804180e,
      k197PrimeRun 32 1191613 0x1e0c0e160c061a06040e18340e0c0c100c0c020616080408100c0c0c180618,
      k197PrimeRun 32 1192073 0x4060812160c080a020a380408060c1e0406020c04020a12020a0e120a0218,
      k197PrimeRun 32 1192453 0x6060806041a060a060806061e1c200412140616300e0a080a020a20220e10,
      k197PrimeRun 32 1192927 0x60c161a04200612040204181a0a0c0c1208040c1a180a06140a2a02100e0a,
      k197PrimeRun 32 1193399 0x40612020408120406080a140a2408061e060a14180a02040e0a0e100c021e,
      k197PrimeRun 32 1193783 0xa1e0206280204362c0c060a08041a04120810081c02161202120a02040c26,
      k197PrimeRun 26 1194253 0x1e080c1c06061404181e0e0604120e1804061e020c12121810,
      [⟨1194649, 1093, 2⟩],
      k197PrimeRun 32 1194659 0xa1812080a02240610020a0606140a1a1204021c060606120204141c080408,
      k197PrimeRun 32 1195037 0x42a0c06060e041e08221a460e1e0a06080618041202100c0e04021e181c02,
      k197PrimeRun 32 1195549 0xc0c2a0a080c0a062a0c1a04061e0c080a12020c060a0c020604501006060c,
      k197PrimeRun 32 1196029 0x120228120c0228020a12060e16060c02240408120a0e2412041e020a121a04,
      k197PrimeRun 12 1196501 0x1806060436021002060408]

private theorem check_1191141 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1196641 1191141
        1191714770414609745 events1191141 =
      true := by
  decide +kernel

private theorem floor_1191141 {x : ℝ} (hx : 1191141 ≤ x) (hy : x ≤ 1196641) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1191141 psi_ticks_1191141
      check_1191141 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1196641 :
    (1197178922901416333 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1196641 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1191141 (by decide)
      psi_ticks_1191141 check_1191141
  have ht :
    events1191141.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1191714770414609745 =
      1197178922901416333 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 209 proposed prime-power events for the signed walk. -/
private noncomputable def events1196641 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1196653 0x6081204080c04020c28140c101412040602040e061804242a020a020a181e,
      k197PrimeRun 32 1197103 0x101218021216080604020a1e12080408060612120a0c020406060e2e080604,
      k197PrimeRun 32 1197473 0x101a1206060c0610061434020616201008041e0c30120c021018062c121e06,
      k197PrimeRun 32 1198033 0x40222021216120606021c020c120c100c021e06120a14160804060c020c04,
      k197PrimeRun 32 1198411 0x1a0a0608041e08122a181c140a080a08160c02182e0e0a021e0c12040e0610,
      k197PrimeRun 32 1198927 0x61c0c06020c06161434360e06101e0608061c02040e16082802060c061816,
      k197PrimeRun 17 1199437 0x2040e10061e0c02100e0a06020c0604]

private theorem check_1196641 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000) 1199607 1196641
        1197178922901416333 events1196641 =
      true := by
  decide +kernel

private theorem floor_1196641 {x : ℝ} (hx : 1196641 ≤ x) (hy : x ≤ 1199607) :
    -1 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1196641 psi_ticks_1196641
      check_1196641 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 153. -/
public theorem psi_ticks_1199607 :
    (1200104140877214415 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1199607 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1196641 (by decide)
      psi_ticks_1196641 check_1196641
  have ht :
    events1196641.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1197178922901416333 =
      1200104140877214415 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 153. -/
public theorem psi_gaussian_part153_0 {x : ℝ} (hl : 1163861 ≤ x) (hu : x ≤ 1199607) :
    -1 ≤ Chebyshev.psi x - x := by
  by_cases h1169141 : x ≤ 1169141
  · exact floor_1163861 hl h1169141
  by_cases h1174641 : x ≤ 1174641
  · exact floor_1169141 (le_of_not_ge h1169141) h1174641
  by_cases h1180141 : x ≤ 1180141
  · exact floor_1174641 (le_of_not_ge h1174641) h1180141
  by_cases h1185641 : x ≤ 1185641
  · exact floor_1180141 (le_of_not_ge h1180141) h1185641
  by_cases h1191141 : x ≤ 1191141
  · exact floor_1185641 (le_of_not_ge h1185641) h1191141
  by_cases h1196641 : x ≤ 1196641
  · exact floor_1191141 (le_of_not_ge h1191141) h1196641
  exact floor_1196641 (le_of_not_ge h1196641) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
