/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary146
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cells 147 and 148 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 14 proposed prime-power events for the signed walk. -/
private noncomputable def events1058398 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 14 1058419 0x40218120624040e0a12121404]

private theorem check_1058398 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-800000000000000) 1058617 1058398
        1058026722301870374 events1058398 =
      true := by
  decide +kernel

private theorem psi_ticks_1058617 :
    (1058220935540013940 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1058617 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1058398 (by decide)
      psi_ticks_1058398 check_1058398
  have ht :
    events1058398.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1058026722301870374 =
      1058220935540013940 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 375 proposed prime-power events for the signed walk. -/
private noncomputable def events1058617 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1058627 0x60210201e1e1e16120c02040c0c06060e040210080c120a06060806040e0c,
      k197PrimeRun 32 1059017 0xe064006140a0e0616080402061e04080c100c0818060c101a040606021e0c,
      k197PrimeRun 32 1059437 0x120e0a0e0a24120c08060a140a02040e0c180a180e1c0e0a1e0608180c1c02,
      k197PrimeRun 32 1059893 0x616080a2012040c080610060e0a1a120a1a061e0a080412020a440406081e,
      k197PrimeRun 32 1060351 0x16081002220e341808100204260a061a060c060a0c0e06120a020c060c0406,
      k197PrimeRun 32 1060777 0xe0a08060c0a1826121606020c0c0a060e120c1828020a120e0c3610065004,
      k197PrimeRun 32 1061317 0x80c0a080a0c1a04120606080c06120408220e041a1e0c1c060e100e0a1e06,
      k197PrimeRun 32 1061759 0x1e0a0230061c300e222a120c08180a2a06020606100c02121218180406020c,
      k197PrimeRun 32 1062311 0x1e040c02301806040e0a021c2a0224060a1a0a0e1c1a1012021c0c060c0620,
      k197PrimeRun 11 1062847 0x2101202041a04060216, [⟨1062961, 1031, 2⟩],
      k197PrimeRun 32 1062977 0x2121c20101e1e0216060c08040c1202061c0e16080c1804060e0a080c0a02,
      k197PrimeRun 32 1063409 0xe0a080a080c10200c0c0a0806040c240806060c06161206060806040c0e12,
      k197PrimeRun 11 1063781 0x6120216020a06080a20]

private theorem check_1058617 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-640000000000000) 1063898 1058617
        1058220935540013940 events1058617 =
      true := by
  decide +kernel

private theorem floor_1058617 {x : ℝ} (hx : 1058617 ≤ x) (hy : x ≤ 1063898) :
    -640 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1058617 psi_ticks_1058617
      check_1058617 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1063898 :
    (1063417106164578671 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1063898 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1058617 (by decide)
      psi_ticks_1058617 check_1058617
  have ht :
    events1058617.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1058220935540013940 =
      1063417106164578671 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 395 proposed prime-power events for the signed walk. -/
private noncomputable def events1063898 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1063903 0x1e0c06060e2a04060c021206160e1e120a1e0c120c0e04020402220602060a,
      k197PrimeRun 32 1064317 0x606200a080a021018240626100c020c1e0402042414041806121202060c04,
      k197PrimeRun 32 1064753 0x402161202100e0c060412020402160c1404020a020606102606360c120c12,
      k197PrimeRun 32 1065173 0x60a180e1c08180c1c02040c08180a2418122c040c0c0606180608062e0824,
      k197PrimeRun 32 1065689 0x6162c040e121e1606180804240206062404080a08040812040e0a1e180c08,
      k197PrimeRun 32 1066141 0x60816080606400e0a0c020a140c180406060806100e040c0e10060e3a0210,
      k197PrimeRun 32 1066577 0x60e0a0c0602062a1204140610080c1e06160c140418081c0612120816022a,
      k197PrimeRun 5 1067047 0xe06060a, [⟨1067089, 1033, 2⟩],
      k197PrimeRun 32 1067137 0xa060e1c0c0602120408121e18040c0c08041202221e18120e04180c080c0a,
      k197PrimeRun 32 1067569 0x240c120c060a0e1c020c0622080c0a060c02061e04060e12100e120a0e0418,
      k197PrimeRun 32 1067999 0x18060604180e060c04240c020402040608100e0c2a12120604021216181214,
      k197PrimeRun 32 1068409 0x608181204061e020604020402182e020a08160c122a1202060a0c0816021c,
      k197PrimeRun 32 1068857 0x12062c04020a08060a0c1e0c021c0c2408040818060c3018040c0c020a060e,
      k197PrimeRun 5 1069303 0x100e2a04]

private theorem check_1063898 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-640000000000000) 1069398 1063898
        1063417106164578671 events1063898 =
      true := by
  decide +kernel

private theorem floor_1063898 {x : ℝ} (hx : 1063898 ≤ x) (hy : x ≤ 1069398) :
    -640 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1063898 psi_ticks_1063898
      check_1063898 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1069398 :
    (1068892773409947916 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1069398 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1063898 (by decide)
      psi_ticks_1063898 check_1063898
  have ht :
    events1063898.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1063417106164578671 =
      1068892773409947916 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 368 proposed prime-power events for the signed walk. -/
private noncomputable def events1069398 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1069421 0xa0e1e0406141c0816060606080604020a0806041a0a06022404080a0c0206,
      k197PrimeRun 32 1069777 0x6081216122606061218060c0a0216080616021002040602340e1e0408041e,
      k197PrimeRun 32 1070207 0xa060e0c04061412160206060616140c0a060210060812041e08060a020a0e,
      k197PrimeRun 32 1070557 0x608061824062208060c161a04120810180e0c100840060216262a0a020604,
      k197PrimeRun 32 1071121 0x804140c061602040e0a080418021c0e100c080402041a040c1806020a080a,
      k197PrimeRun 32 1071457 0x4081c0e1014040e100e0c120424140c0a021002280c1202061608042a0816,
      k197PrimeRun 32 1071919 0x604200a06080604180c1a46020a060e0c18060a0e041a401e120c02220612,
      k197PrimeRun 32 1072447 0x604020c1222080a06060602060c0a081e1e16361404060e4606142e0c020a,
      k197PrimeRun 32 1072957 0x21e0a0e1210140412080408121e0604020a0e040e0a0c0810360206160804,
      k197PrimeRun 32 1073381 0x100c02102c0c040218240414180406060e0a1a100c02101e0e061e0c060a02,
      k197PrimeRun 32 1073837 0x20a1206021c38220c0804021804080406141216121e021e0a021c020a0c14,
      k197PrimeRun 16 1074299 0xc021c080c1c06260a02060a120e1e]

private theorem check_1069398 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-640000000000000) 1074526 1069398
        1068892773409947916 events1069398 =
      true := by
  decide +kernel

private theorem floor_1069398 {x : ℝ} (hx : 1069398 ≤ x) (hy : x ≤ 1074526) :
    -640 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1069398 psi_ticks_1069398
      check_1069398 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1074526 :
    (1074002425621135368 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1074526 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1069398 (by decide)
      psi_ticks_1069398 check_1069398
  have ht :
    events1069398.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1068892773409947916 =
      1074002425621135368 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1074526 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1074526 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-571000000000000) 1074527 1074526
        1074002425621135368 events1074526 =
      true := by
  decide +kernel

private theorem floor_1074526 {x : ℝ} (hx : 1074526 ≤ x) (hy : x ≤ 1074527) :
    -571 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1074526 psi_ticks_1074526
      check_1074526 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1074527 :
    (1074002425621135368 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1074527 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1074526 (by decide)
      psi_ticks_1074526 check_1074526
  have ht :
    events1074526.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1074002425621135368 =
      1074002425621135368 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 26 proposed prime-power events for the signed walk. -/
private noncomputable def events1074527 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 26 1074533 0x6061a04080646020a20060402060a080a180602180a1a161a]

private theorem check_1074527 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-571000000000000) 1074898 1074527
        1074002425621135368 events1074527 =
      true := by
  decide +kernel

private theorem floor_1074527 {x : ℝ} (hx : 1074527 ≤ x) (hy : x ≤ 1074898) :
    -571 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1074527 psi_ticks_1074527
      check_1074527 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1074898 :
    (1074363502327879137 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1074898 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1074527 (by decide)
      psi_ticks_1074527 check_1074527
  have ht :
    events1074527.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1074002425621135368 =
      1074363502327879137 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 61 proposed prime-power events for the signed walk. -/
private noncomputable def events1074898 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1074901 0xe0a060206040c06081e0a020c06042a06080610020c040216140604020a06,
      k197PrimeRun 29 1075231 0x1018060c0c08060414060a0c0804140c0622060c02220e0a14120406]

private theorem check_1074898 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-571000000000000) 1075592 1074898
        1074363502327879137 events1074898 =
      true := by
  decide +kernel

private theorem floor_1074898 {x : ℝ} (hx : 1074898 ≤ x) (hy : x ≤ 1075592) :
    -571 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1074898 psi_ticks_1074898
      check_1074898 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1075592 :
    (1075210672159243450 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1075592 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1074898 (by decide)
      psi_ticks_1074898 check_1074898
  have ht :
    events1074898.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1074363502327879137 =
      1075210672159243450 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 22 proposed prime-power events for the signed walk. -/
private noncomputable def events1075592 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 22 1075601 0x1410020a021c02180406020a0806040c0206160212]

private theorem check_1075592 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-800000000000000) 1075811 1075592
        1075210672159243450 events1075592 =
      true := by
  decide +kernel

private theorem psi_ticks_1075811 :
    (1075516218605282500 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1075811 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1075592 (by decide)
      psi_ticks_1075592 check_1075592
  have ht :
    events1075592.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1075210672159243450 =
      1075516218605282500 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 328 proposed prime-power events for the signed walk. -/
private noncomputable def events1075811 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1075843 0x101a180a0c1404180608060a02041e080606060c0a0c06081e10300c26060a,
      k197PrimeRun 32 1076281 0xa240e060c1606181806260606040218040c0e040e0c100212160618061416,
      k197PrimeRun 32 1076731 0x6120c0c1212101a16140c1806241c20040e0a0e0a08121006082802040e16,
      k197PrimeRun 32 1077233 0xa0c020c0a060e0420220824160206221e0c081c08101a12060a1a0a020a38,
      k197PrimeRun 32 1077751 0x6021810021c260c04080a080414061c1a0402121e04120e040216061e020a,
      k197PrimeRun 32 1078163 0x60c080a08100e361e161e1212360602060a060e0402220254061614100e06,
      k197PrimeRun 32 1078733 0x60604080a06140c0a02100c0e1008060a08280614040818040612021e1206,
      k197PrimeRun 31 1079101 0x61e020a08160e12100e0a02120a0c060e06161212060e18101406181006,
      [⟨1079521, 1039, 2⟩],
      k197PrimeRun 32 1079527 0x20a1e080c060c120a0c0c0e04021824061e0a0212040e04080c10181e0804,
      k197PrimeRun 32 1079933 0xa02060408160606121a1e06121606020606040e0a060e16080c04060e0618,
      k197PrimeRun 8 1080301 0x1e06060c120406]

private theorem check_1075811 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-575000000000000) 1080398 1075811
        1075516218605282500 events1075811 =
      true := by
  decide +kernel

private theorem floor_1075811 {x : ℝ} (hx : 1075811 ≤ x) (hy : x ≤ 1080398) :
    -575 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1075811 psi_ticks_1075811
      check_1075811 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1080398 :
    (1080065455463491098 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1080398 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1075811 (by decide)
      psi_ticks_1075811 check_1075811
  have ht :
    events1075811.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1075516218605282500 =
      1080065455463491098 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 393 proposed prime-power events for the signed walk. -/
private noncomputable def events1080398 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1080413 0x606040e06040608241e04120c0222181e02040e10200a02100c020a060e06,
      k197PrimeRun 32 1080811 0x380a0e06060402160212120a0e0a2c0a021c02120a0606022a060406120606,
      k197PrimeRun 32 1081229 0xa0c0602161406302a1c0c18240c0c0e22080a0e0618040c0c021e04060602,
      k197PrimeRun 32 1081711 0x604062414040624022802120c060a20061e0a1404080406080610080a020a,
      k197PrimeRun 32 1082129 0x204241814040e1e0c04020408121e042c1e0a02160c080c060a080406020c,
      k197PrimeRun 32 1082573 0x16061808060412023a140a501810120e06060a0812160c12081206040c0206,
      k197PrimeRun 32 1083073 0x60c16120e0604120c12020604060c02041e0c1e1202181020060618040204,
      k197PrimeRun 32 1083451 0x20c120a14040806061210240806160806121e2e020a120c0c121814180a0c,
      k197PrimeRun 32 1083923 0x1e060a18140408041e0e061c0228140a0e1e0a06080c100818121222020612,
      k197PrimeRun 32 1084423 0x120610060e0a180c0e1804080c0c0a0608041e1a0604320a0606020a081606,
      k197PrimeRun 32 1084823 0x2830181214060a02040612020a300618060608060a062006040c24140c1e06,
      k197PrimeRun 32 1085317 0x1608040e10122006040e0618061018241e0c240e100c020a0c12141002180a,
      k197PrimeRun 9 1085809 0xa080604061e0e04]

private theorem check_1080398 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-575000000000000) 1085898 1080398
        1080065455463491098 events1080398 =
      true := by
  decide +kernel

private theorem floor_1080398 {x : ℝ} (hx : 1080398 ≤ x) (hy : x ≤ 1085898) :
    -575 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1080398 psi_ticks_1080398
      check_1080398 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1085898 :
    (1085526320600929971 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1085898 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1080398 (by decide)
      psi_ticks_1080398 check_1080398
  have ht :
    events1080398.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1080065455463491098 =
      1085526320600929971 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 266 proposed prime-power events for the signed walk. -/
private noncomputable def events1085898 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1085911 0x180602160e040206042c0406020c120c0a060e10020a02101a102a120e1816,
      k197PrimeRun 32 1086343 0xe121c0e0c1e0604120804141c021c060c02101808120a141602100c080604,
      k197PrimeRun 32 1086769 0x140c0a080a480c120c08121e2208120a0234060804060c080c12042a081216,
      k197PrimeRun 32 1087301 0xc0c1e08060a061a0a1e021c080a18021e04180602120a0e120a0216082808,
      k197PrimeRun 32 1087747 0x1e04080a080a0e0c0424060806041a1e0406180c12020c0c060c0a02061c06,
      k197PrimeRun 32 1088159 0x180a1a06040e1e12041202040c0c06060e0402103e101406100c0204183002,
      k197PrimeRun 32 1088611 0x60a12020414100e340c08041418061008041a100e0610020c100210020406,
      k197PrimeRun 32 1089017 0x606100c0602041e0614040e182e0e28140c040614061e1c1406040c2c120c,
      k197PrimeRun 10 1089523 0x180210081812300c1c]

private theorem check_1085898 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-575000000000000) 1089705 1085898
        1085526320600929971 events1085898 =
      true := by
  decide +kernel

private theorem floor_1085898 {x : ℝ} (hx : 1085898 ≤ x) (hy : x ≤ 1089705) :
    -575 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1085898 psi_ticks_1085898
      check_1085898 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1089705 :
    (1089223625807961696 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1089705 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1085898 (by decide)
      psi_ticks_1085898 check_1085898
  have ht :
    events1085898.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1085526320600929971 =
      1089223625807961696 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1089705 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1089705 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-575000000000000) 1089706 1089705
        1089223625807961696 events1089705 =
      true := by
  decide +kernel

private theorem floor_1089705 {x : ℝ} (hx : 1089705 ≤ x) (hy : x ≤ 1089706) :
    -575 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1089705 psi_ticks_1089705
      check_1089705 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1089706 :
    (1089223625807961696 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1089706 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1089705 (by decide)
      psi_ticks_1089705 check_1089705
  have ht :
    events1089705.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1089223625807961696 =
      1089223625807961696 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 66 proposed prime-power events for the signed walk. -/
private noncomputable def events1089706 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1089709 0x18040216080c100216021c02420406080a240612021602280e162a06242c04,
      k197PrimeRun 32 1090249 0x240406020c10360e10080c18221a0a0c020a0222020c06100608281e1e0612,
      k197PrimeRun 2 1090759 0xa]

private theorem check_1089706 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-669000000000000) 1090777 1089706
        1089223625807961696 events1089706 =
      true := by
  decide +kernel

private theorem floor_1089706 {x : ℝ} (hx : 1089706 ≤ x) (hy : x ≤ 1090777) :
    -669 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1089706 psi_ticks_1089706
      check_1089706 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1090777 :
    (1090141153658066011 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1090777 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1089706 (by decide)
      psi_ticks_1089706 check_1089706
  have ht :
    events1089706.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1089223625807961696 =
      1090141153658066011 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1090777 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1090777 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-654000000000000) 1090778 1090777
        1090141153658066011 events1090777 =
      true := by
  decide +kernel

private theorem floor_1090777 {x : ℝ} (hx : 1090777 ≤ x) (hy : x ≤ 1090778) :
    -654 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1090777 psi_ticks_1090777
      check_1090777 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1090778 :
    (1090141153658066011 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1090778 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1090777 (by decide)
      psi_ticks_1090777 check_1090777
  have ht :
    events1090777.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1090141153658066011 =
      1090141153658066011 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 59 proposed prime-power events for the signed walk. -/
private noncomputable def events1090778 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1090783 0x80406060e0a02040e06120c040e0a020a080a0c06020604021c08160c0810,
      k197PrimeRun 27 1091119 0xc0a020a140a2a0e04020402040e0412021c0e040c020a020a12]

private theorem check_1090778 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-654000000000000) 1091398 1090778
        1090141153658066011 events1090778 =
      true := by
  decide +kernel

private theorem floor_1090778 {x : ℝ} (hx : 1090778 ≤ x) (hy : x ≤ 1091398) :
    -654 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1090778 psi_ticks_1090778
      check_1090778 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1091398 :
    (1090961411792528603 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1091398 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1090778 (by decide)
      psi_ticks_1090778 check_1090778
  have ht :
    events1090778.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1090141153658066011 =
      1090961411792528603 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 35 proposed prime-power events for the signed walk. -/
private noncomputable def events1091398 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1091399 0x1e1c0c060212180612041406060a08120a140a0216060c20060c101e020a02,
      k197PrimeRun 3 1091809 0x61c]

private theorem check_1091398 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-654000000000000) 1091850 1091398
        1090961411792528603 events1091398 =
      true := by
  decide +kernel

private theorem floor_1091398 {x : ℝ} (hx : 1091398 ≤ x) (hy : x ≤ 1091850) :
    -654 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1091398 psi_ticks_1091398
      check_1091398 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1091850 :
    (1091448022584407349 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1091850 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1091398 (by decide)
      psi_ticks_1091398 check_1091398
  have ht :
    events1091398.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1090961411792528603 =
      1091448022584407349 := by
    decide +kernel
  rw [ht] at h
  exact h

private noncomputable def events1091850 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1091850 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-475000000000000) 1091851 1091850
        1091448022584407349 events1091850 =
      true := by
  decide +kernel

private theorem floor_1091850 {x : ℝ} (hx : 1091850 ≤ x) (hy : x ≤ 1091851) :
    -475 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1091850 psi_ticks_1091850
      check_1091850 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1091851 :
    (1091448022584407349 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1091851 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1091850 (by decide)
      psi_ticks_1091850 check_1091850
  have ht :
    events1091850.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1091448022584407349 =
      1091448022584407349 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 78 proposed prime-power events for the signed walk. -/
private noncomputable def events1091851 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1091863 0x180e0c060a0c14120a080a0c0e0a14040e16060210021204241a12161e1206,
      k197PrimeRun 28 1092331 0x240a08100e1c080a2a300e060a020a120e1606020a060c08040c06,
      [⟨1092727, 103, 3⟩], k197PrimeRun 17 1092731 0x804060806180a021602061218161802]

private theorem check_1091851 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-475000000000000) 1092924 1091851
        1091448022584407349 events1091851 =
      true := by
  decide +kernel

private theorem floor_1091851 {x : ℝ} (hx : 1091851 ≤ x) (hy : x ≤ 1092924) :
    -475 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1091851 psi_ticks_1091851
      check_1091851 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 148. -/
public theorem psi_ticks_1092924 :
    (1092523256906886161 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1092924 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1091851 (by decide)
      psi_ticks_1091851 check_1091851
  have ht :
    events1091851.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1091448022584407349 =
      1092523256906886161 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of the compressed cell. -/
public theorem psi_gaussian_part147_0 {x : ℝ} (hl : 1058617 ≤ x) (hu : x ≤ 1074527) :
    -640 ≤ Chebyshev.psi x - x := by
  by_cases h1063898 : x ≤ 1063898
  · exact floor_1058617 hl h1063898
  by_cases h1069398 : x ≤ 1069398
  · exact floor_1063898 (le_of_not_ge h1063898) h1069398
  by_cases h1074526 : x ≤ 1074526
  · exact floor_1069398 (le_of_not_ge h1069398) h1074526
  exact (by norm_num only : (-640 : ℝ) ≤ -571).trans (floor_1074526 (le_of_not_ge h1074526) hu)

/-- The signed Chebyshev bound on this part of the compressed cell. -/
public theorem psi_gaussian_part147_1 {x : ℝ} (hl : 1074526 ≤ x) (hu : x ≤ 1075592) :
    -571 ≤ Chebyshev.psi x - x := by
  by_cases h1074527 : x ≤ 1074527
  · exact floor_1074526 hl h1074527
  by_cases h1074898 : x ≤ 1074898
  · exact floor_1074527 (le_of_not_ge h1074527) h1074898
  exact floor_1074898 (le_of_not_ge h1074898) hu

/-- The signed Chebyshev bound on this part of the compressed cell. -/
public theorem psi_gaussian_part148_0 {x : ℝ} (hl : 1075811 ≤ x) (hu : x ≤ 1089706) :
    -575 ≤ Chebyshev.psi x - x := by
  by_cases h1080398 : x ≤ 1080398
  · exact floor_1075811 hl h1080398
  by_cases h1085898 : x ≤ 1085898
  · exact floor_1080398 (le_of_not_ge h1080398) h1085898
  by_cases h1089705 : x ≤ 1089705
  · exact floor_1085898 (le_of_not_ge h1085898) h1089705
  exact floor_1089705 (le_of_not_ge h1089705) hu

/-- The signed Chebyshev bound on this part of the compressed cell. -/
public theorem psi_gaussian_part148_1 {x : ℝ} (hl : 1089705 ≤ x) (hu : x ≤ 1090778) :
    -669 ≤ Chebyshev.psi x - x := by
  by_cases h1089706 : x ≤ 1089706
  · exact (by norm_num only : (-669 : ℝ) ≤ -575).trans (floor_1089705 hl h1089706)
  by_cases h1090777 : x ≤ 1090777
  · exact floor_1089706 (le_of_not_ge h1089706) h1090777
  exact (by norm_num only : (-669 : ℝ) ≤ -654).trans (floor_1090777 (le_of_not_ge h1090777) hu)

/-- The signed Chebyshev bound on this part of the compressed cell. -/
public theorem psi_gaussian_part148_2 {x : ℝ} (hl : 1090777 ≤ x) (hu : x ≤ 1091851) :
    -654 ≤ Chebyshev.psi x - x := by
  by_cases h1090778 : x ≤ 1090778
  · exact floor_1090777 hl h1090778
  by_cases h1091398 : x ≤ 1091398
  · exact floor_1090778 (le_of_not_ge h1090778) h1091398
  by_cases h1091850 : x ≤ 1091850
  · exact floor_1091398 (le_of_not_ge h1091398) h1091850
  exact (by norm_num only : (-654 : ℝ) ≤ -475).trans (floor_1091850 (le_of_not_ge h1091850) hu)

/-- The signed Chebyshev bound on this part of the compressed cell. -/
public theorem psi_gaussian_part148_3 {x : ℝ} (hl : 1091850 ≤ x) (hu : x ≤ 1092924) :
    -475 ≤ Chebyshev.psi x - x := by
  by_cases h1091851 : x ≤ 1091851
  · exact floor_1091850 hl h1091851
  exact floor_1091851 (le_of_not_ge h1091851) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
