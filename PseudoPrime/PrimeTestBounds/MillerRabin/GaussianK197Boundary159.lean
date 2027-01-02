/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary158
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Events
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 159 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 11 proposed prime-power events for the signed walk. -/
private noncomputable def events1292731 : List (ℕ × ℕ × ℕ) :=
  List.flatten [k197PrimeRun 11 1292737 0x14281e0e0c120c0c062e]

private theorem check_1292731 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1292952 1292731
        1292953635085335079 events1292731 =
      true := by
  decide +kernel

private theorem psi_ticks_1292952 :
    (1293108430931216109 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1292952 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1292731 (by decide)
      psi_ticks_1292731 check_1292731
  have ht :
    events1292731.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1292953635085335079 =
      1293108430931216109 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 376 proposed prime-power events for the signed walk. -/
private noncomputable def events1292952 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1292953 0x6200604020a1404061a0408061e04140a0c14040e2a2e140a020a060c0e04,
      k197PrimeRun 32 1293373 0xc10020a0818061c0612262a0c1c061a0418060c08041e060212280c02121c,
      k197PrimeRun 32 1293899 0x180414161e021608280602121006141602060a022404020a060c0210080612,
      k197PrimeRun 32 1294303 0x2041806021e28020a0606060c0c0e0c0a4e06060c0636061802060a0c1e06,
      k197PrimeRun 12 1294817 0x18040c0e060a125a081206, [⟨1295029, 109, 3⟩],
      k197PrimeRun 32 1295033 0xa081608100204080a02040e101416020c060a081816061218080a020c0612,
      k197PrimeRun 32 1295389 0x120a1a040614160e060414061e1c060816060828020a02060a140c0a121a3a,
      k197PrimeRun 32 1295869 0xa0c1a060406321216060e18061c080c0c1212040e0408040e042406420804,
      k197PrimeRun 32 1296343 0x201606120e0a1e14060a0c0806040c0806061c020a0c12080630060412141c,
      k197PrimeRun 32 1296787 0x816020c0a080a06140c1c02041e08060a02120a18141608162606040c0e10,
      k197PrimeRun 32 1297211 0xe040c060e0a1208041a0a0804020418020a080c04141012060216060e0c06,
      k197PrimeRun 32 1297561 0x406080c220e060a24361406062a120a200c2206120c060210020c0c061c0c,
      k197PrimeRun 11 1298111 0x1806120c0c120c020402]

private theorem check_1292952 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-82000000000000) 1298231 1292952
        1293108430931216109 events1292952 =
      true := by
  decide +kernel

private theorem floor_1292952 {x : ℝ} (hx : 1292952 ≤ x) (hy : x ≤ 1298231) :
    -82 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1292952 psi_ticks_1292952
      check_1292952 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1298231 :
    (1298391057284410960 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1298231 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1292952 (by decide)
      psi_ticks_1292952 check_1292952
  have ht :
    events1292952.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1293108430931216109 =
      1298391057284410960 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 388 proposed prime-power events for the signed walk. -/
private noncomputable def events1298231 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1298261 0xc080a08181804142e020a18061e08160e2e021650100e0612040c08120c12,
      k197PrimeRun 32 1298819 0x1e040c0206100e041a2a04121202120c0a06061208120c1c0c0216180e120c,
      k197PrimeRun 32 1299269 0x141014060a061e121e0c0822082206020a023a020a080a06021206120a060e,
      k197PrimeRun 32 1299721 0x60402100e1816140406200a1a0c1602120c0a08100c0806060406141c1416,
      k197PrimeRun 32 1300141 0x2122a0a0e0a06080606120a021e181c060e0a020a08061e1026060c1c0606,
      k197PrimeRun 32 1300583 0x204060e120c042004060e4002040810200a02121810021c0c1e0614040c0e,
      k197PrimeRun 32 1301033 0x6100e0a1404022206181a100810080604060c022e02160218041412041418,
      k197PrimeRun 32 1301467 0xa06081006060216062a122a080a081830040e0c0a140a08040606140a1a04,
      k197PrimeRun 32 1301921 0x140c0408100e0606060c0a1202060a0c0e100e1c12120e0a023a0210020a08,
      k197PrimeRun 32 1302331 0x20c18101e1202240c060a06141e0a1e060846021e0c062e06080604180210,
      k197PrimeRun 32 1302869 0x1204060e0a12080c0c0a0804080c061204080a0e061204122610080a080a20,
      k197PrimeRun 32 1303243 0x2214100612060e0c04140a08060c0c100e0c0a06022e2004060e0a0e041212,
      k197PrimeRun 4 1303669 0x80a18]

private theorem check_1298231 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-82000000000000) 1303731 1298231
        1298391057284410960 events1298231 =
      true := by
  decide +kernel

private theorem floor_1298231 {x : ℝ} (hx : 1298231 ≤ x) (hy : x ≤ 1303731) :
    -82 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1298231 psi_ticks_1298231
      check_1298231 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1303731 :
    (1303853586506318818 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1303731 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1298231 (by decide)
      psi_ticks_1298231 check_1298231
  have ht :
    events1298231.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1298391057284410960 =
      1303853586506318818 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 382 proposed prime-power events for the signed walk. -/
private noncomputable def events1303731 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1303739 0x2100216080a26041a100810021c020c1018060204081c08100e0402240a02,
      k197PrimeRun 32 1304137 0x4080a1e0804080c101a3a0816120e240c0a1a061206040804060c0218101e,
      k197PrimeRun 32 1304609 0xc1018240e22021804020c0c1c061e06140a14041e141e0c1c0614120a2012,
      k197PrimeRun 32 1305151 0x8060402060a0c1a060a063e12041a0a080a0240060c022202040e043c060c,
      k197PrimeRun 32 1305637 0xc1212120614061e0a020c1c0c0e0c0c2e14063006041a04080a0c14060a06,
      k197PrimeRun 32 1306103 0x1a04080a1214040608061008041a181006081002040e0a200c0a0212060c12,
      k197PrimeRun 32 1306483 0xc0a0210140412020a0228120206121018021804021c200408301602120a06,
      k197PrimeRun 32 1306933 0x1828062402061614280c0c0e16081e10060806040204080606063612060c1c,
      k197PrimeRun 32 1307431 0x1e1e0c0c26040e0c0a021c080412140a0806242212140c0a0e04060c140406,
      k197PrimeRun 32 1307909 0x14100e0a0c080a0c020c281a1c02121014101e0e1c0c080a08120c1e18040e,
      k197PrimeRun 32 1308413 0x1e1014060c0a02102a02220204080a060212060604120602160206180a2408,
      k197PrimeRun 30 1308829 0x8041a040e220204060e0a0e06060a121a24221802060c0c040e06160c]

private theorem check_1303731 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-82000000000000) 1309231 1303731
        1303853586506318818 events1303731 =
      true := by
  decide +kernel

private theorem floor_1303731 {x : ℝ} (hx : 1303731 ≤ x) (hy : x ≤ 1309231) :
    -82 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1303731 psi_ticks_1303731
      check_1303731 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1309231 :
    (1309233235023682993 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1309231 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1303731 (by decide)
      psi_ticks_1303731 check_1303731
  have ht :
    events1303731.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1303853586506318818 =
      1309233235023682993 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The 186 proposed prime-power events for the signed walk. -/
private noncomputable def events1309231 : List (ℕ × ℕ × ℕ) :=
  List.flatten
    [k197PrimeRun 32 1309237 0x80a08120c16081e0a02120c0a12120c262a0a0e1c12020a0204141608220c,
      k197PrimeRun 32 1309723 0x4060e0a0c02062224020c0a0c060e18061c12020c06040608180c04060810,
      k197PrimeRun 32 1310093 0x1006240e120a06020a0206041e0210120e0a080a121814121804060e040218,
      k197PrimeRun 32 1310509 0x1824041808282a020604080a141212041a0c0c0c180402100c080c1e0c0a12,
      k197PrimeRun 32 1310993 0xe0c1e04060e1804080a020a060624081e0c041206061e0e06040c021c0206,
      k197PrimeRun 26 1311377 0x140a022e1404021216120606180e060a0c0818100e0c041406]

private theorem check_1309231 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-82000000000000) 1311727 1309231
        1309233235023682993 events1309231 =
      true := by
  decide +kernel

private theorem floor_1309231 {x : ℝ} (hx : 1309231 ≤ x) (hy : x ≤ 1311727) :
    -82 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1309231 psi_ticks_1309231
      check_1309231 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 159. -/
public theorem psi_ticks_1311727 :
    (1311853213464537593 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1311727 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1309231 (by decide)
      psi_ticks_1309231 check_1309231
  have ht :
    events1309231.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1309233235023682993 =
      1311853213464537593 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 159. -/
public theorem psi_gaussian_part159_0 {x : ℝ} (hl : 1292952 ≤ x) (hu : x ≤ 1311727) :
    -82 ≤ Chebyshev.psi x - x := by
  by_cases h1298231 : x ≤ 1298231
  · exact floor_1292952 hl h1298231
  by_cases h1303731 : x ≤ 1303731
  · exact floor_1298231 (le_of_not_ge h1298231) h1303731
  by_cases h1309231 : x ≤ 1309231
  · exact floor_1303731 (le_of_not_ge h1303731) h1309231
  exact floor_1309231 (le_of_not_ge h1309231) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
