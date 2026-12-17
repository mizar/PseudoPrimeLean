/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneE
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 1 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow1 1286 1302 = 15258048973311062979633010108285256567680624 ∧
    directGain lowRow1 1302 1332 = 18603279948429610568254041234448934304828208 ∧
    directGain lowRow1 1332 1371 = 7030904964011894274686356339262652149701623 ∧
    directGain lowRow1 1371 1386 = 6927604919052293190982839063699608046529949 ∧
    directGain lowRow1 1386 1401 = 3378115699988423397604541559840530064372593 ∧
    directGain lowRow1 1401 1454 = 29201629458614648549148575040047897318385497 ∧
    directGain lowRow1 1454 1474 = 6267815069869739609000759853968321279252529 ∧
    directGain lowRow1 1474 1489 = 12256586021704757170531754421576314838667071 ∧
    directGain lowRow1 1489 1518 = 9034854444884545114712648632693976556808387 ∧
    directGain lowRow1 1518 1539 = 5855964900391658272419711689767955397999733 ∧
    directGain lowRow1 1539 1553 = 8583410837841979702097118225136702229275671 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1286) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1302) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1332) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1371) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1386) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1401) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1454) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1474) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1489) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1518) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1539) _]
  decide +kernel

/-- Score at cutoff 1302 after accounting for bases above 1286. -/
theorem low_1_score_1302 :
    directScore lowRow1 1 1302 = 3824891837521749140327802933696028959800634157 := by
  exact direct_score_update (by decide)
    low_1_score_1286 gains.1 (by decide)

/-- Score at cutoff 1332 after accounting for bases above 1302. -/
theorem low_1_score_1332 :
    directScore lowRow1 1 1332 = 3862098397418608361464311016164926828410290573 := by
  exact direct_score_update (by decide)
    low_1_score_1302 gains.2.1 (by decide)

/-- Score at cutoff 1371 after accounting for bases above 1332. -/
theorem low_1_score_1371 :
    directScore lowRow1 1 1371 = 3876160207346632150013683728843452132709693819 := by
  exact direct_score_update (by decide)
    low_1_score_1332 gains.2.2.1 (by decide)

/-- Score at cutoff 1386 after accounting for bases above 1371. -/
theorem low_1_score_1386 :
    directScore lowRow1 1 1386 = 3890015417184736736395649406970851348802753717 := by
  exact direct_score_update (by decide)
    low_1_score_1371 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1401 after accounting for bases above 1386. -/
theorem low_1_score_1401 :
    directScore lowRow1 1 1401 = 3896771648584713583190858490090532408931498903 := by
  exact direct_score_update (by decide)
    low_1_score_1386 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1454 after accounting for bases above 1401. -/
theorem low_1_score_1454 :
    directScore lowRow1 1 1454 = 3955174907501942880289155640170628203568269897 := by
  exact direct_score_update (by decide)
    low_1_score_1401 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1474 after accounting for bases above 1454. -/
theorem low_1_score_1474 :
    directScore lowRow1 1 1474 = 3967710537641682359507157159878564846126774955 := by
  exact direct_score_update (by decide)
    low_1_score_1454 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1489 after accounting for bases above 1474. -/
theorem low_1_score_1489 :
    directScore lowRow1 1 1489 = 3992223709685091873848220668721717475804109097 := by
  exact direct_score_update (by decide)
    low_1_score_1474 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1518 after accounting for bases above 1489. -/
theorem low_1_score_1518 :
    directScore lowRow1 1 1518 = 4010293418574860964077645965987105428917725871 := by
  exact direct_score_update (by decide)
    low_1_score_1489 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1539 after accounting for bases above 1518. -/
theorem low_1_score_1539 :
    directScore lowRow1 1 1539 = 4022005348375644280622485389366641339713725337 := by
  exact direct_score_update (by decide)
    low_1_score_1518 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1553 after accounting for bases above 1539. -/
theorem low_1_score_1553 :
    directScore lowRow1 1 1553 = 4039172170051328240026679625816914744172276679 := by
  exact direct_score_update (by decide)
    low_1_score_1539 gains.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
