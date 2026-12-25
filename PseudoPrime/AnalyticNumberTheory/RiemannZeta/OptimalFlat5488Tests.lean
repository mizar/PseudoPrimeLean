/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1600
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1664
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1728
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1792
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1856
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1920
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1984
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2048
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2112
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2176
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2240
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2304
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2368
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2432
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2496
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2560
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2624
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2688
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2752
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2816
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2880
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat2944
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3008
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3072
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3136
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3200
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3264
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3328
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3392
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3456
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3520
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3584
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3648
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3712
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3776
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3840
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3904
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat3968
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4032
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4096
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4160
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4224
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4288
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4352
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4416
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4480
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4544
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4608
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4672
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4736
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4800
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4864
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4928
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat4992
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5056
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5120
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5184
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5248
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5312
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5376
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5440
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5488

/-! # Endpoint checks from center 1537 through center 5488 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Combine adjacent endpoint checks for centers 1537 through 2048. -/
private theorem flat_range_2048 : shortBatch 1536 512 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_1600 flat_through_1664
  let h128_1 := short_batch_join (k := 64) flat_through_1728 flat_through_1792
  let h128_2 := short_batch_join (k := 64) flat_through_1856 flat_through_1920
  let h128_3 := short_batch_join (k := 64) flat_through_1984 flat_through_2048
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  let h256_1 := short_batch_join (k := 128) h128_2 h128_3
  short_batch_join (k := 256) h256_0 h256_1

/-- Combine adjacent endpoint checks for centers 2049 through 2560. -/
private theorem flat_range_2560 : shortBatch 2048 512 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_2112 flat_through_2176
  let h128_1 := short_batch_join (k := 64) flat_through_2240 flat_through_2304
  let h128_2 := short_batch_join (k := 64) flat_through_2368 flat_through_2432
  let h128_3 := short_batch_join (k := 64) flat_through_2496 flat_through_2560
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  let h256_1 := short_batch_join (k := 128) h128_2 h128_3
  short_batch_join (k := 256) h256_0 h256_1

/-- Combine adjacent endpoint checks for centers 2561 through 3072. -/
private theorem flat_range_3072 : shortBatch 2560 512 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_2624 flat_through_2688
  let h128_1 := short_batch_join (k := 64) flat_through_2752 flat_through_2816
  let h128_2 := short_batch_join (k := 64) flat_through_2880 flat_through_2944
  let h128_3 := short_batch_join (k := 64) flat_through_3008 flat_through_3072
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  let h256_1 := short_batch_join (k := 128) h128_2 h128_3
  short_batch_join (k := 256) h256_0 h256_1

/-- Combine adjacent endpoint checks for centers 3073 through 3584. -/
private theorem flat_range_3584 : shortBatch 3072 512 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_3136 flat_through_3200
  let h128_1 := short_batch_join (k := 64) flat_through_3264 flat_through_3328
  let h128_2 := short_batch_join (k := 64) flat_through_3392 flat_through_3456
  let h128_3 := short_batch_join (k := 64) flat_through_3520 flat_through_3584
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  let h256_1 := short_batch_join (k := 128) h128_2 h128_3
  short_batch_join (k := 256) h256_0 h256_1

/-- Combine adjacent endpoint checks for centers 3585 through 4096. -/
private theorem flat_range_4096 : shortBatch 3584 512 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_3648 flat_through_3712
  let h128_1 := short_batch_join (k := 64) flat_through_3776 flat_through_3840
  let h128_2 := short_batch_join (k := 64) flat_through_3904 flat_through_3968
  let h128_3 := short_batch_join (k := 64) flat_through_4032 flat_through_4096
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  let h256_1 := short_batch_join (k := 128) h128_2 h128_3
  short_batch_join (k := 256) h256_0 h256_1

/-- Combine adjacent endpoint checks for centers 4097 through 4608. -/
private theorem flat_range_4608 : shortBatch 4096 512 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_4160 flat_through_4224
  let h128_1 := short_batch_join (k := 64) flat_through_4288 flat_through_4352
  let h128_2 := short_batch_join (k := 64) flat_through_4416 flat_through_4480
  let h128_3 := short_batch_join (k := 64) flat_through_4544 flat_through_4608
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  let h256_1 := short_batch_join (k := 128) h128_2 h128_3
  short_batch_join (k := 256) h256_0 h256_1

/-- Combine adjacent endpoint checks for centers 4609 through 5120. -/
private theorem flat_range_5120 : shortBatch 4608 512 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_4672 flat_through_4736
  let h128_1 := short_batch_join (k := 64) flat_through_4800 flat_through_4864
  let h128_2 := short_batch_join (k := 64) flat_through_4928 flat_through_4992
  let h128_3 := short_batch_join (k := 64) flat_through_5056 flat_through_5120
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  let h256_1 := short_batch_join (k := 128) h128_2 h128_3
  short_batch_join (k := 256) h256_0 h256_1

/-- Combine adjacent endpoint checks for centers 5121 through 5488. -/
private theorem flat_range_5488 : shortBatch 5120 368 = true :=
  let h128_0 := short_batch_join (k := 64) flat_through_5184 flat_through_5248
  let h128_1 := short_batch_join (k := 64) flat_through_5312 flat_through_5376
  let h112_2 := short_batch_join (k := 48) flat_through_5440 flat_through_5488
  let h256_0 := short_batch_join (k := 128) h128_0 h128_1
  short_batch_join (k := 112) h256_0 h112_2

/-- Join the eight disjoint ranges to discharge the remaining 3952 endpoint checks. -/
theorem flat_1537_to_5488 : shortBatch 1536 3952 = true :=
  let h1024_0 := short_batch_join (k := 512) flat_range_2048 flat_range_2560
  let h1024_1 := short_batch_join (k := 512) flat_range_3072 flat_range_3584
  let h1024_2 := short_batch_join (k := 512) flat_range_4096 flat_range_4608
  let h880_3 := short_batch_join (k := 368) flat_range_5120 flat_range_5488
  let h2048_0 := short_batch_join (k := 1024) h1024_0 h1024_1
  let h1904_1 := short_batch_join (k := 880) h1024_2 h880_3
  short_batch_join (k := 1904) h2048_0 h1904_1

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
