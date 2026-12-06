/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedGain
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.NormNum
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedGain
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Full
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block0
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block1024
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block2048
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block3072
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block4096
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block5120
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block6144
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block7168
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block8192
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block9216
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block10240
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block11264
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block12288
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block13312
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block14336
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block15360
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block16384
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block17408
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block18432
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block19456
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block20480
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block21504
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block22528
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block23552
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block24576
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block25600
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block26624
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block27648
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block28672
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block29696
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block30720
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block31744
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block32768
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block33792
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block34816
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block35840
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block36864
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block37888
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block38912
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block39936
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block40960
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block41984
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block43008
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block44032
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block45056
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block46080
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block47104
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block48128
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block49152
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block50176
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block51200
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block52224
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block53248
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block54272
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block55296
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block56320
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block57344
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block58368
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block59392
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block60416
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block61440
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block62464
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block63488
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block64512
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block65536

/-! # Kernel certificate for the selected spline refinements -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The existing exact cubic certificate supplies the input word for every check below. -/
private theorem cubic_word_eq :
    refinedBinaryInput % (2 ^ 128) ^ 66560 = CubicCert.cubicWord := by
  exact (refined_input_low_digits (n := 66560) (by decide)).trans CubicCert.cubic_interval_full

/-- Cell indices and integer lower bounds for one group of eight contributions. -/
private def rows0 : List (ℕ × ℤ) :=
  [(8, 1140765095110205367864),
   (27, 6842920392636054679981),
   (342, 158294810956121402527143),
   (934, 83197986445693037812726),
   (1728, 57247865428775885532724),
   (2709, 30896891357328128630218),
   (3998, 39127973750539000939700),
   (5222, 71988816413860530369403)]

/-- Check the cell indices and lower bounds against the certified cubic word. -/
private theorem check0 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 0 rows0 = true := by
  decide +kernel

/-- Lower bound for the unscaled contribution of the selected cells in this slice. -/
private theorem gain_chunk_0 : (448738029840064245859759 : ℚ) ≤ refinedGainChunk 0 8 := by
  change (448738029840064245859759 : ℚ) ≤ refinedGainChunk 0 rows0.length
  calc
    (448738029840064245859759 : ℚ) ≤ (((rows0.map Prod.snd).sum : ℤ) : ℚ) := by decide +kernel
    _ ≤ refinedGainChunk 0 rows0.length :=
      @refined_gain_chunk_of_prefix CubicCert.cubicWord 0 rows0 cubic_word_eq check0


/-- Cell indices and integer lower bounds for one group of eight contributions. -/
private def rows8 : List (ℕ × ℤ) :=
  [(6345, 74308281845096116432396),
   (7546, 100761053843883252803190),
   (8835, 332179435548220111037092),
   (10033, 157138836609647179820632),
   (11123, 566447203589189142937677),
   (12411, 857217475473371505167343),
   (13727, 726017093983416144416112),
   (15508, 657086062636238271580966)]

/-- Check the cell indices and lower bounds against the certified cubic word. -/
private theorem check8 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 8 rows8 = true := by
  decide +kernel

/-- Lower bound for the unscaled contribution of the selected cells in this slice. -/
private theorem gain_chunk_8 : (3471155443529061724195408 : ℚ) ≤ refinedGainChunk 8 8 := by
  change (3471155443529061724195408 : ℚ) ≤ refinedGainChunk 8 rows8.length
  calc
    (3471155443529061724195408 : ℚ) ≤ (((rows8.map Prod.snd).sum : ℤ) : ℚ) := by decide +kernel
    _ ≤ refinedGainChunk 8 rows8.length :=
      @refined_gain_chunk_of_prefix CubicCert.cubicWord 8 rows8 cubic_word_eq check8


/-- Cell indices and integer lower bounds for one group of eight contributions. -/
private def rows16 : List (ℕ × ℤ) :=
  [(16299, 151871624732549418527271),
   (16530, 325532245966823108048845),
   (19643, 586573070416049527932913),
   (19945, 666553200232321212580133),
   (21252, 1304931822621354759074371),
   (21768, 1540008433845204477778525),
   (23674, 9979107556574879920648938),
   (24469, 14704966884522484099014839)]

/-- Check the cell indices and lower bounds against the certified cubic word. -/
private theorem check16 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 16 rows16 = true := by
  decide +kernel

/-- Lower bound for the unscaled contribution of the selected cells in this slice. -/
private theorem gain_chunk_16 : (29259544838911666523605835 : ℚ) ≤ refinedGainChunk 16 8 := by
  change (29259544838911666523605835 : ℚ) ≤ refinedGainChunk 16 rows16.length
  calc
    (29259544838911666523605835 : ℚ) ≤ (((rows16.map Prod.snd).sum : ℤ) : ℚ) := by decide +kernel
    _ ≤ refinedGainChunk 16 rows16.length :=
      @refined_gain_chunk_of_prefix CubicCert.cubicWord 16 rows16 cubic_word_eq check16


/-- Cell indices and integer lower bounds for one group of eight contributions. -/
private def rows24 : List (ℕ × ℤ) :=
  [(26179, 38883471685395175531832643),
   (26905, 109876234439395626505839834),
   (29625, 912306525458957407572413137),
   (30682, 1347675077844372334956321938),
   (34453, 8546935432765208978696126461),
   (35408, 24300450792706987897275444001),
   (41115, 3641351428488516869595194891),
   (44695, 3424235974439011496758905290104)]

/-- Check the cell indices and lower bounds against the certified cubic word. -/
private theorem check24 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 24 rows24 = true := by
  decide +kernel

/-- Lower bound for the unscaled contribution of the selected cells in this slice. -/
private theorem gain_chunk_24 : (3463133453402400331049038463009 : ℚ) ≤ refinedGainChunk 24 8 := by
  change (3463133453402400331049038463009 : ℚ) ≤ refinedGainChunk 24 rows24.length
  calc
    (3463133453402400331049038463009 : ℚ) ≤ (((rows24.map Prod.snd).sum : ℤ) : ℚ) := by
      decide +kernel
    _ ≤ refinedGainChunk 24 rows24.length :=
      @refined_gain_chunk_of_prefix CubicCert.cubicWord 24 rows24 cubic_word_eq check24


/-- The selected subcells contribute at least this rational amount to the weighted mass.
The four checked integer sums are joined before applying the grid and control scales. -/
private theorem refined_spline_mass_gain_lb :
    (3463166632840712611841532124011 : ℚ) /
        (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℚ) ^ 2)) ≤ refinedSplineMassGain := by
  rw [refined_spline_mass_gain_eq_chunk, refined_gain_chunk_add 0 16 16,
    refined_gain_chunk_add 0 8 8, refined_gain_chunk_add 16 8 8]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  refine le_trans ?_ (add_le_add (add_le_add gain_chunk_0 gain_chunk_8)
    (add_le_add gain_chunk_16 gain_chunk_24))
  norm_num only

/-- Transfer the certified rational gain to the real threshold used in the mass estimate. -/
theorem refined_spline_mass_gain_certified :
    (1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) *
      (10937248049524429650639079311813681 / 5120000000000000000000000000000000) ≤
      (refinedSplineMassGain : ℝ) := by
  have hrat :
      (1.28285503593114652655 - 1.2828550359261136745165261 : ℚ) *
        (10937248049524429650639079311813681 / 5120000000000000000000000000000000) ≤
        (3463166632840712611841532124011 : ℚ) /
          (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℚ) ^ 2)) := by
    decide +kernel
  have hreal := (Rat.cast_le (K := ℝ)).mpr (hrat.trans refined_spline_mass_gain_lb)
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific]
    using hreal

end PseudoPrime.PrimeTestBounds.MillerRabin
