/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Full
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Full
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
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayMatchFirst
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayMatchSecond
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedInputMatch
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Exact packed input for the refined spline convolution -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The low 66,560 digits of the candidate word match the verified cubic samples. -/
private theorem checked_cubic_prefix :
    computedSampleWord % (2 ^ 128) ^ 66560 = CubicCert.cubicWord := by decide +kernel

/-- Every prefix digit before the last one agrees, and the final decay sample is fixed. -/
private theorem before_last : RefinedInputMatch computedSampleWord 289278 5767095838 := by
  have hc := (refined_input_low_digits (by decide)).trans CubicCert.cubic_interval_full
  have matchCubic : RefinedInputMatch computedSampleWord 66560 304696347018533 :=
    ⟨hc.trans checked_cubic_prefix.symm, refined_spline_bridge⟩
  exact refined_decay_match_second (refined_decay_match_first matchCubic)

/-- The shifted final sample is the last base `2 ^ 128` digit of the spline input. -/
private theorem final_digit : refinedPackInterval 289278 1 = 2000005767095838 := by
  have hs : refinedSplineSample 289279 = 5767095838 := before_last.sample
  rw [refined_pack_interval_singleton, show (289278 : ℕ) + 1 = 289279 from rfl, hs]
  decide +kernel

/-- The candidate word has the verified final sample in digit 289,278. -/
private theorem computed_final_digit :
    refinedDigitWindow computedSampleWord 289278 1 = 2000005767095838 := by decide +kernel

/-- Digits outside the 289,279 sampled positions contribute zero to the candidate word. -/
private theorem computed_word_lt : computedSampleWord < (2 ^ 128) ^ 289279 := by decide +kernel

/-- The computed word matches the binary spline input, by joining the checked
prefix to the final digit. The Fourier certificates use this equality for reduction. -/
private theorem refined_computed_input_eq : refinedBinaryInput = computedSampleWord := by
  have hw :=
    (refined_input_window_eq_interval (by decide : 289278 + 1 ≤ 289279)).trans
      (final_digit.trans computed_final_digit.symm)
  have hp := refined_input_prefix_join before_last.residue hw
  rw [show (289278 : ℕ) + 1 = 289279 from rfl, Nat.mod_eq_of_lt computed_word_lt] at hp
  exact refined_binary_input_eq_interval.trans ((refined_input_low_digits le_rfl).symm.trans hp)

/-- The recurrence supplies the packed digits of a decay interval beginning at
its verified seed. Its terminal sample is treated separately. -/
private theorem decay_packed_matches {start len : ℕ} {seed : ℤ} (hstart : 66561 ≤ start + 1)
    (hend : start + len + 1 < 289280) (hseed : refinedSplineSample (start + 1) = seed) :
    refinedPackInterval start len = (refinedPackDecay len seed).1 := by
  have h := refined_pack_decay_eq hstart hend
  rw [hseed] at h
  exact (congrArg (fun p : ℕ × ℤ ↦ p.1) h).symm

/-- Append the checked final digit to the packed interval of decay samples. -/
private theorem decay_interval_matches :
    refinedPackInterval 66560 222719 =
      (refinedPackDecay 222718 304696347018533).1 + (2 ^ 128) ^ 222718 * 2000005767095838 := by
  have hp :=
    decay_packed_matches (start := 66560) (len := 222718) (by decide) (by decide)
      refined_spline_bridge
  exact
    (refined_pack_interval_add 66560 222718 1).trans
      (congrArg₂ (fun x y : ℕ ↦ x + (2 ^ 128) ^ 222718 * y) hp final_digit)

/-- The certified cubic word, rounded decay sequence, and terminal digit
give all 289,279 shifted samples used in the binary convolution. -/
theorem refined_packed_input_certified :
    refinedBinaryInput =
      CubicCert.cubicWord +
        (2 ^ 128) ^ 66560 *
          ((refinedPackDecay 222718 304696347018533).1 + (2 ^ 128) ^ 222718 * 2000005767095838) :=
  refined_binary_input_of_intervals CubicCert.cubic_interval_full decay_interval_matches

end PseudoPrime.PrimeTestBounds.MillerRabin
