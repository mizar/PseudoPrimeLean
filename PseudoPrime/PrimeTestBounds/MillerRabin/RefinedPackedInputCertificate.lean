/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Full
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Full
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block0
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block1024
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block2048
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block3072
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block4096
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block5120
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block6144
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block7168
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block8192
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block9216
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block10240
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block11264
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block12288
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block13312
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block14336
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block15360
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block16384
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block17408
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block18432
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block19456
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block20480
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block21504
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block22528
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block23552
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block24576
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block25600
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block26624
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block27648
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block28672
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block29696
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block30720
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block31744
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block32768
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block33792
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block34816
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block35840
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block36864
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block37888
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block38912
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block39936
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block40960
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block41984
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block43008
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block44032
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block45056
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block46080
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block47104
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block48128
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block49152
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block50176
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block51200
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block52224
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block53248
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block54272
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block55296
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block56320
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block57344
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block58368
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block59392
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block60416
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block61440
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block62464
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block63488
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block64512
import all PseudoPrime.PrimeTestBounds.MillerRabin.Cubic.Block65536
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

/-- The shifted spline and the candidate agree through the first n cubic samples. -/
private def SameCubicPrefix (n : ℕ) : Prop :=
  refinedBinaryInput % (2 ^ 128) ^ n = computedSampleWord % (2 ^ 128) ^ n

/-- Append one verified 1024-digit block. The kernel compares the current
block in isolation, without ever evaluating a longer prefix. -/
private theorem append_cubic {start value : ℕ} (hv : refinedPackInterval start 1024 = value)
    (h : SameCubicPrefix start) (he : start + 1024 ≤ 289279)
    (hc : value = computedWindow start 1024) : SameCubicPrefix (start + 1024) := by
  apply refined_input_prefix_join h
  rw [refined_input_window_eq_interval he, hv, computed_window_eq, hc]

/-- The empty prefixes agree because the modulus is one. -/
private theorem empty_prefix_eq (x y : ℕ) : x % (2 ^ 128) ^ 0 = y % (2 ^ 128) ^ 0 := by
  rw [pow_zero, Nat.mod_one, Nat.mod_one]

/-- Start with an empty prefix without reducing either of the two words. -/
private theorem cubic_prefix_0 : SameCubicPrefix 0 := by
  exact empty_prefix_eq refinedBinaryInput computedSampleWord

/-- Join the checked cubic blocks from digit 0 up to, but excluding, 8192. -/
private theorem cubic_prefix_8192 : SameCubicPrefix 8192 := by
  have h1 := append_cubic Cubic.cubic_interval_0 cubic_prefix_0 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_1024 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_2048 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_3072 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_4096 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_5120 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_6144 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_7168 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 8192 up to, but excluding, 16384. -/
private theorem cubic_prefix_16384 : SameCubicPrefix 16384 := by
  have h1 :=
    append_cubic Cubic.cubic_interval_8192 cubic_prefix_8192 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_9216 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_10240 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_11264 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_12288 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_13312 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_14336 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_15360 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 16384 up to, but excluding, 24576. -/
private theorem cubic_prefix_24576 : SameCubicPrefix 24576 := by
  have h1 :=
    append_cubic Cubic.cubic_interval_16384 cubic_prefix_16384 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_17408 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_18432 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_19456 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_20480 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_21504 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_22528 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_23552 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 24576 up to, but excluding, 32768. -/
private theorem cubic_prefix_32768 : SameCubicPrefix 32768 := by
  have h1 :=
    append_cubic Cubic.cubic_interval_24576 cubic_prefix_24576 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_25600 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_26624 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_27648 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_28672 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_29696 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_30720 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_31744 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 32768 up to, but excluding, 40960. -/
private theorem cubic_prefix_40960 : SameCubicPrefix 40960 := by
  have h1 :=
    append_cubic Cubic.cubic_interval_32768 cubic_prefix_32768 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_33792 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_34816 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_35840 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_36864 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_37888 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_38912 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_39936 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 40960 up to, but excluding, 49152. -/
private theorem cubic_prefix_49152 : SameCubicPrefix 49152 := by
  have h1 :=
    append_cubic Cubic.cubic_interval_40960 cubic_prefix_40960 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_41984 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_43008 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_44032 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_45056 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_46080 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_47104 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_48128 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 49152 up to, but excluding, 57344. -/
private theorem cubic_prefix_57344 : SameCubicPrefix 57344 := by
  have h1 :=
    append_cubic Cubic.cubic_interval_49152 cubic_prefix_49152 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_50176 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_51200 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_52224 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_53248 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_54272 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_55296 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_56320 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 57344 up to, but excluding, 65536. -/
private theorem cubic_prefix_65536 : SameCubicPrefix 65536 := by
  have h1 :=
    append_cubic Cubic.cubic_interval_57344 cubic_prefix_57344 (by decide) (by decide +kernel)
  have h2 := append_cubic Cubic.cubic_interval_58368 h1 (by decide) (by decide +kernel)
  have h3 := append_cubic Cubic.cubic_interval_59392 h2 (by decide) (by decide +kernel)
  have h4 := append_cubic Cubic.cubic_interval_60416 h3 (by decide) (by decide +kernel)
  have h5 := append_cubic Cubic.cubic_interval_61440 h4 (by decide) (by decide +kernel)
  have h6 := append_cubic Cubic.cubic_interval_62464 h5 (by decide) (by decide +kernel)
  have h7 := append_cubic Cubic.cubic_interval_63488 h6 (by decide) (by decide +kernel)
  exact append_cubic Cubic.cubic_interval_64512 h7 (by decide) (by decide +kernel)

/-- Join the checked cubic blocks from digit 65536 up to, but excluding, 66560. -/
private theorem checked_cubic_prefix : SameCubicPrefix 66560 := by
  exact append_cubic Cubic.cubic_interval_65536 cubic_prefix_65536 (by decide) (by decide +kernel)

/-- Every prefix digit before the last one agrees, and the final decay sample is fixed. -/
private theorem before_last : WordHead computedSampleWord 289278 5767095838 := by
  have matchCubic : WordHead computedSampleWord 66560 304696347018533 :=
    ⟨checked_cubic_prefix, refined_spline_bridge⟩
  exact refined_decay_match_second (refined_decay_match_first matchCubic)

/-- The shifted final sample is the last base `2 ^ 128` digit of the spline input. -/
private theorem final_digit : refinedPackInterval 289278 1 = 2000005767095838 := by
  have hs : refinedSplineSample 289279 = 5767095838 := before_last.sample
  rw [refined_pack_interval_singleton, show (289278 : ℕ) + 1 = 289279 from rfl, hs]
  decide +kernel

/-- The candidate word has the verified final sample in digit 289,278. -/
private theorem computed_final_digit :
    refinedDigitWindow computedSampleWord 289278 1 = 2000005767095838 := by
  rw [computed_window_eq]
  decide +kernel

/-- Digits outside the 289,279 sampled positions contribute zero to the candidate word. -/
private theorem computed_word_lt : computedSampleWord < (2 ^ 128) ^ 289279 := by
  exact computed_input_lt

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
      Cubic.cubicWord +
        (2 ^ 128) ^ 66560 *
          ((refinedPackDecay 222718 304696347018533).1 + (2 ^ 128) ^ 222718 * 2000005767095838) :=
  refined_binary_input_of_intervals Cubic.cubic_interval_full decay_interval_matches

end PseudoPrime.PrimeTestBounds.MillerRabin
