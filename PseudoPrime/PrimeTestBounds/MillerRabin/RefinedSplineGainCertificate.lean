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

/-- The rational gain on a block with endpoints given in units of one subcell. -/
private def gainAt (a b c d : ℚ) (i j : ℕ) : ℚ :=
  cubicRefinementGain a b c d ((i : ℚ) / 128) ((j : ℚ) / 128)

/-- All four rational Bernstein controls have the selected sign on the block. -/
private def signBlock (a b c d sign : ℚ) (i j : ℕ) : Prop :=
  let x := (i : ℚ) / 128
  let y := (j : ℚ) / 128
  0 ≤ sign * ratCubicBlossom a b c d x x x ∧
    0 ≤ sign * ratCubicBlossom a b c d x x y ∧
    0 ≤ sign * ratCubicBlossom a b c d x y y ∧ 0 ≤ sign * ratCubicBlossom a b c d y y y

/-- Check the sign of the four restricted controls before division by the positive scale. -/
private def intSignBlock (a b c d sign : ℤ) (i j : ℕ) : Prop :=
  0 ≤ sign * intDyadicBlossom a b c d i i i ∧
    0 ≤ sign * intDyadicBlossom a b c d i i j ∧
    0 ≤ sign * intDyadicBlossom a b c d i j j ∧ 0 ≤ sign * intDyadicBlossom a b c d j j j

private instance (a b c d sign : ℤ) (i j : ℕ) : Decidable (intSignBlock a b c d sign i j) := by
  unfold intSignBlock
  infer_instance

/-- Transfer the integer sign checks to the corresponding rational controls. -/
private theorem int_sign_block_sound {a b c d sign : ℤ} {i j : ℕ}
    (h : intSignBlock a b c d sign i j) : signBlock a b c d sign i j := by
  have transfer (x y z : ℕ) (h : 0 ≤ sign * intDyadicBlossom a b c d x y z) :
    0 ≤ (sign : ℚ) * ratCubicBlossom a b c d ((x : ℚ) / 128) ((y : ℚ) / 128) ((z : ℚ) / 128) := by
    rw [← Int.cast_natCast (R := ℚ) x, ← Int.cast_natCast (R := ℚ) y, ← Int.cast_natCast (R := ℚ) z,
      ← int_dyadic_blossom_eq, ← mul_div_assoc, ← Int.cast_mul]
    exact div_nonneg (Int.cast_nonneg h) (by norm_num only)
  exact ⟨transfer _ _ _ h.1, transfer _ _ _ h.2.1, transfer _ _ _ h.2.2.1, transfer _ _ _ h.2.2.2⟩

/-- A block with constant clipping slope contributes its length times its outer gain.
Use the empty sum when the block is empty. -/
private theorem grouped_block {a b c d sign : ℚ} (i n : ℕ) (hs : signBlock a b c d sign i (i + n))
    (hsgn : sign = 1 ∨ sign = -1) :
    (∑ j ∈ Finset.range n, gainAt a b c d (i + j) (i + j + 1)) =
      (n : ℚ) * gainAt a b c d i (i + n) := by
  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
  obtain ⟨slope, hslope⟩ : ∃ slope : ℚ, (sign = 1 ∧ slope = -(1 / 3)) ∨ (sign = -1 ∧ slope = 1) :=
    by
    rcases hsgn with hp | hn
    · exact ⟨-(1 / 3), Or.inl ⟨hp, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨hn, rfl⟩⟩
  obtain ⟨ha, hb, hc, hd⟩ := hs
  simpa only [gainAt, Nat.add_zero, Nat.add_assoc] using
    cubic_gain_dyadic_block i n (Nat.pos_of_ne_zero hn) ha hb hc hd hslope

/-- Group the subcells on either side of the single subcell where the sign changes. -/
private def groupedGain (a b c d : ℚ) (k : ℕ) : ℚ :=
  (k : ℚ) * gainAt a b c d 0 k + gainAt a b c d k (k + 1) +
    ((127 - k : ℕ) : ℚ) * gainAt a b c d (k + 1) 128

/-- Summing the 128 subcells agrees with the two same-sign blocks and the middle
subcell, including a possible empty right block. -/
private theorem grouped_gain_eq {a b c d sign : ℚ} {k : ℕ} (hk : k < 128)
    (hsgn : sign = 1 ∨ sign = -1) (hleft : signBlock a b c d sign 0 k)
    (hright : signBlock a b c d (-sign) (k + 1) 128) :
    (∑ j ∈ Finset.range 128, gainAt a b c d j (j + 1)) = groupedGain a b c d k := by
  have hsplit : k + 1 + (127 - k) = 128 := by
    rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ hk)]
  have hneg : -sign = 1 ∨ -sign = -1 := by
    rcases hsgn with hp | hn
    · exact Or.inr (congrArg Neg.neg hp)
    · exact Or.inl (by rw [hn, neg_neg])
  have h₁ := grouped_block 0 k (by simpa only [Nat.zero_add] using hleft) hsgn
  have h₂ := grouped_block (k + 1) (127 - k) (hsplit ▸ hright) hneg
  rw [← hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  simp only [Nat.zero_add] at h₁
  rw [h₁, h₂, hsplit]
  rfl

/-- Use the grouped rational gain to evaluate the existing integer sum exactly. -/
private theorem grouped_cubic_gain_eq {a b c d sign : ℤ} {k : ℕ} (hk : k < 128)
    (hsgn : sign = 1 ∨ sign = -1) (hleft : intSignBlock a b c d sign 0 k)
    (hright : intSignBlock a b c d (-sign) (k + 1) 128) :
    (((List.range 128).map (fun i : ℕ ↦ cubicRefinementNumerator a b c d i)).sum : ℚ) /
        (3 * 128 ^ 3) =
      groupedGain a b c d k := by
  rw [refined_gain_numerator_sum, rational_sum_map_range]
  have hsgn' : (sign : ℚ) = 1 ∨ (sign : ℚ) = -1 := by exact_mod_cast hsgn
  have hr := int_sign_block_sound hright
  rw [Int.cast_neg] at hr
  simpa only [gainAt, Nat.cast_add, Nat.cast_one] using
    grouped_gain_eq hk hsgn' (int_sign_block_sound hleft) hr

/-- The common-denominator numerator of a gain between two dyadic endpoints. -/
private def gainNumerator (a b c d i j : ℤ) : ℤ :=
  let delta (p q r : ℤ) :=
    intClipNumerator (intDyadicBlossom a b c d p q r) -
      intDyadicBlossom (intClipNumerator a) (intClipNumerator b) (intClipNumerator c)
        (intClipNumerator d) p q r
  delta i i i + delta i i j + delta i j j + delta j j j

/-- Divide the integer numerator by the common scale to recover the rational gain. -/
private theorem gain_numerator_eq (a b c d i j : ℤ) :
    (gainNumerator a b c d i j : ℚ) / (3 * 128 ^ 3) =
      cubicRefinementGain a b c d ((i : ℚ) / 128) ((j : ℚ) / 128) := by
  have h (x y z : ℤ) :
    ((intClipNumerator (intDyadicBlossom a b c d x y z) -
              intDyadicBlossom (intClipNumerator a) (intClipNumerator b) (intClipNumerator c)
                (intClipNumerator d) x y z :
            ℤ) :
          ℚ) /
        (3 * 128 ^ 3) =
      ratLowerControl (ratCubicBlossom a b c d ((x : ℚ) / 128) ((y : ℚ) / 128) ((z : ℚ) / 128)) -
        ratCubicBlossom (ratLowerControl a) (ratLowerControl b) (ratLowerControl c)
          (ratLowerControl d) ((x : ℚ) / 128) ((y : ℚ) / 128) ((z : ℚ) / 128) := by
    rw [Int.cast_sub, sub_div, int_clip_numerator_eq _ (by norm_num only : (0 : ℚ) < 128 ^ 3),
      int_dyadic_blossom_eq]
    have hc (v : ℤ) : ratLowerControl (v : ℚ) = (intClipNumerator v : ℚ) / 3 := by
      simpa only [mul_one, div_one] using (int_clip_numerator_eq v (q := 1) zero_lt_one).symm
    simp only [hc, ratCubicBlossom, intDyadicBlossom, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat]
    ring
  simp only [gainNumerator, cubicRefinementGain, Int.cast_add, add_div, h]

/-- Evaluate only the three contributions needed for the grouped gain. -/
private def groupedNumerator (a b c d : ℤ) (k : ℕ) : ℤ :=
  (k : ℤ) * gainNumerator a b c d 0 k + cubicRefinementNumerator a b c d k +
    ((127 - k : ℕ) : ℤ) * gainNumerator a b c d (k + 1 : ℕ) 128

/-- The grouped integer result has the same scale as the ungrouped result. -/
private theorem grouped_numerator_eq (a b c d : ℤ) (k : ℕ) :
    (groupedNumerator a b c d k : ℚ) / (3 * 128 ^ 3) = groupedGain a b c d k := by
  simp only [groupedNumerator, groupedGain, gainAt, Int.cast_add, Int.cast_mul, add_div,
    mul_div_assoc, gain_numerator_eq, cubic_refinement_numerator_eq, Int.cast_natCast,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Nat.cast_ofNat]

/-- Check one split and its proposed lower bound without expanding the elementary sum. -/
private def gainCheckGrouped (controls : ℕ → ℤ × ℤ × ℤ × ℤ) (row : ℕ × ℤ × ℕ) : Bool :=
  let (j, lo, k) := row
  let (a, b, c, d) := controls j
  let sign : ℤ := if 0 ≤ a then 1 else -1
  decide
    (k < 128 ∧
      intSignBlock a b c d sign 0 k ∧
      intSignBlock a b c d (-sign) (k + 1) 128 ∧
      (lo : ℚ) ≤
        splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 *
          ((groupedNumerator a b c d k : ℚ) / (3 * 128 ^ 3)))

/-- A successful grouped check proves the original lower bound on a parent cell. -/
private theorem gain_check_grouped_sound (controls : ℕ → ℤ × ℤ × ℤ × ℤ) (row : ℕ × ℤ × ℕ)
    (h : gainCheckGrouped controls row = true) : (row.2.1 : ℚ) ≤ cubicGainAt controls row.1 := by
  obtain ⟨j, lo, k⟩ := row
  unfold gainCheckGrouped cubicGainAt at *
  dsimp only at h ⊢
  rcases hc : controls j with ⟨a, b, c, d⟩
  simp only [hc] at h
  obtain ⟨hk, hleft, hright, hlo⟩ := of_decide_eq_true h
  have hsgn : (if 0 ≤ a then (1 : ℤ) else -1) = 1 ∨ (if 0 ≤ a then (1 : ℤ) else -1) = -1 := by
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [grouped_cubic_gain_eq hk hsgn hleft hright, ← grouped_numerator_eq]
  exact hlo

/-- Drop the split indices while retaining the rows consumed by the existing proof. -/
private def eraseSplits (rows : List (ℕ × ℤ × ℕ)) : List (ℕ × ℤ) :=
  rows.map fun (j, lo, _) ↦ (j, lo)

/-- A verified grouped slice satisfies the original chunk specification. The row
indices, range checks, and proposed lower bounds are the same. -/
private theorem grouped_chunk_check (controls : ℕ → ℤ × ℤ × ℤ × ℤ) (start : ℕ)
    (rows : List (ℕ × ℤ × ℕ))
    (h :
      (decide (rows.map Prod.fst = (refinedGainCells.drop start).take rows.length) &&
          (rows.all (fun r ↦ decide (3 ≤ r.1 ∧ r.1 < 66560)) &&
            rows.all (gainCheckGrouped controls))) =
        true) :
    refinedGainChunkCheck controls start (eraseSplits rows) = true := by
  obtain ⟨hr, hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb, hg⟩ := Bool.and_eq_true_iff.mp hh
  unfold refinedGainChunkCheck gainCheck eraseSplits
  simp only [List.map_map, List.length_map, List.all_map]
  refine Bool.and_eq_true_iff.mpr ⟨hr, Bool.and_eq_true_iff.mpr ⟨hb, ?_⟩⟩
  apply List.all_eq_true.mpr
  intro row hrow
  exact decide_eq_true (gain_check_grouped_sound controls row (List.all_eq_true.mp hg row hrow))

/-- The existing exact cubic certificate supplies the input word for every check below. -/
private theorem cubic_word_eq : refinedBinaryInput % (2 ^ 128) ^ 66560 = CubicCert.cubicWord := by
  exact (refined_input_low_digits (n := 66560) (by decide)).trans CubicCert.cubic_interval_full

/-- Cell indices, integer lower bounds, and split positions for one group of eight. -/
private def splits0 : List (ℕ × ℤ × ℕ) :=
  [(8, 1140765095110205367864, 15), (27, 6842920392636054679981, 64),
    (342, 158294810956121402527143, 95), (934, 83197986445693037812726, 50),
    (1728, 57247865428775885532724, 32), (2709, 30896891357328128630218, 104),
    (3998, 39127973750539000939700, 75), (5222, 71988816413860530369403, 80)]

private def rows0 : List (ℕ × ℤ) :=
  eraseSplits splits0

/-- Check the grouped gains and lower bounds against the certified cubic word. -/
private theorem check0 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 0 rows0 = true := by
  apply grouped_chunk_check _ _ splits0
  decide +kernel

/-- Lower bound for the unscaled contribution of the selected cells in this slice. -/
private theorem gain_chunk_0 : (448738029840064245859759 : ℚ) ≤ refinedGainChunk 0 8 := by
  change (448738029840064245859759 : ℚ) ≤ refinedGainChunk 0 rows0.length
  calc
    (448738029840064245859759 : ℚ) ≤ (((rows0.map Prod.snd).sum : ℤ) : ℚ) := by decide +kernel
    _ ≤ refinedGainChunk 0 rows0.length :=
      @refined_gain_chunk_of_prefix CubicCert.cubicWord 0 rows0 cubic_word_eq check0

/-- Cell indices, integer lower bounds, and split positions for one group of eight. -/
private def splits8 : List (ℕ × ℤ × ℕ) :=
  [(6345, 74308281845096116432396, 112), (7546, 100761053843883252803190, 89),
    (8835, 332179435548220111037092, 57), (10033, 157138836609647179820632, 6),
    (11123, 566447203589189142937677, 23), (12411, 857217475473371505167343, 39),
    (13727, 726017093983416144416112, 116), (15508, 657086062636238271580966, 41)]

private def rows8 : List (ℕ × ℤ) :=
  eraseSplits splits8

/-- Check the grouped gains and lower bounds against the certified cubic word. -/
private theorem check8 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 8 rows8 = true := by
  apply grouped_chunk_check _ _ splits8
  decide +kernel

/-- Lower bound for the unscaled contribution of the selected cells in this slice. -/
private theorem gain_chunk_8 : (3471155443529061724195408 : ℚ) ≤ refinedGainChunk 8 8 := by
  change (3471155443529061724195408 : ℚ) ≤ refinedGainChunk 8 rows8.length
  calc
    (3471155443529061724195408 : ℚ) ≤ (((rows8.map Prod.snd).sum : ℤ) : ℚ) := by decide +kernel
    _ ≤ refinedGainChunk 8 rows8.length :=
      @refined_gain_chunk_of_prefix CubicCert.cubicWord 8 rows8 cubic_word_eq check8

/-- Cell indices, integer lower bounds, and split positions for one group of eight. -/
private def splits16 : List (ℕ × ℤ × ℕ) :=
  [(16299, 151871624732549418527271, 11), (16530, 325532245966823108048845, 90),
    (19643, 586573070416049527932913, 12), (19945, 666553200232321212580133, 18),
    (21252, 1304931822621354759074371, 40), (21768, 1540008433845204477778525, 15),
    (23674, 9979107556574879920648938, 81), (24469, 14704966884522484099014839, 97)]

private def rows16 : List (ℕ × ℤ) :=
  eraseSplits splits16

/-- Check the grouped gains and lower bounds against the certified cubic word. -/
private theorem check16 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 16 rows16 = true := by
  apply grouped_chunk_check _ _ splits16
  decide +kernel

/-- Lower bound for the unscaled contribution of the selected cells in this slice. -/
private theorem gain_chunk_16 : (29259544838911666523605835 : ℚ) ≤ refinedGainChunk 16 8 := by
  change (29259544838911666523605835 : ℚ) ≤ refinedGainChunk 16 rows16.length
  calc
    (29259544838911666523605835 : ℚ) ≤ (((rows16.map Prod.snd).sum : ℤ) : ℚ) := by decide +kernel
    _ ≤ refinedGainChunk 16 rows16.length :=
      @refined_gain_chunk_of_prefix CubicCert.cubicWord 16 rows16 cubic_word_eq check16

/-- Cell indices, integer lower bounds, and split positions for one group of eight. -/
private def splits24 : List (ℕ × ℤ × ℕ) :=
  [(26179, 38883471685395175531832643, 20), (26905, 109876234439395626505839834, 53),
    (29625, 912306525458957407572413137, 98), (30682, 1347675077844372334956321938, 113),
    (34453, 8546935432765208978696126461, 12), (35408, 24300450792706987897275444001, 33),
    (41115, 3641351428488516869595194891, 127), (44695, 3424235974439011496758905290104, 98)]

private def rows24 : List (ℕ × ℤ) :=
  eraseSplits splits24

/-- Check the grouped gains and lower bounds against the certified cubic word. -/
private theorem check24 :
    refinedGainChunkCheck (refinedControlsFromPrefix CubicCert.cubicWord) 24 rows24 = true := by
  apply grouped_chunk_check _ _ splits24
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
    (3463166632840712611841532124011 : ℚ) / (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℚ) ^ 2)) ≤
      refinedSplineMassGain := by
  rw [refined_spline_mass_gain_eq_chunk, refined_gain_chunk_add 0 16 16,
    refined_gain_chunk_add 0 8 8, refined_gain_chunk_add 16 8 8]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  refine
    le_trans ?_
      (add_le_add (add_le_add gain_chunk_0 gain_chunk_8) (add_le_add gain_chunk_16 gain_chunk_24))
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
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] using
    hreal

end PseudoPrime.PrimeTestBounds.MillerRabin
