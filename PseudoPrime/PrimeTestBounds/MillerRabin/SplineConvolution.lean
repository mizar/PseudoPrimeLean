/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Integral convolution of the fixed staircase -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Grouping ordered cells by the sum of their indices gives exactly the
integer convolution coefficient. For a fixed sum, the first index ranges
over the interval in the coefficient definition. -/
private theorem spline_fiber_coeff {R : Type*} [CommSemiring R] (a : ℕ → R) (n k : ℕ) :
    (∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ij ↦ ij.1 + ij.2 = k),
        a ij.1 * a ij.2) =
      ∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i) := by
  refine Finset.sum_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    have hi' : ij.1 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' : ij.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact
      Finset.mem_Icc.mpr
        ⟨Nat.sub_le_of_le_add (he ▸ Nat.add_le_add_left hj' ij.1),
          le_min (he ▸ Nat.le_add_right ij.1 ij.2) hi'⟩
  · intro ij hij kl hkl h
    have hi := (Finset.mem_filter.mp hij).2
    have hk := (Finset.mem_filter.mp hkl).2
    exact Prod.ext h (Nat.add_left_cancel (h ▸ hi.trans hk.symm))
  · intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hk : i ≤ k := (le_min_iff.mp hhi).1
    have hni : i + (k - i) = k := Nat.add_sub_of_le hk
    exact
      ⟨(i, k - i),
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min_iff.mp hhi).2),
                Finset.mem_range.mpr
                  (Nat.lt_succ_of_le
                    (Nat.sub_le_of_le_add
                      (by exact (Nat.sub_le_iff_le_add.mp hlo).trans_eq (Nat.add_comm i n))))⟩,
            hni⟩,
        rfl⟩
  · intro ij hij
    rw [← (Finset.mem_filter.mp hij).2, Nat.add_sub_cancel_left]

/-- Squaring a base expansion groups products of digits by the sum of their
indices. The formula holds before any assumption about carries. -/
private theorem spline_packed_square (a : ℕ → ℕ) (B n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), a i * B ^ i) ^ 2 =
      ∑ k ∈ Finset.range (2 * n + 1),
        (∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i)) * B ^ k := by
  let P := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let f (ij : ℕ × ℕ) := ij.1 + ij.2
  have hm : (↑P : Set (ℕ × ℕ)).MapsTo f (Finset.range (2 * n + 1)) := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le
          (two_mul n ▸
            Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
              (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_product']
  calc
    _ = ∑ ij ∈ P, (a ij.1 * a ij.2) * B ^ f ij := by
      apply Finset.sum_congr rfl
      intro ij _
      dsimp only [f]
      rw [pow_add]
      ac_rfl
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ ij ∈ P.filter (fun ij ↦ f ij = k), a ij.1 * a ij.2 * B ^ k := by
          apply Finset.sum_congr rfl
          intro ij hij
          rw [(Finset.mem_filter.mp hij).2]
        _ = _ := by rw [← Finset.sum_mul, spline_fiber_coeff a]

/-- A carry-free base expansion exposes its coefficient by division and
remainder. This proof does not need to evaluate the digit list. -/
private theorem spline_packed_digit (d : ℕ → ℕ) {B n k : ℕ} (hB : 0 < B) (hk : k < n)
    (hd : ∀ i < n, d i < B) : (∑ i ∈ Finset.range n, d i * B ^ i) / B ^ k % B = d k := by
  induction n generalizing d k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    have hzero := hd 0 (Nat.zero_lt_succ _)
    have hstep :
      (∑ i ∈ Finset.range (n + 1), d i * B ^ i) =
        d 0 + B * ∑ i ∈ Finset.range n, d (i + 1) * B ^ i := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ac_rfl
    rw [hstep]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzero]
    | succ
      k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hzero,
        zero_add]
      exact
        ih (fun i ↦ d (i + 1)) (Nat.lt_of_succ_lt_succ hk)
          (fun i hi ↦ hd (i + 1) (Nat.succ_lt_succ hi))

/-- Extract the unsigned convolution coefficient from the packed square
whenever the products summed into each digit fit in the base. -/
private theorem spline_packed_conv (a : ℕ → ℕ) {B n k : ℕ} (hB : 0 < B) (hk : k < 2 * n + 1)
    (hcarry : ∀ j < 2 * n + 1, (∑ i ∈ Finset.Icc (j - n) (min j n), a i * a (j - i)) < B) :
    (∑ i ∈ Finset.range (n + 1), a i * B ^ i) ^ 2 / B ^ k % B =
      ∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i) := by
  rw [spline_packed_square]
  exact spline_packed_digit _ hB hk hcarry

/-- If all input digits are bounded by `M`, every convolution digit is at
most `(n + 1) * M²`, since a fiber uses at most one term per first index. -/
private theorem spline_packed_carry (a : ℕ → ℕ) {n M k : ℕ} (ha : ∀ i ≤ n, a i ≤ M) :
    (∑ i ∈ Finset.Icc (k - n) (min k n), a i * a (k - i)) ≤ (n + 1) * M ^ 2 := by
  let S := Finset.Icc (k - n) (min k n)
  have hs : S ⊆ Finset.range (n + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_min_iff.mp (Finset.mem_Icc.mp hi).2).2))
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  calc
    _ ≤ ∑ _i ∈ S, M ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
      rw [sq]
      exact
        Nat.mul_le_mul (ha i (le_min_iff.mp hr).2)
          (ha (k - i)
            (Nat.sub_le_of_le_add ((Nat.sub_le_iff_le_add.mp hl).trans_eq (Nat.add_comm i n))))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hc

/-- Unpack the signed convolution from the square of an offset sample
encoding. The two offset cross terms are removed by an integer sum. -/
private theorem signed_conv_from_packed (sample : ℕ → ℤ) {B M n k : ℕ} {offset : ℤ}
    (hk : k < 2 * n + 1) (hB : (n + 1) * M ^ 2 < B) (hlo : ∀ i < (n + 1), 0 ≤ sample i + offset)
    (hhi : ∀ i < (n + 1), (sample i + offset).toNat ≤ M) :
    let packed := ∑ i ∈ Finset.range (n + 1), (sample i + offset).toNat * B ^ i
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample i * sample (k - i)) =
      ((packed ^ 2 / B ^ k % B : ℕ) : ℤ) -
        ∑ i ∈ Finset.Icc (k - n) (min k n),
          (offset * (sample i + sample (k - i)) + offset ^ 2) := by
  let a (i : ℕ) := (sample i + offset).toNat
  have hcarry (j : ℕ) (_ : j < 2 * n + 1) :
    (∑ i ∈ Finset.Icc (j - n) (min j n), a i * a (j - i)) < B :=
    (spline_packed_carry a (fun i hi ↦ hhi i (Nat.lt_succ_of_le hi))).trans_lt hB
  have hd := spline_packed_conv a ((Nat.zero_le _).trans_lt hB) hk hcarry
  dsimp only
  change
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample i * sample (k - i)) =
      (((∑ i ∈ Finset.range (n + 1), a i * B ^ i) ^ 2 / B ^ k % B : ℕ) : ℤ) - _
  rw [hd, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  have hi' := Nat.lt_succ_of_le (le_min_iff.mp hr).2
  have hj' :=
    Nat.lt_succ_of_le
      (Nat.sub_le_of_le_add ((Nat.sub_le_iff_le_add.mp hl).trans_eq (Nat.add_comm i n)))
  dsimp only [a]
  rw [Nat.cast_mul, Int.toNat_of_nonneg (hlo i hi'), Int.toNat_of_nonneg (hlo (k - i) hj')]
  ring

/-- The involution exchanging the factors of a convolution preserves its
index interval. Thus both offset cross terms have the same sum. -/
private theorem spline_conv_reverse_sum (sample : ℕ → ℤ) (n k : ℕ) :
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample (k - i)) =
      ∑ i ∈ Finset.Icc (k - n) (min k n), sample i := by
  let S := Finset.Icc (k - n) (min k n)
  have hmem (i : ℕ) (hi : i ∈ S) : k - i ∈ S := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.sub_le_sub_left (le_min_iff.mp hr).2 _, le_min (Nat.sub_le _ _) ?_⟩
    exact Nat.sub_le_of_le_add ((Nat.sub_le_iff_le_add.mp hl).trans_eq (Nat.add_comm i n))
  have hinv (i : ℕ) (hi : i ∈ S) : k - (k - i) = i :=
    Nat.sub_sub_self ((le_min_iff.mp (Finset.mem_Icc.mp hi).2).1)
  exact Finset.sum_bij' (fun i _ ↦ k - i) (fun i _ ↦ k - i) hmem hmem hinv hinv (fun _ _ ↦ rfl)

/-- The sum over a closed sample interval equals the difference of the two
prefix sums ending immediately after its last and before its first index. -/
private theorem spline_sample_sum_prefix (sample : ℕ → ℤ) {l h : ℕ} (hl : l ≤ h + 1) :
    (∑ i ∈ Finset.Icc l h, sample i) =
      (∑ i ∈ Finset.range (h + 1), sample i) - ∑ i ∈ Finset.range l, sample i := by
  have he : Finset.range (h + 1) \ Finset.range l = Finset.Icc l h := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc, not_lt, Nat.lt_succ_iff]
    exact and_comm
  rw [← he, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff (Finset.range_mono hl)

/-- Recover a signed coefficient from the packed square with just two
prefix sum queries. Each ordered pair contributes the same offset square,
and the two linear offset terms agree by the exchange of its factors. -/
theorem signed_conv_from_packed_prefix (sample : ℕ → ℤ) {B M n k : ℕ} {offset : ℤ}
    (hk : k < 2 * n + 1) (hB : (n + 1) * M ^ 2 < B) (hlo : ∀ i < (n + 1), 0 ≤ sample i + offset)
    (hhi : ∀ i < (n + 1), (sample i + offset).toNat ≤ M) :
    let packed := ∑ i ∈ Finset.range (n + 1), (sample i + offset).toNat * B ^ i
    let l := k - n
    let h := min k n + 1
    (∑ i ∈ Finset.Icc (k - n) (min k n), sample i * sample (k - i)) =
      ((packed ^ 2 / B ^ k % B : ℕ) : ℤ) -
        (2 * offset * ((∑ i ∈ Finset.range h, sample i) - ∑ i ∈ Finset.range l, sample i) +
          ((h - l : ℕ) : ℤ) * offset ^ 2) := by
  have hl : k - n ≤ min k n + 1 := by
    refine (le_min (Nat.sub_le _ _) ?_).trans (Nat.le_succ _)
    apply Nat.sub_le_of_le_add
    exact (Nat.le_of_lt_succ hk).trans_eq (Nat.two_mul n)
  dsimp only
  rw [signed_conv_from_packed sample hk hB hlo hhi, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, spline_conv_reverse_sum sample n k, spline_sample_sum_prefix sample hl,
    Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  ring

/-- Reindex the pair sum by the center node of each triangular hat.
All terms in a fiber share their weight and sum to the convolution coefficient. -/
private theorem spline_regroup (sample : ℕ → ℤ) (n : ℕ) (W : ℕ → ℝ) :
    (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        ((sample ij.1 * sample ij.2 : ℤ) : ℝ) * W (ij.1 + ij.2 + 1)) =
      ∑ k ∈ Finset.range (2 * n + 3),
        (if k = 0 then 0
          else
            ((∑ i ∈ Finset.Icc (k - 1 - n) (min (k - 1) n), sample i * sample (k - 1 - i) : ℤ) :
              ℝ)) *
          W k := by
  let P := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let K := Finset.range (2 * n + 3)
  let node (ij : ℕ × ℕ) := ij.1 + ij.2 + 1
  have hm : (↑P : Set (ℕ × ℕ)).MapsTo node K := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have h :=
      Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    apply Finset.mem_range.mpr
    change ij.1 + ij.2 + 1 < 2 * n + 3
    rw [two_mul]
    exact (Nat.add_le_add_right h 1).trans_lt (Nat.add_lt_add_left (by decide) _)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (∑ ij ∈ P.filter (fun ij ↦ node ij = k), ((sample ij.1 * sample ij.2 : ℤ) : ℝ)) * W k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [show ij.1 + ij.2 + 1 = k from (Finset.mem_filter.mp hij).2]
    _ = _ := by
      cases k with
      | zero =>
        rw [ite_eq_left rfl, zero_mul]
        have hsum :
          (∑ ij ∈ P.filter (fun ij ↦ node ij = 0), ((sample ij.1 * sample ij.2 : ℤ) : ℝ)) = 0 := by
          apply Finset.sum_eq_zero
          intro ij hij
          exact (Nat.succ_ne_zero _ (Finset.mem_filter.mp hij).2).elim
        rw [hsum, zero_mul]
      | succ k =>
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, ← Int.cast_sum]
        have hf : P.filter (fun ij ↦ node ij = k.succ) = P.filter (fun ij ↦ ij.1 + ij.2 = k) :=
          Finset.filter_congr (fun _ _ ↦ Nat.succ_inj)
        rw [hf, spline_fiber_coeff sample]

/-- Group pairs of interior refined samples by their sum of indices.
The physical grid indices start at one, so their sum is two greater
than the convolution coefficient index. -/
theorem refined_spline_regroup (W : ℕ → ℝ) :
    (∑ i ∈ Finset.range 289279,
        ∑ j ∈ Finset.range 289279,
          ((refinedSplineSample (i + 1) * refinedSplineSample (j + 1) : ℤ) : ℝ) * W (i + j + 2)) =
      ∑ k ∈ Finset.range 578559,
        (if k = 0 then 0 else (refinedSplineConvCoeff (k - 1) : ℝ)) * W (k + 1) := by
  rw [←
    Finset.sum_product _ _
      (fun ij : ℕ × ℕ ↦
        ((refinedSplineSample (ij.1 + 1) * refinedSplineSample (ij.2 + 1) : ℤ) : ℝ) *
          W (ij.1 + ij.2 + 2))]
  exact spline_regroup (fun i ↦ refinedSplineSample (i + 1)) 289278 (fun k ↦ W (k + 1))

/-- Encode a finite sample prefix by Horner evaluation in ascending digit
order. The fold avoids computing a separate power of the base for each digit. -/
private def packSplineDigits (B n : ℕ) (d : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun i acc ↦ d i + B * acc) 0

/-- The Horner encoding equals the finite sum of digits times base powers. -/
private theorem pack_spline_digits_eq (B n : ℕ) (d : ℕ → ℕ) :
    packSplineDigits B n d = ∑ i ∈ Finset.range n, d i * B ^ i := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [packSplineDigits, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    change d 0 + B * packSplineDigits B n (fun i ↦ d (i + 1)) = _
    rw [ih, Finset.sum_range_succ', pow_zero, mul_one, add_comm (d 0), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ac_rfl

/-- Concatenate two little-endian sample blocks, shifting only the block
with larger indices. This lets checked packed blocks be combined arithmetically. -/
private theorem pack_spline_digits_append (B m n : ℕ) (d : ℕ → ℕ) :
    packSplineDigits B (m + n) d =
      packSplineDigits B m d + B ^ m * packSplineDigits B n (fun j ↦ d (m + j)) := by
  simp only [pack_spline_digits_eq]
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ac_rfl

/-- Pack base-`2^w` digits in a balanced tree. Leaves use Horner
evaluation, and each internal node shifts its upper half as one block. -/
private def packSplineTree (w : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, n, digit => packSplineDigits (2 ^ w) n digit
  | fuel + 1, n, digit =>
    let m := n / 2
    packSplineTree w fuel m digit +
      (packSplineTree w fuel (n - m) (fun i ↦ digit (m + i)) <<< (w * m))

/-- Balanced packing preserves the little-endian digit representation. -/
private theorem pack_spline_tree_eq (w fuel n : ℕ) (digit : ℕ → ℕ) :
    packSplineTree w fuel n digit = packSplineDigits (2 ^ w) n digit := by
  induction fuel generalizing n digit with
  | zero => rfl
  | succ fuel ih =>
    let m := n / 2
    have hm : m ≤ n := Nat.div_le_self _ _
    rw [packSplineTree]
    change
      packSplineTree w fuel m digit +
          (packSplineTree w fuel (n - m) (fun i ↦ digit (m + i)) <<< (w * m)) =
        _
    rw [ih, ih, Nat.shiftLeft_eq, pow_mul]
    rw [mul_comm (packSplineDigits (2 ^ w) (n - m) _), ← pack_spline_digits_append,
      Nat.add_sub_of_le hm]

end PseudoPrime.PrimeTestBounds.MillerRabin
