/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseCorrelation
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseCorrelation
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseTape
import all PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrApprox

/-! # Convert the packed coarse staircase to the small-lag mass bound -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The convolution of a vector with its reversal gives the lag product sum.
The lane bound prevents carry for every coefficient, including unused ones. -/
private theorem packed_reverse_lag {b n k M : ℕ} (f : Fin n → ℕ) (hk : k < n) (hM : ∀ i, f i ≤ M)
    (hb : (2 * n) * (M * M) < b) :
    let values := List.ofFn f
    (Nat.ofDigits b values * Nat.ofDigits b (List.ofFn fun i ↦ f i.rev)) / b ^ (n - 1 - k) % b =
      ∑ i : Fin (n - k),
        f ⟨i, i.isLt.trans_le (Nat.sub_le n k)⟩ * f ⟨k + i, Nat.add_lt_of_lt_sub' i.isLt⟩ := by
  dsimp only
  let R := fun j : Fin n ↦ f j.rev
  let P := Polynomial.ofFn n f
  let Q := Polynomial.ofFn n R
  have hn : 1 ≤ n := Nat.zero_lt_of_lt hk
  have hP := Polynomial.ofFn_natDegree_lt hn f
  have hQ := Polynomial.ofFn_natDegree_lt hn R
  have hm : (P * Q).natDegree < 2 * n :=
    Polynomial.natDegree_mul_le.trans_lt ((Nat.add_lt_add hP hQ).trans_eq (two_mul n).symm)
  have hp : ∀ i, P.coeff i ≤ M := fun i ↦ by
    by_cases hi : i < n
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt f hi]
      exact hM _
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge f (le_of_not_gt hi)]
      exact Nat.zero_le _
  have hq : ∀ i, Q.coeff i ≤ M := fun i ↦ by
    by_cases hi : i < n
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt R hi]
      exact hM _
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge R (le_of_not_gt hi)]
      exact Nat.zero_le _
  have hc : ∀ j < 2 * n, (P * Q).coeff j < b := by
    intro j hj
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ ≤ ∑ _ ∈ Finset.range (j + 1), M * M :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (hp i) (hq (j - i))
      _ ≤ (2 * n) * (M * M) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
      _ < b := hb
  let d := n - 1 - k
  have hd : d < n := (Nat.sub_le _ _).trans_lt (Nat.sub_lt hn (by decide))
  have hd2 : d < 2 * n :=
    hd.trans_le
      (by
        rw [two_mul]; exact Nat.le_add_right _ _)
  have he := packed_vector_mul_conv (Nat.zero_lt_of_lt hb) f R hm hc hd2
  change (Nat.ofDigits b (List.ofFn f) * Nat.ofDigits b (List.ofFn R)) / b ^ d % b = _
  rw [he, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hlen : d + 1 = n - k := by
    dsimp only [d]
    rw [Nat.sub_sub, Nat.add_comm 1 k, ← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk)]
  rw [show d.succ = n - k from hlen, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) < d + 1 := hlen.symm ▸ i.isLt
  have hi' : (i : ℕ) < n := i.isLt.trans_le (Nat.sub_le n k)
  have hrev : d - i < n := (Nat.sub_le _ _).trans_lt hd
  rw [Polynomial.ofFn_coeff_eq_val_of_lt f hi', Polynomial.ofFn_coeff_eq_val_of_lt R hrev]
  apply congrArg (f ⟨i, hi'⟩ * ·)
  apply congrArg f
  apply Fin.ext
  simp only [Fin.val_rev]
  have hdEq : d + k = n - 1 := Nat.sub_add_cancel (Nat.le_pred_of_lt hk)
  rw [Nat.add_comm (d - (i : ℕ)) 1, ← Nat.sub_sub, ← hdEq, Nat.add_comm d k,
    Nat.add_sub_assoc (Nat.sub_le d i), Nat.sub_sub_self (Nat.le_of_lt_succ hi)]

/-- Adding a nonnegative shift to each integer sample makes ordinary natural
digits usable. The packed coefficient differs from the signed lag by the
two window sums scaled by the shift and the square of the shift per pair. -/
private theorem packed_signed_lag {b n k M : ℕ} (f : Fin n → ℤ) (d : ℤ) (hk : k < n)
    (hn : ∀ i, 0 ≤ f i + d) (hM : ∀ i, (f i + d).toNat ≤ M) (hb : (2 * n) * (M * M) < b) :
    let g := fun i : Fin n ↦ (f i + d).toNat
    let a := fun i : Fin (n - k) ↦ f ⟨i, i.isLt.trans_le (Nat.sub_le n k)⟩
    let c := fun i : Fin (n - k) ↦ f ⟨k + i, Nat.add_lt_of_lt_sub' i.isLt⟩
    (((Nat.ofDigits b (List.ofFn g) * Nat.ofDigits b (List.ofFn fun i ↦ g i.rev)) /
              b ^ (n - 1 - k) %
            b :
          ℕ) :
        ℤ) =
      (∑ i : Fin (n - k), a i * c i) + d * (∑ i : Fin (n - k), (a i + c i)) +
        (n - k : ℕ) * d ^ 2 := by
  dsimp only
  have h :=
    congrArg (fun t : ℕ ↦ (t : ℤ)) (packed_reverse_lag (f := fun i ↦ (f i + d).toNat) hk hM hb)
  simp only [Nat.cast_sum, Nat.cast_mul, Int.toNat_of_nonneg (hn _)] at h
  refine h.trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hconst : ((n - k : ℕ) : ℤ) * d ^ 2 = ∑ _ : Fin (n - k), d ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sum a window in a base-2^128 packed word by taking a single residue.
The digit sum bound prevents wraparound. -/
private theorem packed_window_sum {n start count M : ℕ} (g : Fin n → ℕ) (hM : ∀ i, g i ≤ M)
    (hword : M < 2 ^ 128) (hlen : start + count ≤ n) (hSum : count * M < 2 ^ 128 - 1) :
    let word := Nat.ofDigits (2 ^ 128) (List.ofFn g)
    ((word >>> (128 * start)) &&& (2 ^ (128 * count) - 1)) % (2 ^ 128 - 1) =
      ∑ i : Fin count, g ⟨start + i, (Nat.add_lt_add_left i.isLt start).trans_le hlen⟩ := by
  dsimp only
  rw [packed_lane_window g (fun i ↦ (hM i).trans_lt hword) hlen, packed_lane_sum_mod, List.sum_ofFn,
    Nat.mod_eq_of_lt]
  refine lt_of_le_of_lt ?_ hSum
  calc
    _ ≤ ∑ _ : Fin count, M := Finset.sum_le_sum (fun i _ ↦ hM _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

private def packedWindowSum (word start count : ℕ) : ℕ :=
  ((word >>> (128 * start)) &&& (2 ^ (128 * count) - 1)) % (2 ^ 128 - 1)

private def lagFromWords (forward backward n k : ℕ) (d : ℤ) : ℤ :=
  ((forward * backward / (2 ^ 128) ^ (n - 1 - k) % (2 ^ 128) : ℕ) : ℤ) -
      d * ((packedWindowSum forward 0 (n - k) : ℤ) + packedWindowSum forward k (n - k)) +
    (n - k : ℕ) * d ^ 2

/-- The signed lag can be recovered from two packed words. The correction uses
the left and right windows of the forward word, so no prefix table is needed. -/
private theorem lag_from_words_eq {n k M : ℕ} (f : Fin n → ℤ) (d : ℤ) (hk : k < n)
    (hn : ∀ i, 0 ≤ f i + d) (hM : ∀ i, (f i + d).toNat ≤ M) (hword : M < 2 ^ 128)
    (hb : 2 * n * (M * M) < 2 ^ 128) (hs : n * M < 2 ^ 128 - 1) :
    let g := fun i : Fin n ↦ (f i + d).toNat
    lagFromWords (Nat.ofDigits (2 ^ 128) (List.ofFn g))
        (Nat.ofDigits (2 ^ 128) (List.ofFn fun i ↦ g i.rev)) n k d =
      ∑ i : Fin (n - k),
        f ⟨i, i.isLt.trans_le (Nat.sub_le n k)⟩ * f ⟨k + i, Nat.add_lt_of_lt_sub' i.isLt⟩ := by
  dsimp only
  unfold lagFromWords packedWindowSum
  have hsum := (Nat.mul_le_mul_right M (Nat.sub_le n k)).trans_lt hs
  have hL : 0 + (n - k) ≤ n := by simpa only [Nat.zero_add] using Nat.sub_le n k
  have hR : k + (n - k) ≤ n := (Nat.add_sub_of_le hk.le).le
  rw [packed_signed_lag f d hk hn hM hb]
  rw [packed_window_sum (start := 0) _ hM hword hL hsum,
    packed_window_sum (start := k) _ hM hword hR hsum]
  simp only [Nat.cast_sum, Int.toNat_of_nonneg (hn _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.zero_add]
  ring

private def meanRows : List (List ℤ) :=
  List.ofFn fun j : Fin 55 ↦ (decodedTape (packedTape j)).reverse

private def shiftDigit (x : ℤ) : ℕ :=
  (x + 10 ^ 15).toNat

private def packWide : List (List ℤ) → ℕ
  | [] => 0
  | row :: rows =>
    Nat.ofDigits (2 ^ 128) (row.map shiftDigit) + (2 ^ 128) ^ row.length * packWide rows

private theorem pack_wide_eq (rows : List (List ℤ)) :
    packWide rows = Nat.ofDigits (2 ^ 128) (rows.flatten.map shiftDigit) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [packWide, ih, List.flatten_cons, List.map_append, Nat.ofDigits_append, List.length_map]

private theorem reverse_row_flatten {α : Type*} (rows : List (List α)) :
    (rows.reverse.map List.reverse).flatten = rows.flatten.reverse := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.flatten_cons, List.reverse_append, ih]

private theorem reverse_of_fn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun j ↦ f j.rev) := by
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_ofFn]
  · intro i h₁ h₂
    simp only [List.getElem_reverse, List.getElem_ofFn]
    apply congrArg f
    apply Fin.ext
    simp only [List.length_ofFn, Fin.val_rev]
    rw [Nat.sub_sub, Nat.add_comm]

private theorem tape_list_at : certifiedMeans = List.ofFn (fun j : Fin 4520 ↦ coarseCellAt j) := by
  have hlen : certifiedMeans.length = 4520 :=
    (congrArg List.length (certified_means_eq)).trans List.length_ofFn
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intro j hj _
    rw [List.getElem_ofFn, coarseCellAt, List.getElem?_eq_getElem hj, Option.getD_some]

private def forwardMeanWord : ℕ :=
  packWide meanRows

private def backwardMeanWord : ℕ :=
  packWide (meanRows.reverse.map List.reverse)

private theorem forward_mean_word_eq :
    forwardMeanWord =
      Nat.ofDigits (2 ^ 128) (List.ofFn fun j : Fin 4520 ↦ shiftDigit (coarseCellAt j)) := by
  rw [forwardMeanWord, pack_wide_eq]
  change Nat.ofDigits (2 ^ 128) (certifiedMeans.map shiftDigit) = _
  rw [tape_list_at, List.map_ofFn]
  rfl

private theorem backward_mean_word_eq :
    backwardMeanWord =
      Nat.ofDigits (2 ^ 128) (List.ofFn fun j : Fin 4520 ↦ shiftDigit (coarseCellAt j.rev)) := by
  rw [backwardMeanWord, pack_wide_eq, reverse_row_flatten]
  change Nat.ofDigits (2 ^ 128) (certifiedMeans.reverse.map shiftDigit) = _
  rw [tape_list_at, reverse_of_fn, List.map_ofFn]
  rfl

/-- The signed lag at displacement k, obtained from two packed words. -/
private def computedMeanLag (k : ℕ) : ℤ :=
  lagFromWords forwardMeanWord backwardMeanWord 4520 k (10 ^ 15)

private theorem computed_mean_lag_eq {k : ℕ} (hk : k < 4520) :
    computedMeanLag k = ∑ i ∈ Finset.range (4520 - k), coarseCellAt i * coarseCellAt (i + k) := by
  rw [computedMeanLag, forward_mean_word_eq, backward_mean_word_eq]
  have hr :=
    lag_from_words_eq (f := fun i : Fin 4520 ↦ coarseCellAt i) (d := 10 ^ 15) hk
      (fun i ↦ (coarse_cell_digit_range i.isLt).1) (fun i ↦ (coarse_cell_digit_range i.isLt).2.le)
      (by decide) (by decide) (by decide)
  refine hr.trans ?_
  simp only [Nat.add_comm k]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The finite small-lag sum terminates at 2980. The upper bound is already
available and a rational positive Taylor sum gives the lower bound. -/
private theorem coarse_floor_exp_eight : ⌊Real.exp 8⌋₊ = 2980 := by
  have hq : (2980 : ℚ) ≤ ∑ i ∈ Finset.range 28, (8 : ℚ) ^ i / i.factorial := by decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr hq
  simp only [Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] at h
  have hf := Nat.le_floor (h.trans (Real.sum_le_exp_of_nonneg (by norm_num only) 28))
  exact le_antisymm small_floor_exp_eight hf

/-- Enclose the logarithm of a positive natural argument using the power of
two of exponent `log2 + 1` in the rational Taylor certificate. -/
private theorem coarse_log_bounds {n : ℕ} (hn : 0 < n) :
    (Analysis.rationalLogLower n (n.log2 + 1) 24 : ℝ) ≤ Real.log n ∧
      Real.log n ≤ (Analysis.rationalLogUpper n (n.log2 + 1) 24 : ℝ) := by
  have hpow : (n : ℚ) < (2 : ℚ) ^ (n.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hd : (0 : ℚ) < 2 ^ (n.log2 + 1) := pow_pos (by norm_num only) _
  have hu := (div_lt_one hd).mpr hpow
  have hl := div_pos hnq hd
  have ha : |1 - (n : ℚ) / 2 ^ (n.log2 + 1)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hu.le)]
    linarith only [hl]
  simpa only [Rat.cast_natCast] using Analysis.rationalLogBounds_sound hnq _ 24 ha

/-- The raw integer total of one coarse cell, before division by eight. -/
private def coarseCellTotal (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 8, finite027StairSample (8 * j + i)

/-- Integer lag product sum of the coarse cell totals. -/
private def coarseIntLag (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (4520 - k), coarseCellTotal i * coarseCellTotal (i + k)

private theorem coarse_real_lag (k : ℕ) :
    approxLag 4520 k finite027HeightMean = (coarseIntLag k : ℝ) / 64 := by
  unfold approxLag coarseIntLag
  simp only [Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [finite027HeightMean, coarseCellTotal, Int.cast_sum]
  ring

/-- A point between successive lag indices gives the linear interpolation
of the integer lag sums. The scale is the grid width and raw mean scale. -/
private theorem coarse_interpolate {k : ℕ} {t : ℝ} (hk : k < 4520) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    finite027CoarseCorrelation ((1 / 160) * ((k : ℝ) + t)) =
      ((1 - t) * (coarseIntLag k : ℝ) + t * (coarseIntLag (k + 1) : ℝ)) / (160 * 64 * 10 ^ 30) := by
  unfold finite027CoarseCorrelation
  rw [grid_raw_interpolate (by norm_num only) hk ht₀ ht₁, coarse_real_lag, coarse_real_lag]
  ring

private theorem affine_min_of_between {a b u v t : ℝ} (hu : u ≤ t) (hv : t ≤ v) :
    min ((1 - u) * a + u * b) ((1 - v) * a + v * b) ≤ (1 - t) * a + t * b := by
  by_cases hab : a ≤ b
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hab)]
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (le_of_not_ge hab))]

private noncomputable def coarseAffine (k : ℕ) (z : ℝ) : ℝ :=
  ((1 - (z - k)) * (coarseIntLag k : ℝ) + (z - k) * (coarseIntLag (k + 1) : ℝ)) /
    (160 * 64 * 10 ^ 30)

private theorem coarse_box_lower {k : ℕ} (hk : k < 4520) {lo hi x : ℝ} (h0 : (k : ℝ) ≤ lo)
    (hl : lo ≤ 160 * x) (hu : 160 * x ≤ hi) (h1 : hi ≤ (k : ℝ) + 1) :
    min (coarseAffine k lo) (coarseAffine k hi) ≤ finite027CoarseCorrelation x := by
  have ht0 : 0 ≤ 160 * x - (k : ℝ) := sub_nonneg.mpr (h0.trans hl)
  have ht1 : 160 * x - (k : ℝ) ≤ 1 := sub_le_iff_le_add.mpr ((hu.trans h1).trans_eq (add_comm _ _))
  have he : x = 1 / 160 * ((k : ℝ) + (160 * x - (k : ℝ))) := by ring
  rw [he, coarse_interpolate hk ht0 ht1]
  unfold coarseAffine
  have hm :=
    affine_min_of_between (a := (coarseIntLag k : ℝ)) (b := (coarseIntLag (k + 1) : ℝ))
      (sub_le_sub_right hl (k : ℝ)) (sub_le_sub_right hu (k : ℝ))
  rcases min_le_iff.mp hm with h | h
  · exact (min_le_left _ _).trans (div_le_div_of_nonneg_right h (by norm_num only))
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right h (by norm_num only))

private theorem coarse_sqrt_bounds (m : ℕ) :
    let r := (m * 100000000).sqrt
    (r : ℝ) / 10000 ≤ Real.sqrt m ∧ Real.sqrt m ≤ ((r : ℝ) + 1) / 10000 := by
  dsimp only
  let r := (m * 100000000).sqrt
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr₀ : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlow : (r : ℝ) ^ 2 ≤ (m : ℝ) * 100000000 := by exact_mod_cast Nat.sqrt_le' (m * 100000000)
  have hhigh : (m : ℝ) * 100000000 < ((r : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (m * 100000000)
  constructor
  · apply (sq_le_sq₀ (div_nonneg hr₀ (by norm_num only)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hmR]
    nlinarith only [hlow]
  · apply
      (sq_le_sq₀ (Real.sqrt_nonneg _)
          (div_nonneg (add_nonneg hr₀ zero_le_one) (by norm_num only))).mp
    rw [Real.sq_sqrt hmR]
    nlinarith only [hhigh]

/-- The rational lower weight uses the upper root, and the rational upper
weight uses the lower root. Both are for a prime-power input. -/
private theorem coarse_weight_bounds {m : ℕ} (hm : 0 < m) (hp : IsPrimePow m) :
    let p := m.minFac
    let r := (m * 100000000).sqrt
    let lo := Analysis.rationalLogLower p (p.log2 + 1) 24
    let hi := Analysis.rationalLogUpper p (p.log2 + 1) 24
    (lo : ℝ) / (((r : ℝ) + 1) / 10000) ≤ finite027SmallWeight m ∧
      finite027SmallWeight m ≤ (hi : ℝ) / ((r : ℝ) / 10000) := by
  dsimp only
  let p := m.minFac
  let r := (m * 100000000).sqrt
  have hlog := coarse_log_bounds (Nat.minFac_pos m)
  have hroot := coarse_sqrt_bounds m
  have hr : 0 < r := Nat.sqrt_pos.mpr (Nat.mul_pos hm (by decide))
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hlow : (0 : ℝ) < (r : ℝ) / 10000 := div_pos hrR (by norm_num only)
  have hpos : (0 : ℝ) < Real.sqrt m := hlow.trans_le hroot.1
  have hupper : (0 : ℝ) < ((r : ℝ) + 1) / 10000 := hpos.trans_le hroot.2
  have hlog₀ : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast Nat.minFac_pos m)
  rw [small_weight_as_sqrt hm, ArithmeticFunction.vonMangoldt_apply, ite_eq_left hp]
  exact
    ⟨(div_le_div_of_nonneg_right hlog.1 hupper.le).trans
        (div_le_div_of_nonneg_left hlog₀ hpos hroot.2),
      (div_le_div_of_nonneg_left hlog₀ hlow hroot.1).trans
        (div_le_div_of_nonneg_right hlog.2 hlow.le)⟩

private theorem weighted_lower {a x u v w : ℝ} (hx : a ≤ x) (hw : 0 ≤ w) (hlo : u ≤ w)
    (hhi : w ≤ v) : a * (if 0 ≤ a then u else v) ≤ x * w := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hx hw)
  by_cases h : 0 ≤ a
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left hlo h
  · rw [ite_eq_right h]
    exact mul_le_mul_of_nonpos_left hhi (le_of_not_ge h)

private theorem tape_lag_sound {k : ℕ} (hk : k < 4520) : computedMeanLag k = coarseIntLag k := by
  rw [computed_mean_lag_eq hk]
  unfold coarseIntLag coarseCellTotal
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hi' := h.trans_le (Nat.sub_le 4520 k)
  have hik : i + k < 4520 := by
    rw [Nat.add_comm]
    exact Nat.add_lt_of_lt_sub' h
  rw [coarse_cell_at_eq hi', coarse_cell_at_eq hik]

private def logLowerAt (m : ℕ) : ℚ :=
  Analysis.rationalLogLower m (m.log2 + 1) 24

private def logUpperAt (m : ℕ) : ℚ :=
  Analysis.rationalLogUpper m (m.log2 + 1) 24

private def sampleLagIndex (m : ℕ) : ℕ :=
  ⌊160 * logLowerAt m⌋₊

private def massBoxOk (m : ℕ) : Prop :=
  let k := sampleLagIndex m
  0 ≤ logLowerAt m ∧ 160 * logUpperAt m ≤ ((k + 1 : ℕ) : ℚ) ∧ k + 1 < 4520

private instance (m : ℕ) : Decidable (massBoxOk m) := by
  unfold massBoxOk
  infer_instance

private def ratCoarseAffine (k : ℕ) (z : ℚ) : ℚ :=
  ((1 - (z - k)) * (computedMeanLag k : ℚ) + (z - k) * (computedMeanLag (k + 1) : ℚ)) /
    (160 * 64 * 10 ^ 30)

private def ratCoarseLower (m : ℕ) : ℚ :=
  min (ratCoarseAffine (sampleLagIndex m) (160 * logLowerAt m))
    (ratCoarseAffine (sampleLagIndex m) (160 * logUpperAt m))

private theorem rat_coarse_affine_eq {k : ℕ} (hk : k + 1 < 4520) (z : ℚ) :
    (ratCoarseAffine k z : ℝ) = coarseAffine k (z : ℝ) := by
  simp only [ratCoarseAffine, coarseAffine, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one,
    tape_lag_sound ((Nat.lt_succ_self k).trans hk), tape_lag_sound hk]

private theorem rat_coarse_lower_le {m : ℕ} (hm : 0 < m) (hbox : massBoxOk m) :
    (ratCoarseLower m : ℝ) ≤ finite027CoarseCorrelation (Real.log m) := by
  obtain ⟨hl, hu, hk⟩ := hbox
  let k := sampleLagIndex m
  have hkl : (k : ℚ) ≤ 160 * logLowerAt m := Nat.floor_le (mul_nonneg (by norm_num only) hl)
  have hlog := coarse_log_bounds hm
  have h0 : (k : ℝ) ≤ 160 * (logLowerAt m : ℝ) := by exact_mod_cast hkl
  have h1 : 160 * (logUpperAt m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hu
  have hlR := mul_le_mul_of_nonneg_left hlog.1 (by norm_num only : (0 : ℝ) ≤ 160)
  have huR := mul_le_mul_of_nonneg_left hlog.2 (by norm_num only : (0 : ℝ) ≤ 160)
  simpa only [ratCoarseLower, Rat.cast_min, rat_coarse_affine_eq hk, Rat.cast_mul, Rat.cast_ofNat,
    k, logLowerAt, logUpperAt] using coarse_box_lower ((Nat.lt_succ_self k).trans hk) h0 hlR huR h1

private def coarseTick (m : ℕ) : ℤ :=
  if IsPrimePow m then
    let lower := ratCoarseLower m
    let r := (m * 100000000).sqrt
    let p := m.minFac
    let weight :=
      if 0 ≤ lower then logLowerAt p / (((r : ℚ) + 1) / 10000) else logUpperAt p / ((r : ℚ) / 10000)
    ⌊100000000 * (lower * weight)⌋
  else 0

private theorem coarse_tick_le {m : ℕ} (hm : 0 < m) (hbox : IsPrimePow m → massBoxOk m) :
    (coarseTick m : ℝ) / 100000000 ≤
      finite027CoarseCorrelation (Real.log m) * finite027SmallWeight m := by
  by_cases hp : IsPrimePow m
  · have hc := rat_coarse_lower_le hm (hbox hp)
    have hw := coarse_weight_bounds hm hp
    have hw₀ : 0 ≤ finite027SmallWeight m :=
      mul_nonneg (Real.exp_pos _).le
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    have ht := weighted_lower hc hw₀ hw.1 hw.2
    let l := ratCoarseLower m
    let r := (m * 100000000).sqrt
    let p := m.minFac
    let w : ℚ :=
      if 0 ≤ l then logLowerAt p / (((r : ℚ) + 1) / 10000) else logUpperAt p / ((r : ℚ) / 10000)
    have hfloorQ := Int.floor_le (100000000 * (l * w))
    have hfloorR : (⌊100000000 * (l * w)⌋ : ℤ) ≤ (100000000 * (l * w) : ℚ) := hfloorQ
    have hf := (Rat.cast_le (K := ℝ)).mpr hfloorR
    have hwcast :
      (w : ℝ) =
        if 0 ≤ (l : ℝ) then (logLowerAt p : ℝ) / (((r : ℝ) + 1) / 10000)
        else (logUpperAt p : ℝ) / ((r : ℝ) / 10000) := by
      by_cases hl : 0 ≤ l
      · have hr : 0 ≤ (l : ℝ) := by exact_mod_cast hl
        simp only [w, ite_eq_left hl, ite_eq_left hr, Rat.cast_div, Rat.cast_natCast, Rat.cast_add,
          Rat.cast_one, Rat.cast_ofNat]
      · have hr : ¬0 ≤ (l : ℝ) := fun h ↦ hl (by exact_mod_cast h)
        simp only [w, ite_eq_right hl, ite_eq_right hr, Rat.cast_div, Rat.cast_natCast,
          Rat.cast_ofNat]
    rw [coarseTick, ite_eq_left hp]
    change (⌊100000000 * (l * w)⌋ : ℝ) / 100000000 ≤ _
    apply (div_le_iff₀ (by norm_num only : (0 : ℝ) < 100000000)).mpr
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat, hwcast] at hf
    exact hf.trans ((mul_le_mul_of_nonneg_left ht (by norm_num only)).trans_eq (mul_comm _ _))
  · simp only [coarseTick, ite_eq_right hp, Int.cast_zero, zero_div, finite027SmallWeight,
      ArithmeticFunction.vonMangoldt_apply, mul_zero, le_refl]

/-- Every prime-power logarithm up to 2980 lies in its selected coarse cell.
This condition allows interval endpoints to be checked with rational arithmetic. -/
private def Finite027MassBoxes : Prop :=
  ∀ m ∈ Finset.Ioc 1 2980, IsPrimePow m → massBoxOk m

/-- Integer ticks on scale 10^8 for the weighted coarse small-lag mass. -/
private def finite027MassTicks : ℤ :=
  ∑ m ∈ Finset.Ioc 1 2980, coarseTick m

/-- The rational cell checks and a lower bound on the integer ticks imply the
real coarse mass bound required by the signed unshifted correction. -/
private theorem finite027_coarse_mass_of_ticks (hboxes : Finite027MassBoxes)
    (hticks : 2264300000 ≤ finite027MassTicks) :
    (22.643 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊,
        finite027CoarseCorrelation (Real.log m) * finite027SmallWeight m := by
  unfold finite027MassTicks at hticks
  rw [coarse_floor_exp_eight]
  calc
    _ ≤ ((∑ m ∈ Finset.Ioc 1 2980, coarseTick m : ℤ) : ℝ) / 100000000 := by
      have ht : (2264300000 : ℝ) ≤ ((∑ m ∈ Finset.Ioc 1 2980, coarseTick m : ℤ) : ℝ) := by
        exact_mod_cast hticks
      apply (le_div_iff₀ (by norm_num only)).mpr
      norm_num only
      exact ht
    _ ≤ _ := by
      rw [Int.cast_sum, Finset.sum_div]
      exact
        Finset.sum_le_sum fun m hm ↦
          coarse_tick_le (zero_lt_one.trans (Finset.mem_Ioc.mp hm).1) (hboxes m hm)

private def coarseBlockTicks (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 331, coarseTick (2 + (331 * j + i))

private def coarseBlockTarget (j : ℕ) : ℤ :=
  (#[1587009932, 219670962, 118220107, 92197778, 65863270, 53495001, 49507323, 38165759,
          40527062])[j]?.getD
    0

private def coarseBlockBoxes (j : ℕ) : Bool :=
  (List.range 331).all fun i ↦
    let m := 2 + (331 * j + i)
    if IsPrimePow m then decide (massBoxOk m) else true

private def CoarseBlockVerified (j : Fin 9) : Prop :=
  coarseBlockBoxes j = true ∧ coarseBlockTicks j = coarseBlockTarget j

private instance (j : Fin 9) : Decidable (CoarseBlockVerified j) := by
  unfold CoarseBlockVerified
  infer_instance

private theorem coarse_block_0 : CoarseBlockVerified 0 := by decide +kernel

private theorem coarse_block_1 : CoarseBlockVerified 1 := by decide +kernel

private theorem coarse_block_2 : CoarseBlockVerified 2 := by decide +kernel

private theorem coarse_block_3 : CoarseBlockVerified 3 := by decide +kernel

private theorem coarse_block_4 : CoarseBlockVerified 4 := by decide +kernel

private theorem coarse_block_5 : CoarseBlockVerified 5 := by decide +kernel

private theorem coarse_block_6 : CoarseBlockVerified 6 := by decide +kernel

private theorem coarse_block_7 : CoarseBlockVerified 7 := by decide +kernel

private theorem coarse_block_8 : CoarseBlockVerified 8 := by decide +kernel

private theorem coarse_blocks_verified (j : Fin 9) : CoarseBlockVerified j := by
  fin_cases j
  · exact coarse_block_0
  · exact coarse_block_1
  · exact coarse_block_2
  · exact coarse_block_3
  · exact coarse_block_4
  · exact coarse_block_5
  · exact coarse_block_6
  · exact coarse_block_7
  · exact coarse_block_8

private theorem mass_boxes_of_blocks (hblocks : ∀ j : Fin 9, CoarseBlockVerified j) :
    ∀ m ∈ Finset.Ioc 1 2980, IsPrimePow m → massBoxOk m := by
  intro m hm hp
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
  let u := m - 2
  let j := u / 331
  let r := u % 331
  have hm₂ : 2 ≤ m := Nat.succ_le_of_lt hmlo
  have hu : u < 2979 := (Nat.sub_lt_iff_lt_add hm₂).mpr (Nat.lt_succ_of_le hmhi)
  have hj : j < 9 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 331)).mpr hu
  have hr : r < 331 := Nat.mod_lt _ (by decide)
  have he : 2 + (331 * j + r) = m := by
    dsimp only [j, r, u]
    rw [Nat.div_add_mod, Nat.add_sub_of_le hm₂]
  have hc := (hblocks ⟨j, hj⟩).1
  change coarseBlockBoxes j = true at hc
  unfold coarseBlockBoxes at hc
  have h := List.all_eq_true.mp hc r (List.mem_range.mpr hr)
  rw [he, ite_eq_left hp, decide_eq_true_eq] at h
  exact h

private theorem mass_ticks_of_blocks (hblocks : ∀ j : Fin 9, CoarseBlockVerified j) :
    (2264300000 : ℤ) ≤ ∑ m ∈ Finset.Ioc 1 2980, coarseTick m := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
  change _ ≤ ∑ i ∈ Finset.range (9 * 331), coarseTick (2 + i)
  rw [sum_range_blocks]
  simp only [Nat.mul_comm _ 331]
  change _ ≤ ∑ j ∈ Finset.range 9, coarseBlockTicks j
  have he :
    (∑ j ∈ Finset.range 9, coarseBlockTicks j) = ∑ j ∈ Finset.range 9, coarseBlockTarget j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hblocks ⟨j, Finset.mem_range.mp hj⟩).2
  rw [he]
  decide +kernel

/-- The weighted coarse staircase mass through logarithm eight is at least 22.643.
The nine kernel checks cover all prime powers up to the exact cutoff 2980,
using two rational endpoints in each occupied coarse cell. -/
public theorem finite027_coarse_mass :
    (22.643 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊,
        finite027CoarseCorrelation (Real.log m) * finite027SmallWeight m :=
  finite027_coarse_mass_of_ticks (mass_boxes_of_blocks coarse_blocks_verified)
    (mass_ticks_of_blocks coarse_blocks_verified)

end PseudoPrime.PrimeTestBounds.MillerRabin
