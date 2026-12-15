/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairGamma
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStaircaseTest
import PseudoPrime.Analysis.GammaExpRationalBounds
import PseudoPrime.Analysis.IntegerIntervalComputed

/-! # Outward integer certificate for the 64-term gamma prefix -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Common denominator for the integer interval endpoints. -/
private def gammaScale : ℤ :=
  10 ^ 12

private theorem gamma_scale_pos : 0 < gammaScale := by decide

/-- Outward endpoints for the first exponential, `exp (-1/100)`. -/
private def gammaExpSeed : Analysis.IntegerInterval :=
  ⟨990049833749, 990049833750⟩

private theorem gamma_exp_seed_contains :
    gammaExpSeed.Contains gammaScale (Real.exp (-(1 / 100 : ℝ))) := by
  have hpos : (0 : ℚ) ≤ 1 / 100 := by norm_num only
  have hlo := Analysis.gamma_exp_taylor_lower_valid (n := 8) hpos (by norm_num only)
  have hhi := Analysis.gamma_exp_taylor_upper_valid hpos
  have hl : (990049833749 / 10 ^ 12 : ℚ) ≤ Analysis.gammaExpTaylorLower (1 / 100) 8 := by
    decide +kernel
  have hu : Analysis.gammaExpTaylorUpper (1 / 100) ≤ (990049833750 / 10 ^ 12 : ℚ) := by
    decide +kernel
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] at hlo hhi hl' hu'
  unfold Analysis.IntegerInterval.Contains
  norm_num only [gammaExpSeed, gammaScale, Int.cast_ofNat]
  exact ⟨hl'.trans hlo, hhi.trans hu'⟩

/-- Successive exponential arguments differ by the fourth power of the
seed. The same outward product rule supplies every enclosure. -/
private def gammaExpInterval : ℕ → Analysis.IntegerInterval
  | 0 => gammaExpSeed
  | j + 1 =>
    let s := Analysis.roundedProduct gammaScale gammaExpSeed gammaExpSeed
    Analysis.roundedProduct gammaScale (gammaExpInterval j) (Analysis.roundedProduct gammaScale s s)

private theorem gamma_exp_interval_contains (j : ℕ) :
    (gammaExpInterval j).Contains gammaScale (Real.exp (-quarterGammaRate j / 50)) := by
  let q := Real.exp (-(1 / 100 : ℝ))
  have hq (i : ℕ) : Real.exp (-quarterGammaRate i / 50) = q ^ (4 * i + 1) := by
    rw [← Real.exp_natCast_mul]
    unfold quarterGammaRate
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hq]
  induction j with
  | zero =>
    simpa only [gammaExpInterval, Nat.mul_zero, Nat.zero_add, pow_one] using gamma_exp_seed_contains
  | succ j
    ih =>
    have hs :=
      Analysis.roundedProduct_contains gamma_scale_pos gamma_exp_seed_contains
        gamma_exp_seed_contains
    have ht :=
      Analysis.roundedProduct_contains gamma_scale_pos ih
        (Analysis.roundedProduct_contains gamma_scale_pos hs hs)
    change (gammaExpInterval (j + 1)).Contains gammaScale (q ^ (4 * (j + 1) + 1))
    rw [show 4 * (j + 1) + 1 = (4 * j + 1) + 4 by ring, pow_add]
    rw [show q ^ 4 = (q * q) * (q * q) by ring]
    exact ht

/-- The exact numerator of a normalized drop, read from the checked cache. -/
private def gammaDropNumerator (k : ℕ) : ℤ :=
  (quarterLag k : ℤ) - (quarterLag (k + 1) : ℤ)

private theorem gamma_drop_eq (k : ℕ) :
    (quarterStairDrop k : ℝ) = (gammaDropNumerator k : ℝ) / (quarterLag 0 : ℝ) := by
  simp only [quarterStairDrop, quarter_knot_eq_lag, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
    sub_div, gammaDropNumerator, Int.cast_sub, Int.cast_natCast]

private theorem gamma_origin_pos : 0 < quarterLag 0 := by
  have h := quarter_lag_eq 0
  simp only [Nat.sub_zero, add_zero, ← pow_two] at h
  have h' := congrArg (fun n : ℤ ↦ (n : ℝ)) h
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_pow] at h'
  exact Nat.cast_pos.mp (h'.symm ▸ quarter_square_mass_pos)

/-- Multiply an upper endpoint by a nonnegative argument in `Q`.
The endpoint's sign selects the correct corner, and only the upper
rounded result is computed. -/
private def gammaMulUpper (Q : Analysis.IntegerInterval) (u : ℤ) : ℤ :=
  let z := (if 0 ≤ u then Q.upper else Q.lower) * u
  (Analysis.roundInterval gammaScale z z).upper

private theorem gamma_mul_upper_sound {Q : Analysis.IntegerInterval} {q x : ℝ} {u : ℤ}
    (hq : Q.Contains gammaScale q) (hqn : 0 ≤ q) (hx : x ≤ (u : ℝ) / gammaScale) :
    q * x ≤ (gammaMulUpper Q u : ℝ) / gammaScale := by
  let p := if 0 ≤ u then Q.upper else Q.lower
  have hp : q * ((u : ℝ) / gammaScale) ≤ ((p : ℝ) / gammaScale) * ((u : ℝ) / gammaScale) := by
    by_cases hu : 0 ≤ u
    · simp only [p, ite_eq_left hu]
      exact
        mul_le_mul_of_nonneg_right hq.2
          (div_nonneg (Int.cast_nonneg hu) (Int.cast_nonneg gamma_scale_pos.le))
    · simp only [p, ite_eq_right hu]
      exact
        mul_le_mul_of_nonpos_right hq.1
          (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (le_of_not_ge hu))
            (Int.cast_nonneg gamma_scale_pos.le))
  have hz :=
    (Analysis.round_corner (G := gammaScale) (l := p * u) (u := p * u) gamma_scale_pos le_rfl
        le_rfl).2
  have hzr : (p : ℝ) * (u : ℝ) ≤ (gammaMulUpper Q u : ℝ) * gammaScale := by exact_mod_cast hz
  have hg : (0 : ℝ) < gammaScale := Int.cast_pos.mpr gamma_scale_pos
  refine (mul_le_mul_of_nonneg_left hx hqn).trans (hp.trans ?_)
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hg hg) hg]
  exact (mul_le_mul_of_nonneg_right hzr hg.le).trans_eq (by ring)

/-- Evaluate a leaf of the drop polynomial with only upper endpoints.
Integers represent unscaled numerators. -/
private def gammaHorner (Q : Analysis.IntegerInterval) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, k => gammaDropNumerator k + gammaMulUpper Q (gammaHorner Q n (k + 1))

private theorem gamma_horner_contains {Q : Analysis.IntegerInterval} {q : ℝ}
    (hq : Q.Contains gammaScale q) (hqn : 0 ≤ q) (n k : ℕ) :
    (∑ i ∈ Finset.range n, ((gammaDropNumerator (k + i) : ℝ) / gammaScale) * q ^ i) ≤
      (gammaHorner Q n k : ℝ) / gammaScale := by
  induction n generalizing k with
  | zero =>
    simp only [gammaHorner, Finset.range_zero, Finset.sum_empty, Int.cast_zero, zero_div, le_refl]
  | succ n
    ih =>
    have he :
      (∑ i ∈ Finset.range (n + 1), ((gammaDropNumerator (k + i) : ℝ) / gammaScale) * q ^ i) =
        ((gammaDropNumerator k : ℝ) / gammaScale) +
          q *
            (∑ i ∈ Finset.range n,
              ((gammaDropNumerator (k + 1 + i) : ℝ) / gammaScale) * q ^ i) := by
      rw [Finset.sum_range_succ', add_zero, pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show k + (i + 1) = k + 1 + i by ac_rfl, pow_succ']
      ring
    rw [he, gammaHorner, Int.cast_add, add_div]
    exact add_le_add le_rfl (gamma_mul_upper_sound hq hqn (ih (k + 1)))

/-- Enclose the power of the exponential needed to join adjacent blocks.
The sequential multiplication is only used inside a short leaf block. -/
private def gammaPowerInterval (Q : Analysis.IntegerInterval) : ℕ → Analysis.IntegerInterval
  | 0 => ⟨gammaScale, gammaScale⟩
  | n + 1 => Analysis.roundedProduct gammaScale (gammaPowerInterval Q n) Q

private theorem gamma_power_contains {Q : Analysis.IntegerInterval} {q : ℝ}
    (hq : Q.Contains gammaScale q) (n : ℕ) :
    (gammaPowerInterval Q n).Contains gammaScale (q ^ n) := by
  induction n with
  | zero =>
    norm_num only [gammaPowerInterval, pow_zero, Analysis.IntegerInterval.Contains, gammaScale,
      Int.cast_ofNat, and_self]
  | succ n ih =>
    rw [pow_succ]
    exact Analysis.roundedProduct_contains gamma_scale_pos ih hq

/-- Split long polynomials into independent blocks. The first component
encloses `q^n`, so the second block can be shifted by the first block's
length. A balanced tree keeps kernel reduction depth proportional to
the number of levels plus the size of one leaf. -/
private def gammaHornerTree (Q : Analysis.IntegerInterval) :
    ℕ → ℕ → ℕ → Analysis.IntegerInterval × ℤ
  | 0, n, k => (gammaPowerInterval Q n, gammaHorner Q n k)
  | depth + 1, n, k =>
    let m := n / 2
    let L := gammaHornerTree Q depth m k
    let R := gammaHornerTree Q depth (n - m) (k + m)
    (Analysis.roundedProduct gammaScale L.1 R.1, L.2 + gammaMulUpper L.1 R.2)

private theorem gamma_tree_contains {Q : Analysis.IntegerInterval} {q : ℝ}
    (hq : Q.Contains gammaScale q) (hqn : 0 ≤ q) (depth n k : ℕ) :
    (gammaHornerTree Q depth n k).1.Contains gammaScale (q ^ n) ∧
      (∑ i ∈ Finset.range n, ((gammaDropNumerator (k + i) : ℝ) / gammaScale) * q ^ i) ≤
        ((gammaHornerTree Q depth n k).2 : ℝ) / gammaScale := by
  induction depth generalizing n k with
  | zero => exact ⟨gamma_power_contains hq n, gamma_horner_contains hq hqn n k⟩
  | succ depth ih =>
    let m := n / 2
    have hm : m ≤ n := Nat.div_le_self _ _
    have hl := ih m k
    have hr := ih (n - m) (k + m)
    have hpow : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
    have hsum :
      (∑ i ∈ Finset.range n, ((gammaDropNumerator (k + i) : ℝ) / gammaScale) * q ^ i) =
        (∑ i ∈ Finset.range m, ((gammaDropNumerator (k + i) : ℝ) / gammaScale) * q ^ i) +
          q ^ m *
            (∑ i ∈ Finset.range (n - m),
              ((gammaDropNumerator (k + m + i) : ℝ) / gammaScale) * q ^ i) := by
      have h :=
        Finset.sum_range_add (fun i ↦ ((gammaDropNumerator (k + i) : ℝ) / gammaScale) * q ^ i) m
          (n - m)
      rw [Nat.add_sub_of_le hm] at h
      rw [h, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show k + (m + i) = k + m + i by rw [Nat.add_assoc], pow_add]
      ring
    rw [hpow, hsum]
    refine ⟨Analysis.roundedProduct_contains gamma_scale_pos hl.1 hr.1, ?_⟩
    simp only [gammaHornerTree, Int.cast_add, add_div]
    exact add_le_add hl.2 (gamma_mul_upper_sound hl.1 (pow_nonneg hqn _) hr.2)

/-- Round the product of the drop polynomial and `1-q` outwards, then
restore the normalization of the test and divide by the squared rate. -/
private def gammaTermInterval (j : ℕ) : Analysis.IntegerInterval :=
  let Q := gammaExpInterval j
  let U : Analysis.IntegerInterval := ⟨gammaScale, gammaScale⟩
  let u := gammaMulUpper (U.add Q.neg) (gammaHornerTree Q 5 700 0).2
  (⟨u, u⟩ : Analysis.IntegerInterval).scaleRatio (400 * gammaScale)
    ((quarterLag 0 : ℤ) * (4 * (j : ℤ) + 1) ^ 2)

private theorem gamma_restore_scale {s g r : ℝ} (hs : s ≠ 0) (hg : g ≠ 0) (hr : r ≠ 0) (q a : ℝ) :
    100 * (1 - q) * (a / s) / r ^ 2 = 400 * g * ((1 - q) * (a / g)) / (s * (4 * r ^ 2)) := by
  rw [div_eq_div_iff (pow_ne_zero _ hr)
      (mul_ne_zero hs (mul_ne_zero (by norm_num only) (pow_ne_zero _ hr)))]
  rw [← mul_assoc _ s, mul_assoc _ (a / s) s, div_mul_cancel₀ _ hs, mul_assoc (400 : ℝ) g,
    mul_left_comm g, mul_div_cancel₀ _ hg]
  ring

private theorem gamma_term_interval_upper (j : ℕ) :
    quarterGammaTerm j ≤ ((gammaTermInterval j).upper : ℝ) / gammaScale := by
  let Q := gammaExpInterval j
  let q := Real.exp (-quarterGammaRate j / 50)
  have hq : Q.Contains gammaScale q := gamma_exp_interval_contains j
  have hu : (⟨gammaScale, gammaScale⟩ : Analysis.IntegerInterval).Contains gammaScale 1 := by
    norm_num only [gammaScale, Analysis.IntegerInterval.Contains, Int.cast_ofNat, and_self]
  have hq₁ : 0 ≤ 1 + -q := by
    rw [← sub_eq_add_neg, sub_nonneg]
    exact
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (quarter_gamma_rate_pos j).le)
          (by norm_num only))
  have h :=
    gamma_mul_upper_sound
      (Analysis.IntegerInterval.add_contains hu (Analysis.IntegerInterval.neg_contains hq)) hq₁
      (gamma_tree_contains hq (Real.exp_nonneg _) 5 700 0).2
  let u :=
    gammaMulUpper ((⟨gammaScale, gammaScale⟩ : Analysis.IntegerInterval).add Q.neg)
      (gammaHornerTree Q 5 700 0).2
  let den := (quarterLag 0 : ℤ) * (4 * (j : ℤ) + 1) ^ 2
  have hd : 0 < den := by
    have hS : (0 : ℤ) < quarterLag 0 := by exact Int.natCast_pos.mpr gamma_origin_pos
    dsimp only [den]
    exact
      mul_pos hS
        (sq_pos_of_pos
          (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num only) (Int.natCast_nonneg _))
            zero_lt_one))
  have hu' : (⟨u, u⟩ : Analysis.IntegerInterval).Contains gammaScale ((u : ℝ) / gammaScale) :=
    ⟨le_rfl, le_rfl⟩
  have he :=
    Analysis.IntegerInterval.scaleRatio_contains gamma_scale_pos hd hu' (p := 400 * gammaScale)
  have hmul : (0 : ℝ) ≤ ((400 * gammaScale : ℤ) : ℝ) := by
    exact Int.cast_nonneg (mul_nonneg (by norm_num only) gamma_scale_pos.le)
  refine
    (le_trans ?_
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hmul)
            (Int.cast_nonneg hd.le))).trans
      he.2
  change
    100 * (1 - q) / (quarterGammaRate j) ^ 2 *
        ∑ k ∈ Finset.range 700, (quarterStairDrop k : ℝ) * q ^ k ≤
      _
  simp only [den, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast, Nat.zero_add]
  rw [← sub_eq_add_neg,
    show (4 * (j : ℝ) + 1) ^ 2 = 4 * (quarterGammaRate j) ^ 2 by
      unfold quarterGammaRate; ring]
  simp only [gamma_drop_eq, div_mul_eq_mul_div, ← Finset.sum_div]
  exact
    (gamma_restore_scale (ne_of_gt (Nat.cast_pos.mpr gamma_origin_pos))
        (ne_of_gt (Int.cast_pos.mpr gamma_scale_pos)) (ne_of_gt (quarter_gamma_rate_pos j)) _ _).le

/-- The fixed-point enclosure of the 64-term finite gamma prefix
is at most 1.3262, as required by the analytic tail theorem. -/
private theorem quarter_stair_gamma_prefix_of_check
    (hcheck : (∑ j ∈ Finset.range 64, (gammaTermInterval j).upper) ≤ 1326200000000) :
    (∑ j ∈ Finset.range 64, quarterGammaTerm j) ≤ 1.3262 := by
  have h := Finset.sum_le_sum (s := Finset.range 64) (fun j _ ↦ gamma_term_interval_upper j)
  rw [← Finset.sum_div, ← Int.cast_sum] at h
  exact
    h.trans
      ((div_le_div_of_nonneg_right (Int.cast_le.mpr hcheck)
            (Int.cast_nonneg gamma_scale_pos.le)).trans_eq
        (by norm_num only [gammaScale]))

/-- Group eight consecutive outward endpoints into one kernel check.
Each check reduces independently and the sum proof uses only its bound. -/
private def gammaBlock (b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 8, (gammaTermInterval (8 * b + i)).upper

private def gammaBlockUpper (b : ℕ) : ℤ :=
  (#[1325314000000, 616000000, 117000000, 43000000, 21000000, 13000000, 8000000, 6000000] :
          Array ℤ)[b]?.getD
    0

private theorem gamma_block_zero : gammaBlock 0 ≤ gammaBlockUpper 0 := by decide +kernel

private theorem gamma_block_one : gammaBlock 1 ≤ gammaBlockUpper 1 := by decide +kernel

private theorem gamma_block_two : gammaBlock 2 ≤ gammaBlockUpper 2 := by decide +kernel

private theorem gamma_block_three : gammaBlock 3 ≤ gammaBlockUpper 3 := by decide +kernel

private theorem gamma_block_four : gammaBlock 4 ≤ gammaBlockUpper 4 := by decide +kernel

private theorem gamma_block_five : gammaBlock 5 ≤ gammaBlockUpper 5 := by decide +kernel

private theorem gamma_block_six : gammaBlock 6 ≤ gammaBlockUpper 6 := by decide +kernel

private theorem gamma_block_seven : gammaBlock 7 ≤ gammaBlockUpper 7 := by decide +kernel

private theorem gamma_block_le (b : Fin 8) : gammaBlock b ≤ gammaBlockUpper b := by
  fin_cases b
  · exact gamma_block_zero
  · exact gamma_block_one
  · exact gamma_block_two
  · exact gamma_block_three
  · exact gamma_block_four
  · exact gamma_block_five
  · exact gamma_block_six
  · exact gamma_block_seven

private theorem gamma_sum_blocks (n : ℕ) :
    (∑ j ∈ Finset.range (8 * n), (gammaTermInterval j).upper) =
      ∑ b ∈ Finset.range n, gammaBlock b := by
  induction n with
  | zero => simp only [Nat.mul_zero, Finset.sum_range_zero]
  | succ n ih =>
    simp only [Nat.mul_succ, Finset.sum_range_add, ih, gammaBlock, Finset.sum_range_one,
      Nat.add_zero]

/-- The fixed-point enclosure of the 64-term finite gamma prefix
is at most 1.3262, as required by the analytic tail theorem. -/
public theorem quarter_stair_gamma_prefix :
    (∑ j ∈ Finset.range 64, quarterGammaTerm j) ≤ 1.3262 := by
  apply quarter_stair_gamma_prefix_of_check
  rw [show 64 = 8 * 8 by decide, gamma_sum_blocks]
  exact
    (Finset.sum_le_sum fun b hb ↦ gamma_block_le ⟨b, Finset.mem_range.mp hb⟩).trans
      (by decide +kernel)

/-- The certified even gamma correction for the staircase used in the
quarter-square extension. The prefix and tail give the required upper bound. -/
public theorem quarter_stair_gamma_certified : compactEvenGamma quarterStairTest ≤ -4.0456001979 :=
  quarter_stair_gamma_of_sum quarter_stair_gamma_prefix

/-- The total prime-power mass bound now suffices for the scalar budget
in `quarter_stair_witness`, since the gamma term is certified above. -/
public theorem quarter_stair_budget_of_mass
    (hmass : (∑ m ∈ Finset.range 1202610, quarterStairWeight m) ≤ 655.7222738976) :
    3 * compactEvenGamma quarterStairTest + (∑ m ∈ Finset.range 1202610, quarterStairWeight m) ≤
      643.5854733039 := by
  linarith only [quarter_stair_gamma_certified, hmass]

end PseudoPrime.PrimeTestBounds.MillerRabin
