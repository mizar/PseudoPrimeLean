/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PackedMesh
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSeed

/-! # Packed integer verification on a uniform mesh -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Scale of one signed ordinate, offset by the same amount so
that every term can be stored as a natural number. -/
def sineUnit : ℕ :=
  2 ^ 96

/-- Read a single packed digit in integer units and
subtract the common offset before scaling to the real column. -/
noncomputable def sineSample (x j : ℕ) : ℝ :=
  (Analysis.meshDigit x j : ℝ) / (sineUnit : ℝ) - 1

/-- The two sides of the residual comparison represent
2c y₁ + 2PD and P(y₀+y₂) + (2c+4)D respectively. Here D is
the scale, P = 10²⁴ and each y includes the offset D. -/
def sineResidualCheck (n c x : ℕ) : Bool :=
  let u := Analysis.meshOnes n
  let a := 2 * c * (x >>> 200) + (2 * 10 ^ 24 * sineUnit) * u
  let b := 10 ^ 24 * (x + (x >>> 400)) + (2 * c * sineUnit + 4 * sineUnit) * u
  Analysis.meshFits (n + 2) (2 * sineUnit) x && Analysis.meshDiff n (8 * sineUnit) a b

/-- The digit capacity leaves headroom for both products and the
entire residual tolerance, even for the largest allowed cosine. -/
private theorem residual_capacity {a b : ℕ} (ha : a ≤ 2 * 10 ^ 24) (hb : b ≤ 4 * 10 ^ 24 * sineUnit)
    {y : ℕ} (hy : y ≤ 4 * sineUnit) : a * y + b + 8 * sineUnit ≤ Analysis.meshRadix 1 := by
  have h := Nat.mul_le_mul ha hy
  exact (Nat.add_le_add_right (Nat.add_le_add h hb) _).trans (by decide)

/-- Extracting a linear expression with a uniform constant commutes
with packing if every input digit is small enough. -/
private theorem residual_digit {a b n j x : ℕ} (hj : j < n) (ha : a ≤ 2 * 10 ^ 24)
    (hb : b ≤ 4 * 10 ^ 24 * sineUnit) (hx : ∀ i ≤ j, Analysis.meshDigit x i ≤ 4 * sineUnit) :
    Analysis.meshDigit (a * x + b * Analysis.meshOnes n) j = a * Analysis.meshDigit x j + b := by
  have he (i : ℕ) (hi : i ≤ j) :
    a * Analysis.meshDigit x i + b * Analysis.meshDigit (Analysis.meshOnes n) i <
      Analysis.meshRadix 1 := by
    have ht := Analysis.mesh_digit_const (hi.trans_lt hj) (by decide : 1 < Analysis.meshRadix 1)
    rw [one_mul] at ht
    rw [ht, mul_one]
    exact
      lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8 * sineUnit))
        (residual_capacity ha hb (hx i hi))
  have ht := Analysis.mesh_digit_const hj (by decide : 1 < Analysis.meshRadix 1)
  rw [one_mul] at ht
  rw [Analysis.mesh_digit_linear he, ht, mul_one]

/-- A shift by one or two places selects the next ordinate. -/
private theorem next_digit (x i k : ℕ) :
    Analysis.meshDigit (x >>> (200 * k)) i = Analysis.meshDigit x (i + k) := by
  rw [add_comm i k, Analysis.mesh_digit_shift, Analysis.meshRadix, Nat.shiftLeft_eq, one_mul,
    Nat.shiftRight_eq_div_pow]

/-- Adjacent terms two places apart may be added in parallel. -/
private theorem sum_next_digit {x n i : ℕ} (hx : ∀ k < n + 2, Analysis.meshDigit x k < 2 * sineUnit)
    (hi : i < n) :
    Analysis.meshDigit (x + (x >>> 400)) i = Analysis.meshDigit x i + Analysis.meshDigit x (i + 2) ∧
      Analysis.meshDigit (x + (x >>> 400)) i ≤ 4 * sineUnit := by
  have he (k : ℕ) (hk : k ≤ i) :
    Analysis.meshDigit x k + Analysis.meshDigit (x >>> 400) k ≤ 4 * sineUnit := by
    rw [next_digit x k 2]
    have hu := hk.trans_lt hi
    exact
      (Nat.add_le_add (hx k (hu.trans_le (Nat.le_add_right _ _))).le
            (hx (k + 2) (Nat.add_lt_add_right hu _)).le).trans
        (by decide)
  have hf (k : ℕ) (hk : k ≤ i) :
    1 * Analysis.meshDigit x k + 1 * Analysis.meshDigit (x >>> 400) k < Analysis.meshRadix 1 := by
    rw [one_mul, one_mul]
    exact (he k hk).trans_lt (by decide)
  have hd := Analysis.mesh_digit_linear hf
  simp only [one_mul] at hd
  rw [hd]
  exact ⟨by rw [next_digit x i 2], he i le_rfl⟩

/-- The packed test guarantees a signed local residual between
minus and plus four units after multiplication by 10²⁴. -/
private theorem residual_ineq {n c x j : ℕ} (hc : c ≤ 10 ^ 24) (h : sineResidualCheck n c x = true)
    (hj : j < n) :
    let y := Analysis.meshDigit x
    let a := 2 * c * y (j + 1) + 2 * 10 ^ 24 * sineUnit
    let b := 10 ^ 24 * (y j + y (j + 2)) + (2 * c * sineUnit + 4 * sineUnit)
    a ≤ b ∧ b < a + 8 * sineUnit := by
  have hx {j : ℕ} :=
    Analysis.mesh_fits_lt (j := j) (by decide : 0 < 2 * sineUnit)
      (by decide : 2 * sineUnit ≤ Analysis.meshRadix 1) (Bool.and_eq_true_iff.mp h).1
  have h1 : 2 * c ≤ 2 * 10 ^ 24 := Nat.mul_le_mul_left _ hc
  have h2 : 2 * 10 ^ 24 * sineUnit ≤ 4 * 10 ^ 24 * sineUnit := by decide
  have h3 : 2 * c * sineUnit + 4 * sineUnit ≤ 4 * 10 ^ 24 * sineUnit :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right sineUnit h1) _).trans (by decide)
  have hh (i : ℕ) (hi : i < n) : Analysis.meshDigit (x >>> 200) i ≤ 4 * sineUnit := by
    rw [next_digit x i 1]
    exact (hx (j := i + 1) (by linarith only [hi])).le.trans (by decide)
  have he (i : ℕ) (hi : i ≤ j) :=
    residual_digit (hi.trans_lt hj) h1 h2 (fun k hk ↦ hh k ((hk.trans hi).trans_lt hj))
  have hd := (Bool.and_eq_true_iff.mp h).2
  have ht :=
    Analysis.mesh_diff_bounds (by decide : 0 < 8 * sineUnit)
      (by decide : 8 * sineUnit ≤ Analysis.meshRadix 1) hd hj
      (by
        intro i hi
        rw [he i hi]
        exact residual_capacity h1 h2 (hh i (hi.trans_lt hj)))
  have hs (i : ℕ) (hi : i ≤ j) := sum_next_digit (x := x) (fun k hk ↦ hx hk) (hi.trans_lt hj)
  rw [he j le_rfl, next_digit x j 1,
    residual_digit hj (by decide : 10 ^ 24 ≤ 2 * 10 ^ 24) h3 (fun i hi ↦ (hs i hi).2),
    (hs j le_rfl).1] at ht
  exact ht

/-- A single mask check verifies all steps of a real-valued sine
column in the block within the required local error. -/
theorem sine_residual_le {n c x j : ℕ} (hc : c ≤ 10 ^ 24) (h : sineResidualCheck n c x = true)
    (hj : j < n) :
    |sineSample x (j + 2) - 2 * ((c : ℝ) / 10 ^ 24) * sineSample x (j + 1) + sineSample x j| ≤
      1 / 10 ^ 23 := by
  have he := residual_ineq hc h hj
  have hl := (Nat.cast_le (α := ℝ)).mpr he.1
  have hu := (Nat.cast_lt (α := ℝ)).mpr he.2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sineUnit] at hl hu
  simp only [sineSample, sineUnit, Nat.cast_pow, Nat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu]

/-- Lower and upper comparisons on a packed sum of 300 columns.
Drop the initial skip digits, which precede the interval of interest. -/
def sineSumCheck (n skip x : ℕ) : Bool :=
  let d := 885 * sineUnit / 1000
  let lo := (300 * sineUnit - d) * Analysis.meshOnes (n - skip)
  let hi := (300 * sineUnit + d) * Analysis.meshOnes (n - skip)
  let u := x >>> (200 * skip)
  Analysis.meshDiff (n - skip) (2 * sineUnit) lo u &&
    Analysis.meshDiff (n - skip) (2 * sineUnit) u hi

/-- Both comparisons hold placewise. The lower comparison also
ensures that there is headroom for the upper comparison. -/
private theorem sum_digit_bounds {n skip x j : ℕ} (h : sineSumCheck n skip x = true) (hs : skip ≤ j)
    (hj : j < n) :
    300 * sineUnit - 885 * sineUnit / 1000 ≤ Analysis.meshDigit x j ∧
      Analysis.meshDigit x j ≤ 300 * sineUnit + 885 * sineUnit / 1000 := by
  let u := x >>> (200 * skip)
  let l := 300 * sineUnit - 885 * sineUnit / 1000
  let r := 300 * sineUnit + 885 * sineUnit / 1000
  have hm : j - skip < n - skip := Nat.sub_lt_sub_right hs hj
  have hl (i : ℕ) (hi : i < n - skip) :
    l ≤ Analysis.meshDigit u i ∧ Analysis.meshDigit u i < l + 2 * sineUnit := by
    have he :=
      Analysis.mesh_diff_bounds (by decide : 0 < 2 * sineUnit)
        (by decide : 2 * sineUnit ≤ Analysis.meshRadix 1) (Bool.and_eq_true_iff.mp h).1 hi
        (by
          intro k hk
          rw [Analysis.mesh_digit_const (hk.trans_lt hi) (by decide : l < Analysis.meshRadix 1)]
          decide)
    rw [Analysis.mesh_digit_const hi (by decide : l < Analysis.meshRadix 1)] at he
    exact he
  have hu :=
    Analysis.mesh_diff_bounds (by decide : 0 < 2 * sineUnit)
      (by decide : 2 * sineUnit ≤ Analysis.meshRadix 1) (Bool.and_eq_true_iff.mp h).2 hm
      (by
        intro i hi
        exact (Nat.add_le_add_right (hl i (hi.trans_lt hm)).2.le _).trans (by decide))
  rw [Analysis.mesh_digit_const hm (by decide : r < Analysis.meshRadix 1)] at hu
  have he : Analysis.meshDigit u (j - skip) = Analysis.meshDigit x j := by
    rw [show u = _ from rfl, next_digit, Nat.sub_add_cancel hs]
  rw [← he]
  exact ⟨(hl _ hm).1, hu.1⟩

/-- Unpack the sum test and remove the 300 offsets. Each digit
bounds the sum of the signed samples before taking absolute values. -/
theorem sine_sum_le {n skip j : ℕ} (x : Fin 300 → ℕ)
    (hx : ∀ i, Analysis.meshFits (n + 2) (2 * sineUnit) (x i) = true)
    (h : sineSumCheck n skip (∑ i, x i) = true) (hs : skip ≤ j) (hj : j < n) :
    |∑ i, sineSample (x i) j| ≤ 0.885 := by
  have he := sum_digit_bounds h hs hj
  have hf :=
    Analysis.mesh_digit_sum Finset.univ x (j := j) (W := 2 * sineUnit)
      (by
        rw [Finset.card_univ, Fintype.card_fin]; decide)
      (fun i _ k hk ↦
        (Analysis.mesh_fits_lt (by decide) (by decide) (hx i)
            ((hk.trans_lt hj).trans_le (Nat.le_add_right _ _))).le)
  rw [hf] at he
  have hl := (Nat.cast_le (α := ℝ)).mpr he.1
  have hu := (Nat.cast_le (α := ℝ)).mpr he.2
  simp only [sineSample, Finset.sum_sub_distrib, ← Finset.sum_div, ← Nat.cast_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat, sineUnit,
    Nat.cast_pow]
  norm_num only [sineUnit] at hl hu
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
