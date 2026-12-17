/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaRatio

/-! # The common 1200-row gamma enclosure for FixedShort -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At lag zero use the opposite ratio endpoints for the factor 1-q.
Scale by 800 and divide outwards by the squared odd denominator. -/
def gammaFirst (j : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let d := (4 * j + 1) ^ 2
  (800 * (gammaScale - p.2) / d, (800 * (gammaScale - p.1)) ⌈/⌉ d)

/-- Starting from coefficient pair v, perform k outward products by p.
The case of a fixed pair allows a single suffix value in the table. -/
def gammaIter (p v : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => v
  | k + 1 => gammaMul (gammaIter p v k) p

/-- Both endpoints stay fixed after an update returns its input.
Induction on the number of remaining columns justifies early stopping. -/
theorem gamma_iter_fixed {p v : ℕ × ℕ} (h : gammaMul v p = v) (k : ℕ) : gammaIter p v k = v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gammaIter, ih, h]

/-- The scaled coefficient pair for rate j and lag k follows the same
integer recurrence for every input grid. -/
def gammaCell (j k : ℕ) : ℕ × ℕ :=
  let p := gammaRatioAt j
  gammaIter p (gammaFirst j p) k

private theorem gamma_first_lower (j : ℕ) :
    (gammaCell j 0).1 * (4 * j + 1) ^ 2 + 800 * (gammaRatioAt j).2 ≤ 800 * gammaScale := by
  have h := (gamma_ratio_valid j).1
  refine
    (Nat.add_le_add_right
          (Nat.div_mul_le_self (800 * (gammaScale - (gammaRatioAt j).2)) ((4 * j + 1) ^ 2)) _).trans
      ?_
  rw [← Nat.mul_add, Nat.sub_add_cancel h]

private theorem gamma_first_upper (j : ℕ) :
    800 * gammaScale ≤ (gammaCell j 0).2 * (4 * j + 1) ^ 2 + 800 * (gammaRatioAt j).1 := by
  rw [← Nat.sub_le_iff_le_add, ← Nat.mul_sub]
  exact gamma_ceil_mul _ (pow_pos (Nat.succ_pos _) _)

/-- Each actual cell encloses its exact scaled coefficient. End the row
one step after the requested lag, lowering that unused endpoint to zero
so the row certificate also covers a nonstationary last step. -/
theorem gamma_cell_valid (j k : ℕ) :
    gammaGridCoeff j k * gammaScale ∈ Set.Icc ((gammaCell j k).1 : ℝ) ((gammaCell j k).2 : ℝ) := by
  let l (i : ℕ) := if i ≤ k then (gammaCell j i).1 else 0
  have h :
    GammaGridRow j gammaScale (k + 1) (gammaRatioAt j).1 (gammaRatioAt j).2 l
      (fun i ↦ (gammaCell j i).2) := by
    refine
      ⟨by decide, (gamma_ratio_valid j).1, (gamma_ratio_valid j).2, ?_, gamma_first_upper j, ?_, ?_,
        ?_⟩
    · simpa only [l, ite_eq_left (Nat.zero_le k)] using gamma_first_lower j
    · intro i hi
      dsimp only [l]
      rw [ite_eq_left (Nat.le_of_lt_succ hi)]
      split
      · exact Nat.div_mul_le_self ((gammaCell j i).1 * (gammaRatioAt j).1) gammaScale
      · rw [zero_mul]
        exact Nat.zero_le _
    · intro i _
      exact gamma_ceil_mul ((gammaCell j i).2 * (gammaRatioAt j).2) (by decide : 0 < gammaScale)
    · exact ite_eq_right (Nat.not_succ_le_self k)
  simpa only [min_eq_left (Nat.le_succ k), l, ite_eq_left le_rfl] using h.bound k

/-- Integer column totals over J rates. The first and second coordinates
are respectively the lower and upper numerator at lag k. -/
def gammaColumn (J k : ℕ) : ℕ × ℕ :=
  ∑ j ∈ Finset.range J, gammaCell j k

/-- The common scaled table encloses all J-term coefficients through lag
M-1. Summing each coordinate separately avoids any sign assumption on drops. -/
theorem gamma_columns_valid (J M : ℕ) :
    GammaGridBounds J M (fun k ↦ ((gammaColumn J k).1 : ℝ) / gammaScale)
      (fun k ↦ ((gammaColumn J k).2 : ℝ) / gammaScale) := by
  intro k _
  have hp : (0 : ℝ) < gammaScale := Nat.cast_pos.mpr (by decide)
  simp only [Set.mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp, gammaColumn, Prod.fst_sum, Prod.snd_sum,
    Nat.cast_sum, Finset.sum_mul]
  exact
    ⟨Finset.sum_le_sum fun j _ ↦ (gamma_cell_valid j k).1,
      Finset.sum_le_sum fun j _ ↦ (gamma_cell_valid j k).2⟩

/-- For either grid length, the signed dot product with the certified
1200-row table and the uniform drop bound imply the desired mass margin. -/
theorem grid_gamma_margin {N : ℕ} {c : ℕ → ℝ} (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) {D U A : ℝ}
    (hD : 0 ≤ D) (hd : ∀ k < N, gridDrop N c k ≤ D)
    (ha :
      2 * U +
          3 *
            (-5.372169884 +
              (∑ k ∈ Finset.range N,
                gridDrop N c k *
                  (if 0 < gridDrop N c k then ((gammaColumn 1200 k).2 : ℝ) / gammaScale
                  else ((gammaColumn 1200 k).1 : ℝ) / gammaScale)) +
              200 * D / 4797) <
        A) :
    2 * U + 3 * compactEvenGamma (gridCorrelation N (1 / 100) c) < A := by
  exact (gamma_columns_valid 1200 N).margin le_rfl hc hD hd ha

end PseudoPrime.PrimeTestBounds.MillerRabin
