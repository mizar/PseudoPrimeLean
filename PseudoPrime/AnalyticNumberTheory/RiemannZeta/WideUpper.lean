/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBatch
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePacked

/-! # Reduced sine tests above log height 780 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Lower and upper comparisons on a packed sum of 160 columns.
Drop the initial skip digits, which precede the interval of interest. -/
def upperSumCheck (n skip x : ℕ) : Bool :=
  let d := 880 * sineUnit / 1000
  let lo := (160 * sineUnit - d) * Analysis.meshOnes (n - skip)
  let hi := (160 * sineUnit + d) * Analysis.meshOnes (n - skip)
  let u := x >>> (200 * skip)
  Analysis.meshDiff (n - skip) (2 * sineUnit) lo u &&
    Analysis.meshDiff (n - skip) (2 * sineUnit) u hi

/-- Both comparisons hold placewise. The lower comparison also
ensures that there is headroom for the upper comparison. -/
private theorem upper_sum_digit_bounds {n skip x j : ℕ} (h : upperSumCheck n skip x = true)
    (hs : skip ≤ j) (hj : j < n) :
    160 * sineUnit - 880 * sineUnit / 1000 ≤ Analysis.meshDigit x j ∧
      Analysis.meshDigit x j ≤ 160 * sineUnit + 880 * sineUnit / 1000 := by
  let u := x >>> (200 * skip)
  let l := 160 * sineUnit - 880 * sineUnit / 1000
  let r := 160 * sineUnit + 880 * sineUnit / 1000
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

/-- Unpack the sum test and remove the 160 offsets. Each digit
bounds the sum of the signed samples before taking absolute values. -/
theorem upper_sum_le {n skip j : ℕ} (x : Fin 160 → ℕ)
    (hx : ∀ i, Analysis.meshFits (n + 2) (2 * sineUnit) (x i) = true)
    (h : upperSumCheck n skip (∑ i, x i) = true) (hs : skip ≤ j) (hj : j < n) :
    |∑ i, sineSample (x i) j| ≤ 0.880 := by
  have he := upper_sum_digit_bounds h hs hj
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

/-- Embed the first 160 indices into the already certified table. -/
@[expose]
def upperIndex (i : Fin 160) : Fin 480 :=
  i.castLE (by decide)

/-- Check just the first 160 trajectories and their sum above 779. -/
def upperBatch (m : ℕ) : Bool :=
  let p := fun i ↦ wideParams (upperIndex i)
  (decide (∀ i, wideBlockTest (p i) m = true)) &&
    upperSumCheck 4096 (548416 - m * 4096) (∑ i, widePacked (p i) m)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
