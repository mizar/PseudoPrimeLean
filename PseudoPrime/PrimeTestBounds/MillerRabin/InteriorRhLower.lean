/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorIndexBound
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterInteriorReduced

/-! # Explicit RH lower estimate retaining the reciprocal-square-root term -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The explicit RH Chebyshev lower estimate for the width-eight principal
sum. The positive reciprocal-square-root contribution is retained. -/
@[expose]
public noncomputable def interiorRhLower (r : ℝ) : ℝ :=
  let z := Real.log r
  (100 - 8 * z) * r - (19 / 30 : ℝ) * (156 - 12 * z) * Real.sqrt r -
      (98717 / 12000 : ℝ) * (48 - 2 * z - Real.log 16) +
    59 / 5 +
    (1386 / 5 - (126 / 5 : ℝ) * z) / Real.sqrt r

/-- Under RH, the width-eight finite principal sum is bounded below by the
explicit Chebyshev primitive from 16 to r², including the reciprocal term. -/
public theorem interior_rh_lower_le (hRH : RiemannHypothesis) {r : ℝ} (hr : 4 ≤ r)
    (hlog : Real.log (r ^ 2) ≤ 16) :
    let K := LLS.PaperStatements.triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)
    interiorRhLower r ≤
      (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) (r ^ 2) m).re) +
        2 * (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) 1 m).re) := by
  have hr0 : 0 < r := by linarith only [hr]
  have hX : (16 : ℝ) ≤ r ^ 2 := by nlinarith only [hr, sq_nonneg (r - 4)]
  have hab :=
    quarter_interior_abel (a := 8) (X := r ^ 2) (by norm_num only) (by linarith only [hX])
      (by linarith only [hlog])
  let a : ℝ := 12 - Real.log (r ^ 2) / 4
  have hlow :=
    quarter_interior_integral_lower hRH (a := a) hX
      (by
        dsimp only [a]
        linarith only [hlog])
  rw [quarter_joint_integral_eq (by norm_num only) hX,
    intervalIntegral.integral_of_le (by linarith only [hX] : (1 : ℝ) ≤ r ^ 2)] at hlow
  have hcoef : 0 ≤ (48 - 2 * Real.log (r ^ 2)) * (r ^ 2) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (by linarith only [hlog]) (Real.rpow_nonneg (sq_nonneg r) _)
  have hbd := mul_le_mul_of_nonneg_left (LLS.PaperStatements.scaleOne_psi_lower hRH hX) hcoef
  have he (t : ℝ) :
    24 - Real.log (r ^ 2) / 2 + 1 - Real.log t / 2 = 2 * a + 1 - Real.log t / 2 := by
    dsimp only [a]
    ring
  norm_num only at hab
  simp only [he] at hab
  have hend := quarter_interior_endpoint (sq_pos_of_pos hr0)
  have hquarter : (r ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt r := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
    norm_num only [Real.sqrt_eq_rpow]
  have hquarterInv : (r ^ 2) ^ (-1 / 4 : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [neg_div, Real.rpow_neg (sq_nonneg r), hquarter]
  have h16 := quarter_joint_primitive_sixteen a
  dsimp only [a] at hab h16 hlow
  rw [Real.sqrt_sq hr0.le, hquarter, hquarterInv] at hend
  rw [hquarter] at hbd
  rw [Real.log_pow] at hab hlow hbd hend h16
  norm_num only [neg_div] at hab hlow hbd hend h16
  dsimp only [interiorRhLower]
  simp only [div_eq_mul_inv] at hab hlow hbd hend h16 ⊢
  linarith only [hab, hlow, hbd, hend, h16]

/-- At large subgroup index, a positive gap for the explicit RH lower
estimate forces a prime witness at most r² under GRH. -/
public theorem exists_reject_of_rh_gap {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hJ : 1 ≤ J)
    (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {r : ℝ} (hr : 4 ≤ r)
    (hlog : Real.log (r ^ 2) ≤ 16)
    (hgap :
      (32 - 2 * Real.log r) * Real.log n +
          (13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + 45000) / (J : ℝ) <
        interiorRhLower r) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  by_contra hnone
  have hr0 : 0 < r := by linarith only [hr]
  have hX : (1 : ℝ) ≤ r ^ 2 := by nlinarith only [hr, sq_nonneg (r - 4)]
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hJ)
  have hup := interior_principal_le hn ho hr0 hX hlog hJpos (Nat.cast_le.mpr hi) hg hnone
  exact (not_lt_of_ge ((interior_rh_lower_le hg.riemann hr hlog).trans hup)) hgap

end PseudoPrime.PrimeTestBounds.MillerRabin
