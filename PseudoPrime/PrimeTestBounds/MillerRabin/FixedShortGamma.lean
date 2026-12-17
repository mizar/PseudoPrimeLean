/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLaplace
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaSpatial
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGammaTail

/-! # Gamma series and the first omitted rate for the FixedShort grid -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

variable {N J : ℕ} {c : ℕ → ℝ}

/-- The successive positive rates in the even gamma kernel's geometric
expansion. The first rate is one half and each step adds two. -/
noncomputable def gridGammaRate (j : ℕ) : ℝ :=
  1 / 2 + 2 * (j : ℝ)

/-- Twice the Laplace integral at the (j)th gamma rate, expressed by
Horner-ready coefficients and a single exponential argument. -/
noncomputable def gridGammaTerm (N : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  let r := gridGammaRate j
  let q := Real.exp (-r / 100)
  200 * (1 - q) / r ^ 2 * ∑ k ∈ Finset.range N, gridDrop N c k * q ^ k

private theorem grid_gamma_rate_pos (j : ℕ) : 0 < gridGammaRate j := by
  unfold gridGammaRate
  exact
    add_pos_of_pos_of_nonneg (by norm_num only) (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))

private theorem grid_gamma_term_integral (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (j : ℕ) :
    gridGammaTerm N c j =
      2 *
        (∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-(gridGammaRate j) * x) * (1 - gridCorrelation N (1 / 100) c x)) := by
  rw [grid_laplace hc (grid_gamma_rate_pos j)]
  unfold gridGammaTerm
  ring

private theorem grid_gamma_term_nonneg (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (j : ℕ) :
    0 ≤ gridGammaTerm N c j := by
  rw [grid_gamma_term_integral hc]
  apply mul_nonneg (by norm_num only)
  refine
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun y _ ↦
      mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr ?_)
  exact grid_correlation_le_one (by norm_num only) hc y

/-- A bound on the geometrically weighted differences suffices for all
omitted terms. It can depend on the ratio at the first omitted index. -/
def GridDropBound (N : ℕ) (c : ℕ → ℝ) (J : ℕ) (D : ℝ) : Prop :=
  ∀ q : ℝ,
    0 ≤ q →
      q ≤ Real.exp (-gridGammaRate J / 100) →
      (1 - q) * (∑ k ∈ Finset.range N, gridDrop N c k * q ^ k) ≤ D

/-- Any common nonnegative upper bound on the signed drops works.
Summing the geometric progression removes the dependence on its length. -/
theorem gridDropBound_of_le {D : ℝ} (hD : 0 ≤ D) (hd : ∀ k < N, gridDrop N c k ≤ D) (J : ℕ) :
    GridDropBound N c J D := by
  intro q hq hu
  have hq₁ : q ≤ 1 := hu.trans (Real.exp_le_one_iff.mpr (by linarith only [grid_gamma_rate_pos J]))
  have h :=
    Finset.sum_le_sum (s := Finset.range N) fun i hi ↦
      mul_le_mul_of_nonneg_right (hd i (Finset.mem_range.mp hi)) (pow_nonneg hq i)
  refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq₁)).trans ?_
  rw [← Finset.mul_sum, mul_comm, mul_assoc, geom_sum_mul_neg]
  exact mul_le_of_le_one_right hD (sub_le_self _ (pow_nonneg hq _))

private theorem grid_rate_step {j : ℕ} (hj : 1 ≤ j) :
    1 / gridGammaRate j ^ 2 ≤ 1 / (4 * (j : ℝ) - 3) - 1 / (4 * (j : ℝ) + 1) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ha : 0 < 4 * (j : ℝ) - 3 := by linarith only [hj']
  have hb : 0 < 4 * (j : ℝ) + 1 := by linarith only [ha]
  rw [div_sub_div _ _ ha.ne' hb.ne',
    div_le_div_iff₀ (sq_pos_of_pos (grid_gamma_rate_pos j)) (mul_pos ha hb)]
  unfold gridGammaRate
  linarith only [hj']

private theorem grid_tail_sum {D : ℝ} (hJ : 1 ≤ J) (hD : 0 ≤ D) (hd : GridDropBound N c J D)
    (m : ℕ) : ∑ i ∈ Finset.range m, gridGammaTerm N c (i + J) ≤ 200 * D / (4 * (J : ℝ) - 3) := by
  let a (i : ℕ) := 1 / (4 * ((i + J : ℕ) : ℝ) - 3)
  have hterm (i : ℕ) : gridGammaTerm N c (i + J) ≤ 200 * D * (a i - a (i + 1)) := by
    let r := gridGammaRate (i + J)
    let q := Real.exp (-r / 100)
    have hq : q ≤ Real.exp (-gridGammaRate J / 100) := by
      apply Real.exp_le_exp.mpr
      simp only [r, gridGammaRate, Nat.cast_add]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    have h := hd q (Real.exp_nonneg _) hq
    have hs : 1 / r ^ 2 ≤ a i - a (i + 1) := by
      have he : 4 * ((i + 1 + J : ℕ) : ℝ) - 3 = 4 * ((i + J : ℕ) : ℝ) + 1 := by
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      dsimp only [a]
      rw [he]
      exact grid_rate_step (hJ.trans (Nat.le_add_left J i))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num only) hD))
    refine
      le_trans ?_
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num only : (0 : ℝ) ≤ 200))
          (div_nonneg zero_le_one (sq_nonneg r)))
    unfold gridGammaTerm
    simp only [q, r]
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum (s := Finset.range m) fun i _ ↦ hterm i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hm : 0 ≤ a m := by
    simp only [a, Nat.cast_add]
    exact div_nonneg zero_le_one (by linarith only [hj, Nat.cast_nonneg (α := ℝ) m])
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ hm) (mul_nonneg (by norm_num only) hD)).trans ?_
  simp only [a, Nat.zero_add, ← mul_div_assoc, mul_one, le_refl]

private theorem grid_gamma_integrand_series (z : ℝ) {y : ℝ} (hy : 0 < y) :
    (∑' j : ℕ, Real.exp (-(gridGammaRate j) * y) * z) = refinedZetaGammaKernel y * z := by
  have hq : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hy])
  calc
    _ = ∑' j : ℕ, (Real.exp (-2 * y)) ^ j * (Real.exp (-y / 2) * z) := by
      apply tsum_congr
      intro j
      rw [gridGammaRate, show -(1 / 2 + 2 * (j : ℝ)) * y = (j : ℝ) * (-2 * y) + (-y / 2) by ring,
        Real.exp_add, Real.exp_natCast_mul, mul_assoc]
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_nonneg _) hq]
      unfold refinedZetaGammaKernel
      ring

/-- The exact even gamma correction is its central digamma baseline plus
the convergent series of the fixed staircase's Laplace integrals. -/
theorem grid_gamma_series (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2)
    (hsum : Summable (gridGammaTerm N c)) :
    compactEvenGamma (gridCorrelation N (1 / 100) c) =
      (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi +
        ∑' j : ℕ, gridGammaTerm N c j := by
  let f (j : ℕ) (y : ℝ) := Real.exp (-(gridGammaRate j) * y) * (1 - gridCorrelation N (1 / 100) c y)
  have hn (j : ℕ) : (∫ y in Set.Ioi (0 : ℝ), ‖f j y‖) = gridGammaTerm N c j / 2 := by
    rw [grid_gamma_term_integral hc, mul_div_cancel_left₀ _ (by norm_num only : (2 : ℝ) ≠ 0)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y _
    apply Real.norm_of_nonneg
    exact
      mul_nonneg (Real.exp_nonneg _)
        (sub_nonneg.mpr (grid_correlation_le_one (by norm_num only) hc y))
  have hs := (hsum.div_const 2).congr (fun j ↦ (hn j).symm)
  have h :=
    MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun j ↦ grid_laplace_integrable (grid_gamma_rate_pos j) N c) hs
  have hh : (0 : ℝ) < 1 / 100 := by norm_num only
  obtain ⟨K, hk, hf⟩ := grid_correlation_fourier_decay hh hc
  have hcont := grid_correlation_continuous N (1 / 100) c
  have hi :=
    hcont.integrable_of_hasCompactSupport (μ := MeasureTheory.volume)
      (grid_correlation_compact hh c)
  rw [compactEvenGamma,
    spline_gamma_pair_re_spatial (grid_correlation_even N (1 / 100) c) hcont
      (Complex.ofRealCLM.integrable_comp hi) hk hf,
    grid_correlation_origin _ hc, mul_one]
  congr 1
  rw [←
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun y hy ↦
        grid_gamma_integrand_series (1 - gridCorrelation N (1 / 100) c y) (Set.mem_Ioi.mp hy)),
    ← h, ← tsum_mul_left]
  exact tsum_congr fun j ↦ (grid_gamma_term_integral hc j).symm

/-- For positive energy and a drop bound starting at J ≥ 1, the gamma
correction is at most its baseline, J finite terms and 200 D / (4 J - 3).
A telescoping reciprocal majorant proves convergence and the tail estimate. -/
theorem grid_gamma_truncate (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) {D : ℝ} (hJ : 1 ≤ J)
    (hD : 0 ≤ D) (hd : GridDropBound N c J D) :
    compactEvenGamma (gridCorrelation N (1 / 100) c) ≤
      (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi +
        (∑ j ∈ Finset.range J, gridGammaTerm N c j) +
        200 * D / (4 * (J : ℝ) - 3) := by
  have hn (i : ℕ) := grid_gamma_term_nonneg hc (i + J)
  have hb := grid_tail_sum hJ hD hd
  have hs : Summable (gridGammaTerm N c) :=
    (summable_nat_add_iff J).mp (summable_of_sum_range_le hn hb)
  rw [grid_gamma_series hc hs, ← hs.sum_add_tsum_nat_add J, ← add_assoc]
  exact add_le_add_right (Real.tsum_le_of_sum_range_le hn hb) _

end PseudoPrime.PrimeTestBounds.MillerRabin
