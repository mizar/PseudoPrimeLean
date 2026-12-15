/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStaircaseTest
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStaircaseTest
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGammaTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import PseudoPrime.Analysis.QuadraticDecaySeries
import PseudoPrime.AnalyticNumberTheory.Gamma.GammaNodeRationalCertificate
import PseudoPrime.Analysis.GammaExpRationalBounds

/-! # Laplace expansion of the finite quarter test's gamma correction -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed drop in the normalized test across one logarithmic cell.
The Laplace expansion weights this drop by the exponential at the left knot. -/
def quarterStairDrop (k : ℕ) : ℚ :=
  quarterStairKnot k - quarterStairKnot (k + 1)

private theorem quarter_knot_zero : quarterStairKnot 0 = 1 := by
  have h := quarter_stair_test_cell (by decide : 0 < 700) (t := 0) le_rfl zero_le_one
  simp only [Nat.cast_zero, add_zero, zero_div, sub_zero, one_mul, zero_mul] at h
  have h0 := quarter_stair_test_regular.2.2.2.1
  exact Rat.cast_injective (α := ℝ) (by rw [Rat.cast_one, ← h, h0])

private theorem quarter_knot_last : quarterStairKnot 700 = 0 := by
  simp only [quarterStairKnot, Nat.sub_self, Finset.range_zero, Finset.sum_empty, Int.cast_zero,
    zero_div]

/-- Integrate an affine function against a decaying exponential. The
boundary term and the derivative term are written separately so that the
boundary terms telescope over adjacent cells. -/
private theorem stair_exp_affine {r : ℝ} (hr : r ≠ 0) (a b v s : ℝ) :
    (∫ x in a..b, Real.exp (-r * x) * (v + s * (x - a))) =
      Real.exp (-r * a) * v / r - Real.exp (-r * b) * (v + s * (b - a)) / r +
        s * (Real.exp (-r * a) - Real.exp (-r * b)) / r ^ 2 := by
  have hd (x : ℝ) :
    HasDerivAt (fun y ↦ -(Real.exp (-r * y) * (v + s * (y - a) + s / r)) / r)
      (Real.exp (-r * x) * (v + s * (x - a))) x := by
    have he := ((hasDerivAt_id x).const_mul (-r)).exp
    have hf := (((hasDerivAt_id x).sub_const a).const_mul s).const_add v
    convert ((he.mul (hf.add_const (s / r))).neg.div_const r) using 1
    · rfl
    · simp only [id_eq, mul_one]
      rw [eq_div_iff hr]
      simp only [div_eq_mul_inv]
      linear_combination -(Real.exp (-r * x) * s) * mul_inv_cancel₀ hr
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-r * x) * (v + s * (x - a))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hc.intervalIntegrable a b)]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- The fixed Laplace integrand is integrable on the half-line. The
normalized test is between zero and one, so the pure exponential dominates. -/
private theorem quarter_laplace_integrable {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun x ↦ Real.exp (-r * x) * (1 - quarterStairTest x))
      (Set.Ioi 0) := by
  obtain ⟨_, hc, _, _, hnn, _, _, _, _, _⟩ := quarter_stair_test_regular
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-r * x) * (1 - quarterStairTest x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_const.sub hc)
  refine
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mono' hcont.aestronglyMeasurable
      (MeasureTheory.ae_restrict_iff' measurableSet_Ioi |>.mpr ?_)
  filter_upwards with y hy
  have hle : quarterStairTest y ≤ 1 :=
    grid_correlation_le_one (by norm_num only) quarter_square_mass_pos y
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hle))]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (sub_le_self _ (hnn y))

private theorem exp_quarter_grid (r : ℝ) (k : ℕ) :
    Real.exp (-r * ((k : ℝ) / 50)) = (Real.exp (-r / 50)) ^ k := by
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

private theorem quarter_laplace_cell {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k < 700) :
    let q := Real.exp (-r / 50)
    let V (i : ℕ) := (1 - (quarterStairKnot i : ℝ)) * q ^ i / r
    (∫ x in (k : ℝ) / 50..((k + 1 : ℕ) : ℝ) / 50, Real.exp (-r * x) * (1 - quarterStairTest x)) =
      V k - V (k + 1) + 50 * (1 - q) / r ^ 2 * ((quarterStairDrop k : ℝ) * q ^ k) := by
  intro q V
  let a := (k : ℝ) / 50
  let b := ((k + 1 : ℕ) : ℝ) / 50
  let v := 1 - (quarterStairKnot k : ℝ)
  let s := 50 * (quarterStairDrop k : ℝ)
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (by norm_num only)
  have hwidth : b - a = 1 / 50 := by
    dsimp only [a, b]; rw [Nat.cast_succ]; ring
  have hV : v + s * (b - a) = 1 - (quarterStairKnot (k + 1) : ℝ) := by
    rw [hwidth]
    simp only [v, s, quarterStairDrop, Rat.cast_sub]
    ring
  have he :
    (∫ x in a..b, Real.exp (-r * x) * (1 - quarterStairTest x)) =
      ∫ x in a..b, Real.exp (-r * x) * (v + s * (x - a)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    let t := 50 * x - k
    have hx₀ : 0 ≤ t := by
      dsimp only [t, a] at hx ⊢; linarith only [hx.1]
    have hx₁ : t ≤ 1 := by
      have h := hx.2
      dsimp only [b] at h
      rw [Nat.cast_succ] at h
      dsimp only [t]
      linarith only [h]
    have h := quarter_stair_test_cell hk hx₀ hx₁
    rw [show ((k : ℝ) + t) / 50 = x by
        dsimp only [t]; ring] at h
    change Real.exp (-r * x) * (1 - quarterStairTest x) = Real.exp (-r * x) * (v + s * (x - a))
    rw [h]
    congr 1
    simp only [s, v, a, t, quarterStairDrop, Rat.cast_sub]
    ring
  rw [he, stair_exp_affine hr.ne', hV]
  simp only [V, a, b, exp_quarter_grid]
  change
    _ =
      (1 - (quarterStairKnot k : ℝ)) * q ^ k / r -
          (1 - (quarterStairKnot (k + 1) : ℝ)) * q ^ (k + 1) / r +
        50 * (1 - q) / r ^ 2 * ((quarterStairDrop k : ℝ) * q ^ k)
  simp only [q, v, s, pow_succ]
  ring

/-- The Laplace integral of one minus the test is a degree-699 polynomial
in `exp (-r/50)`, times the explicit cell-width factor. The boundary
terms telescope, and the last one cancels the pure exponential tail. -/
theorem quarter_stair_laplace {r : ℝ} (hr : 0 < r) :
    let q := Real.exp (-r / 50)
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) * (1 - quarterStairTest x)) =
      50 * (1 - q) / r ^ 2 * ∑ k ∈ Finset.range 700, (quarterStairDrop k : ℝ) * q ^ k := by
  intro q
  let F (x : ℝ) := Real.exp (-r * x) * (1 - quarterStairTest x)
  let a (k : ℕ) := (k : ℝ) / 50
  let V (k : ℕ) := (1 - (quarterStairKnot k : ℝ)) * q ^ k / r
  have hcont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub quarter_stair_test_regular.2.1)
  have hsum :=
    intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := 700) (μ := MeasureTheory.volume)
      (fun k _ ↦ hcont.intervalIntegrable (a k) (a (k + 1)))
  have htail : (∫ x in Set.Ioi (a 700), F x) = q ^ 700 / r := by
    have he : (∫ x in Set.Ioi (a 700), F x) = ∫ x in Set.Ioi (a 700), Real.exp (-r * x) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have h := (by norm_num only [a] : (14 : ℝ) = a 700) ▸ (Set.mem_Ioi.mp hx)
      simp only [F, quarter_stair_test_regular.2.2.2.2.2.1 x (h.trans_le (le_abs_self x)), sub_zero,
        mul_one]
    rw [he, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
    simp only [a, exp_quarter_grid, neg_div_neg_eq, q]
  have h0 : a 0 = 0 := by norm_num only [a]
  have hboundary : 0 ≤ a 700 := by norm_num only [a]
  rw [h0, intervalIntegral.integral_of_le hboundary] at hsum
  have hparts := intervalIntegral.integral_Ioi_sub_Ioi (quarter_laplace_integrable hr) hboundary
  change
    (∫ x in Set.Ioi (0 : ℝ), F x) - (∫ x in Set.Ioi (a 700), F x) = (∫ x in 0..a 700, F x) at hparts
  rw [intervalIntegral.integral_of_le hboundary] at hparts
  rw [← hsum, htail] at hparts
  have hcell :
    ∀ k ∈ Finset.range 700,
      (∫ x in a k..a (k + 1), F x) =
        V k - V (k + 1) + 50 * (1 - q) / r ^ 2 * ((quarterStairDrop k : ℝ) * q ^ k) :=
    fun k hk ↦ quarter_laplace_cell hr (Finset.mem_range.mp hk)
  rw [Finset.sum_congr rfl hcell, Finset.sum_add_distrib, Finset.sum_range_sub', ←
    Finset.mul_sum] at hparts
  simp only [V, quarter_knot_zero, quarter_knot_last, Rat.cast_one, Rat.cast_zero, sub_self,
    zero_mul, zero_div, sub_zero, one_mul] at hparts
  exact (sub_eq_iff_eq_add.mp hparts).trans (by ring)

/-- The successive positive rates in the even gamma kernel's geometric
expansion. The first rate is one half and each step adds two. -/
noncomputable def quarterGammaRate (j : ℕ) : ℝ :=
  1 / 2 + 2 * (j : ℝ)

/-- Twice the Laplace integral at the (j)th gamma rate, expressed by
Horner-ready coefficients and a single exponential argument. -/
noncomputable def quarterGammaTerm (j : ℕ) : ℝ :=
  let r := quarterGammaRate j
  let q := Real.exp (-r / 50)
  100 * (1 - q) / r ^ 2 * ∑ k ∈ Finset.range 700, (quarterStairDrop k : ℝ) * q ^ k

private theorem quarter_gamma_rate_pos (j : ℕ) : 0 < quarterGammaRate j := by
  unfold quarterGammaRate
  exact
    add_pos_of_pos_of_nonneg (by norm_num only) (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))

private theorem quarter_gamma_term_integral (j : ℕ) :
    quarterGammaTerm j =
      2 *
        (∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-(quarterGammaRate j) * x) * (1 - quarterStairTest x)) := by
  rw [quarter_stair_laplace (quarter_gamma_rate_pos j)]
  unfold quarterGammaTerm
  ring

private theorem quarter_gamma_term_nonneg (j : ℕ) : 0 ≤ quarterGammaTerm j := by
  rw [quarter_gamma_term_integral]
  apply mul_nonneg (by norm_num only)
  refine
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun y _ ↦
      mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr ?_)
  exact grid_correlation_le_one (by norm_num only) quarter_square_mass_pos y

/-- Isolate the first grid drop before bounding the remaining drops by
`D`. Multiplying by `1-q` eliminates the geometric series denominator. -/
theorem quarter_drop_polynomial_le {q D : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hD₀ : 0 ≤ D)
    (hD : ∀ k < 700, (quarterStairDrop k : ℝ) ≤ D) :
    (1 - q) * (∑ k ∈ Finset.range 700, (quarterStairDrop k : ℝ) * q ^ k) ≤
      (quarterStairDrop 0 : ℝ) + (D - (quarterStairDrop 0 : ℝ)) * q := by
  rw [show (700 : ℕ) = 699 + 1 by decide, Finset.sum_range_succ', pow_zero, mul_one]
  have hb :=
    Finset.sum_le_sum (s := Finset.range 699) fun i hi ↦
      mul_le_mul_of_nonneg_right (hD (i + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hi)))
        (pow_nonneg hq₀ (i + 1))
  rw [show (∑ i ∈ Finset.range 699, D * q ^ (i + 1)) = (D * q) * (∑ i ∈ Finset.range 699, q ^ i) by
      simp only [pow_succ', ← mul_assoc, Finset.mul_sum]] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq₁)
  have hgeom : (1 - q) * ((D * q) * (∑ i ∈ Finset.range 699, q ^ i)) = D * q * (1 - q ^ 699) := by
    rw [show
        (1 - q) * ((D * q) * (∑ i ∈ Finset.range 699, q ^ i)) =
          D * q * ((∑ i ∈ Finset.range 699, q ^ i) * (1 - q))
        by ring,
      geom_sum_mul_neg]
  have hle : D * q * (1 - q ^ 699) ≤ D * q :=
    mul_le_of_le_one_right (mul_nonneg hD₀ hq₀) (sub_le_self _ (pow_nonneg hq₀ _))
  rw [hgeom] at hmul
  nlinarith only [hmul, hle]

private theorem quarter_gamma_term_le {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ k < 700, (quarterStairDrop k : ℝ) ≤ D) (j : ℕ) :
    quarterGammaTerm j ≤
      100 *
          ((quarterStairDrop 0 : ℝ) +
            (D - (quarterStairDrop 0 : ℝ)) * Real.exp (-quarterGammaRate j / 50)) /
        (quarterGammaRate j) ^ 2 := by
  let r := quarterGammaRate j
  let q := Real.exp (-r / 50)
  have hq : q ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (quarter_gamma_rate_pos j).le)
        (by norm_num only))
  have h := quarter_drop_polynomial_le (Real.exp_nonneg _) hq hD₀ hD
  change 100 * (1 - q) / r ^ 2 * (∑ k ∈ Finset.range 700, (quarterStairDrop k : ℝ) * q ^ k) ≤ _
  rw [show
      100 * (1 - q) / r ^ 2 * (∑ k ∈ Finset.range 700, (quarterStairDrop k : ℝ) * q ^ k) =
        100 * ((1 - q) * (∑ k ∈ Finset.range 700, (quarterStairDrop k : ℝ) * q ^ k)) / r ^ 2
      by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num only)) (sq_nonneg _)

private theorem quarter_gamma_rate_recip_summable :
    Summable (fun j : ℕ ↦ 1 / (quarterGammaRate j) ^ 2) := by
  have hp := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hs := ((summable_nat_add_iff 1).mpr hp).mul_left (4 : ℝ)
  apply Summable.of_nonneg_of_le (fun j ↦ div_nonneg zero_le_one (sq_nonneg _)) _ hs
  intro j
  rw [Nat.cast_succ, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (sq_pos_of_pos (quarter_gamma_rate_pos j))
      (sq_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))]
  unfold quarterGammaRate
  nlinarith only [Nat.cast_nonneg (α := ℝ) j]

private theorem quarter_gamma_term_summable {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ k < 700, (quarterStairDrop k : ℝ) ≤ D) : Summable quarterGammaTerm := by
  apply
    Summable.of_nonneg_of_le quarter_gamma_term_nonneg _
      (quarter_gamma_rate_recip_summable.mul_left (100 * D))
  intro j
  have h0 := hD 0 (by decide)
  have hq : Real.exp (-quarterGammaRate j / 50) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [quarter_gamma_rate_pos j])
  refine (quarter_gamma_term_le hD₀ hD j).trans ?_
  rw [← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := mul_le_of_le_one_right (sub_nonneg.mpr h0) hq
  linarith only [h]

private theorem quarter_gamma_integrand_series {y : ℝ} (hy : 0 < y) :
    (∑' j : ℕ, Real.exp (-(quarterGammaRate j) * y) * (1 - quarterStairTest y)) =
      refinedZetaGammaKernel y * (1 - quarterStairTest y) := by
  have hq : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hy])
  calc
    _ = ∑' j : ℕ, (Real.exp (-2 * y)) ^ j * (Real.exp (-y / 2) * (1 - quarterStairTest y)) := by
      apply tsum_congr
      intro j
      rw [quarterGammaRate, show -(1 / 2 + 2 * (j : ℝ)) * y = (j : ℝ) * (-2 * y) + (-y / 2) by ring,
        Real.exp_add, Real.exp_natCast_mul, mul_assoc]
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_nonneg _) hq]
      unfold refinedZetaGammaKernel
      ring

/-- The exact even gamma correction is its central digamma baseline plus
the convergent series of the fixed staircase's Laplace integrals. -/
theorem quarter_stair_gamma_series {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ k < 700, (quarterStairDrop k : ℝ) ≤ D) :
    compactEvenGamma quarterStairTest =
      (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi + ∑' j : ℕ, quarterGammaTerm j := by
  let f (j : ℕ) (y : ℝ) := Real.exp (-(quarterGammaRate j) * y) * (1 - quarterStairTest y)
  have hn (j : ℕ) : (∫ y in Set.Ioi (0 : ℝ), ‖f j y‖) = quarterGammaTerm j / 2 := by
    rw [quarter_gamma_term_integral, mul_div_cancel_left₀ _ (by norm_num only : (2 : ℝ) ≠ 0)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y _
    apply Real.norm_of_nonneg
    exact
      mul_nonneg (Real.exp_nonneg _)
        (sub_nonneg.mpr (grid_correlation_le_one (by norm_num only) quarter_square_mass_pos y))
  have hs := ((quarter_gamma_term_summable hD₀ hD).div_const 2).congr (fun j ↦ (hn j).symm)
  have h :=
    MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun j ↦ quarter_laplace_integrable (quarter_gamma_rate_pos j)) hs
  rw [quarter_stair_gamma_spatial]
  congr 1
  rw [←
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun y hy ↦ quarter_gamma_integrand_series (Set.mem_Ioi.mp hy)),
    ← h, ← tsum_mul_left]
  exact tsum_congr fun j ↦ (quarter_gamma_term_integral j).symm

private theorem quarter_gamma_recip_tail {J : ℕ} (hJ : 2 ≤ J) :
    (∑' j : ℕ, 1 / (quarterGammaRate (j + J)) ^ 2) ≤ 1 / (4 * ((J : ℝ) - 1)) := by
  let N := J - 1
  have hN : 1 ≤ N := Nat.le_sub_of_add_le hJ
  have hNJ : N + 1 = J := Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans hJ)
  have hNr : (N : ℝ) = (J : ℝ) - 1 := by
    dsimp only [N]
    rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans hJ), Nat.cast_one]
  have hs : Summable (fun j : ℕ ↦ ((j + N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
    simpa only [Nat.add_assoc] using
      (summable_nat_add_iff (N + 1)).mpr
        (Real.summable_nat_rpow.mpr (by norm_num only : (-(2 : ℝ)) < -1))
  have hle (j : ℕ) :
    1 / (quarterGammaRate (j + J)) ^ 2 ≤ (1 / 4 : ℝ) * ((j + N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    rw [Nat.add_assoc, hNJ, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, ← one_div,
      one_div_mul_one_div]
    have hpos : (0 : ℝ) < (j + J : ℕ) :=
      Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le (hJ.trans (Nat.le_add_left J j)))
    rw [div_le_div_iff₀ (sq_pos_of_pos (quarter_gamma_rate_pos _))
        (mul_pos (by norm_num only) (sq_pos_of_pos hpos)),
      one_mul, one_mul]
    unfold quarterGammaRate
    nlinarith only [hpos.le]
  have hsum :=
    Summable.tsum_le_tsum hle ((summable_nat_add_iff J).mpr quarter_gamma_rate_recip_summable)
      (hs.mul_left (1 / 4))
  rw [tsum_mul_left] at hsum
  refine
    hsum.trans
      ((mul_le_mul_of_nonneg_left (Analysis.tsum_nat_inverse_quadratic_tail_le N hN)
            (by norm_num only : (0 : ℝ) ≤ 1 / 4)).trans_eq
        ?_)
  rw [hNr, one_div_mul_one_div]

/-- The gamma correction is bounded by any checked partial sum plus a
scalar tail. Only the first drop, a common upper bound on the other
drops, and the exponential at the first omitted rate enter the tail. -/
theorem quarter_stair_gamma_truncate {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ k < 700, (quarterStairDrop k : ℝ) ≤ D) {J : ℕ} (hJ : 2 ≤ J) :
    let B :=
      (quarterStairDrop 0 : ℝ) +
        (D - (quarterStairDrop 0 : ℝ)) * Real.exp (-quarterGammaRate J / 50)
    compactEvenGamma quarterStairTest ≤
      (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi +
        (∑ j ∈ Finset.range J, quarterGammaTerm j) +
        100 * B / (4 * ((J : ℝ) - 1)) := by
  intro B
  have hs := quarter_gamma_term_summable hD₀ hD
  have hb : 0 ≤ 100 * B := by
    have h := (quarter_gamma_term_nonneg J).trans (quarter_gamma_term_le hD₀ hD J)
    simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos (quarter_gamma_rate_pos J))).mp h
  have hterm (j : ℕ) :
    quarterGammaTerm (j + J) ≤ (100 * B) * (1 / (quarterGammaRate (j + J)) ^ 2) := by
    have hrate : quarterGammaRate J ≤ quarterGammaRate (j + J) := by
      unfold quarterGammaRate
      rw [Nat.cast_add]
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    have hq :=
      Real.exp_le_exp.mpr
        (show -quarterGammaRate (j + J) / 50 ≤ -quarterGammaRate J / 50 by linarith only [hrate])
    have hd := hD 0 (by decide)
    have h := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hd)
    refine (quarter_gamma_term_le hD₀ hD (j + J)).trans ?_
    rw [← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    dsimp only [B]
    linarith only [h]
  have hinv := (summable_nat_add_iff J).mpr quarter_gamma_rate_recip_summable
  have htail :=
    Summable.tsum_le_tsum hterm ((summable_nat_add_iff J).mpr hs) (hinv.mul_left (100 * B))
  rw [tsum_mul_left] at htail
  have htail' := htail.trans (mul_le_mul_of_nonneg_left (quarter_gamma_recip_tail hJ) hb)
  rw [quarter_stair_gamma_series hD₀ hD, ← hs.sum_add_tsum_nat_add J]
  rw [← mul_div_assoc, mul_one] at htail'
  linarith only [htail']

private theorem quarter_gamma_baseline :
    (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi ≤ -5.372169884 := by
  let s : ℂ := ((1 / 4 : ℝ) : ℂ)
  have hs : 0 < s.re := by norm_num only [s, Complex.ofReal_re]
  have he :=
    congrArg Complex.re
      (Complex.digamma_apply_add_one s (AnalyticNumberTheory.Gamma.not_neg_nat_of_re_pos hs))
  have hs' : s + 1 = ((5 / 4 : ℚ) : ℂ) := by
    simp only [s, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Rat.cast_div,
      Rat.cast_ofNat]
    ring
  have hi : (s⁻¹).re = 4 := by
    rw [show s = ((1 / 4 : ℝ) : ℂ) from rfl, ← Complex.ofReal_inv, Complex.ofReal_re]
    norm_num only
  rw [hs', Complex.add_re, hi] at he
  have hψ :=
    (AnalyticNumberTheory.Gamma.rationalDigammaIntervalCheck_sound
        (show
          AnalyticNumberTheory.Gamma.rationalDigammaIntervalCheck (5 / 4) 128 7 12 (-22747 / 100000)
              (-22744 / 100000) =
            true
          by decide +kernel)).2
  have hπ := AnalyticNumberTheory.Gamma.gamma_log_pi_bounds.1
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at hψ hπ
  change (Complex.digamma s).re - Real.log Real.pi ≤ _
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at he
  linarith only [he, hψ, hπ]

private theorem quarter_gamma_exp64_le : Real.exp (-quarterGammaRate 64 / 50) ≤ 0.07654 := by
  have h := Analysis.gamma_exp_taylor_upper_valid (by norm_num only : (0 : ℚ) ≤ 257 / 100)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hq : Analysis.gammaExpTaylorUpper (257 / 100) ≤ (7654 / 100000 : ℚ) := by decide +kernel
  have hq' := (Rat.cast_le (K := ℝ)).mpr hq
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hq'
  rw [show -quarterGammaRate 64 / 50 = -(257 / 100 : ℝ) by
      norm_num only [quarterGammaRate, Nat.cast_ofNat]]
  exact h.trans (hq'.trans_eq (by norm_num only))

/-- The 64-term comparison proves the gamma upper bound used by the
quarter extension once the rational drops and weighted prefix are checked.
The central digamma term and the quantitative tail are already bounded here. -/
theorem quarter_stair_gamma_of_prefix (hD : ∀ k < 700, (quarterStairDrop k : ℝ) ≤ 0.005686)
    (h0 : (quarterStairDrop 0 : ℝ) ≤ 0.00008113)
    (hprefix : (∑ j ∈ Finset.range 64, quarterGammaTerm j) ≤ 1.3262) :
    compactEvenGamma quarterStairTest ≤ -4.0456001979 := by
  have hg :=
    quarter_stair_gamma_truncate (by norm_num only : (0 : ℝ) ≤ 0.005686) hD (by decide : 2 ≤ 64)
  dsimp only at hg
  have hq := quarter_gamma_exp64_le
  have h0D := hD 0 (by decide)
  have hmul := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h0D)
  have htail :
    100 *
          ((quarterStairDrop 0 : ℝ) +
            (0.005686 - (quarterStairDrop 0 : ℝ)) * Real.exp (-quarterGammaRate 64 / 50)) /
        (4 * ((64 : ℝ) - 1)) ≤
      0.000206 := by
    apply (div_le_iff₀ (by norm_num only : (0 : ℝ) < 4 * ((64 : ℝ) - 1))).2
    linarith only [hmul, h0]
  norm_num only [Nat.cast_ofNat] at hg
  linarith only [hg, quarter_gamma_baseline, hprefix, htail]

end PseudoPrime.PrimeTestBounds.MillerRabin
