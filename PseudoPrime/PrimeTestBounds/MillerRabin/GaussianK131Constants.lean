/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131Remainder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Principal and square-recovery constants of K131 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def gammaCoeffs : Fin 9 → ℚ :=
  ![17419183802523 / 8388608, -20468426139 / 16384, 17095088187 / 65536, -14682681 / 512,
    26979 / 16, -24, 48053 / 128, -29, 1]

private def fourierTerm (j : Fin 9) (k : ℕ) : ℚ :=
  let m := 9 - j.val
  gammaCoeffs j * ((2 * m - k).factorial : ℚ) * (27 / 16 : ℚ) ^ k /
    ((k.factorial : ℚ) * ((m - k).factorial : ℚ) * 2 ^ (2 * m - k) * (m.factorial : ℚ) *
      (27 / 16 : ℚ) ^ (19 - 2 * j.val))

private def fourierConstant : ℚ :=
  ∑ j : Fin 9, fourierTerm j 0

/-- The K131 amplitude normalizes the constant Fourier coefficient to 3/8.
The rational reciprocal is computed from the nine coefficients of the kernel. -/
def gaussianK131Amplitude : ℚ :=
  (3 / 8) / fourierConstant

/-- For a rational coefficient and natural multiplier, clear the denominator
against a positive common multiple. The integer quotient is exact by divisibility.
This reduces each of the nine terms to one signed numerator. -/
private theorem scaled_k131_term (q : ℚ) (n d c : ℕ) (hc : 0 < c) (hd : q.den * d ∣ c) :
    q * n / d = ((q.num * n * (c / (q.den * d) : ℕ) : ℤ) : ℚ) / c := by
  have hr : q * n / d = (q.num * (n : ℚ)) / ↑(q.den * d) := by
    rw [Nat.cast_mul, mul_div_mul_comm, Rat.num_div_den, mul_div_assoc]
  have he := congrArg (fun m : ℕ ↦ (m : ℚ)) (Nat.mul_div_cancel' hd)
  rw [Nat.cast_mul] at he
  have hn : (↑(q.den * d) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd hc).ne'
  rw [hr, eq_div_iff (Nat.cast_ne_zero.mpr hc.ne'), ← he, ← mul_assoc, div_mul_cancel₀ _ hn,
    Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

/-- Sum nine rational multiples on a common positive denominator `c`.
Clearing the denominators term by term leaves one integer sum and a single
rational division for the Fourier, edge, derivative and integral certificates. -/
private theorem scaled_k131_sum (q : Fin 9 → ℚ) (n d : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hd : ∀ j : Fin 9, (q j).den * d j.val ∣ c) :
    (∑ j : Fin 9, q j * n j.val / d j.val) =
      ((∑ j : Fin 9, (q j).num * n j.val * (c / ((q j).den * d j.val) : ℕ) : ℤ) : ℚ) / c := by
  rw [Int.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ ↦ scaled_k131_term _ _ _ _ hc (hd j))

/-- The nine Fourier terms at degree zero have the displayed rational sum.
Clear their factorial and dyadic denominators before adding the numerators.
This supplies both the amplitude and its normalization at zero. -/
private theorem k131_fourier_constant_eq :
    fourierConstant = 5645630594838525497919488 / 2153693963075557766310747 := by
  have h :=
    scaled_k131_sum gammaCoeffs (fun j ↦ (2 * (9 - j)).factorial * 16 ^ (19 - 2 * j))
      (fun j ↦ (9 - j).factorial * 2 ^ (2 * (9 - j)) * (9 - j).factorial * 27 ^ (19 - 2 * j))
      454639752903177335097942196346745475178456049254400 (by decide) (by decide +kernel)
  refine Eq.trans ?_ (h.trans (by decide +kernel))
  simp only [fourierConstant, fourierTerm, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, one_mul, div_pow, ← mul_div_assoc, div_div_eq_mul_div, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc]

private theorem k131_amplitude_eq :
    gaussianK131Amplitude = 6461081889226673298932241 / 45165044758708203983355904 := by
  rw [gaussianK131Amplitude, k131_fourier_constant_eq]
  decide +kernel

/-- The normalized K131 Fourier polynomial, generated from the nine
partial-fraction coefficients and their factorial transforms. -/
noncomputable def gaussianK131Fourier : Polynomial ℝ :=
  Polynomial.C (gaussianK131Amplitude : ℝ) *
    ∑ j : Fin 9, ∑ k ∈ Finset.range (10 - j.val), Polynomial.monomial k (fourierTerm j k : ℝ)

/-- The generator gives the normalized constant term 3/8. -/
theorem gaussian_k131_fourier_zero : gaussianK131Fourier.eval 0 = 3 / 8 := by
  have hg (j : Fin 9) :
    ∑ k ∈ Finset.range (10 - j.val), (fourierTerm j k : ℝ) * 0 ^ k = (fourierTerm j 0 : ℝ) := by
    have hj : 0 < 10 - j.val := Nat.sub_pos_of_lt (j.isLt.trans (by decide : 9 < 10))
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one]
    · intro k _ hk
      rw [zero_pow hk, mul_zero]
    · exact fun h ↦ (h (Finset.mem_range.mpr hj)).elim
  simp only [gaussianK131Fourier, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, hg, ← Rat.cast_sum, ← Rat.cast_mul]
  have h : gaussianK131Amplitude * fourierConstant = (3 / 8 : ℚ) := by
    rw [k131_amplitude_eq, k131_fourier_constant_eq]
    decide +kernel
  simpa only [fourierConstant, Rat.cast_div, Rat.cast_ofNat] using congrArg (fun q : ℚ ↦ (q : ℝ)) h

private def inverseCoeffs : Fin 9 → ℚ :=
  ![1 / 6, 29 / 120, 841 / 20160, 1 / 15120, 19 / 1663200, 29 / 115315200, 1 / 9081072000,
    1 / 274450176000, 1 / 41716426752000]

/-- The inverse Mellin polynomial of K131. The odd-degree coefficients
are those of the squared kernel numerator in reversed factorial order. -/
noncomputable def gaussianK131Inverse (x : ℝ) : ℝ :=
  ∑ j : Fin 9, (inverseCoeffs j : ℝ) * x ^ (2 * j.val + 3)

private theorem inverse_at_edge :
    gaussianK131Inverse (9 / 4) = 3266928989636743463788179 / 115827515866388365312000 := by
  have h :
    (∑ j : Fin 9, inverseCoeffs j * (9 / 4 : ℚ) ^ (2 * j.val + 3)) =
      3266928989636743463788179 / 115827515866388365312000 := by
    have hs :=
      scaled_k131_sum inverseCoeffs (fun j ↦ 9 ^ (2 * j + 3)) (fun j ↦ 4 ^ (2 * j + 3))
        103202316636952033492992000 (by decide) (by decide +kernel)
    refine Eq.trans ?_ (hs.trans (by decide +kernel))
    simp only [div_pow, ← mul_div_assoc, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [gaussianK131Inverse, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
    Rat.cast_ofNat] using congrArg (fun q : ℚ ↦ (q : ℝ)) h

/-- The K131 inverse Mellin weight as a polynomial, for symbolic
differentiation and shifts of its logarithmic coordinate. -/
noncomputable def gaussianK131InversePoly : Polynomial ℝ :=
  ∑ j : Fin 9, Polynomial.monomial (2 * j.val + 3) (inverseCoeffs j : ℝ)

/-- Evaluation of the inverse polynomial gives the inverse Mellin weight. -/
theorem gaussian_k131_inverse_eval (x : ℝ) :
    gaussianK131InversePoly.eval x = gaussianK131Inverse x := by
  simp only [gaussianK131InversePoly, gaussianK131Inverse, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]

private theorem inverse_derivative_at_edge :
    gaussianK131InversePoly.derivative.eval (9 / 4) =
      1211257253192871331747593 / 16764508875398316032000 := by
  have h :
    (∑ j : Fin 9,
        (inverseCoeffs j * ((2 * j.val + 3 : ℕ) : ℚ)) * (9 / 4 : ℚ) ^ (2 * j.val + 3 - 1)) =
      1211257253192871331747593 / 16764508875398316032000 := by
    have hs :=
      scaled_k131_sum inverseCoeffs (fun j ↦ (2 * j + 3) * 9 ^ (2 * j + 3 - 1))
        (fun j ↦ 4 ^ (2 * j + 3 - 1)) 25800579159238008373248000 (by decide) (by decide +kernel)
    refine Eq.trans ?_ (hs.trans (by decide +kernel))
    simp only [div_pow, ← mul_div_assoc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  simpa only [gaussianK131InversePoly, Polynomial.derivative_sum, Polynomial.derivative_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, mul_comm] using congrArg (fun q : ℚ ↦ (q : ℝ)) h

/-- The inverse fifth-power loss coefficient from the principal K131
remainder, computed from the inverse Mellin weight and its slope at the edge. -/
@[expose]
noncomputable def gaussianK131EdgeLoss : ℝ :=
  (5 / 3 : ℝ) * ((gaussianK131Amplitude : ℝ) * Real.exp (-(27 / 16 : ℝ) * (9 / 4))) *
    |(19 / 16 : ℝ) * gaussianK131Inverse (9 / 4) - gaussianK131InversePoly.derivative.eval (9 / 4)|

/-- The explicit rational amplitude is positive. This fixes the sign of
the principal loss, the recovery terms and the two reflection factors. -/
private theorem k131_amplitude_pos : 0 < (gaussianK131Amplitude : ℝ) := by
  rw [k131_amplitude_eq]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]

/-- The inverse weight and derivative at the edge give a nonzero slope
difference. The resulting positive loss controls curvature and the endpoint. -/
private theorem k131_edge_loss_pos : 0 < gaussianK131EdgeLoss := by
  unfold gaussianK131EdgeLoss
  rw [inverse_at_edge, inverse_derivative_at_edge]
  exact
    mul_pos (mul_pos (by norm_num only) (mul_pos k131_amplitude_pos (Real.exp_pos _)))
      (abs_pos.mpr (by norm_num only))

/-- The K131 inverse fifth-power loss supplies a strictly negative
normalized curvature term at every positive radius. -/
theorem gaussian_k131_edge_curvature_lt {y : ℝ} (hy : 0 < y) :
    logPowerPoly (-(5 : ℝ)) (logPowerCurvature 5 (Polynomial.C (-gaussianK131EdgeLoss))) y < 0 := by
  have h := k131_edge_loss_pos
  simp only [logPowerPoly, logPowerCurvature, Polynomial.derivative_C, Polynomial.derivative_zero,
    mul_zero, sub_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_C]
  exact
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy _)
      (mul_neg_of_pos_of_neg (by norm_num only) (neg_lt_zero.mpr h))

/-- The K131 weight at normalized radius one, before dividing by the
physical radius. -/
@[expose]
noncomputable def gaussianK131UnitWeight : ℝ :=
  (gaussianK131Amplitude : ℝ) * Real.exp (-(27 / 16 : ℝ) * (9 / 4)) * gaussianK131Inverse (9 / 4)

/-- The actual coefficient of the principal RH error in the bundle,
using its rational lower bound for pi. -/
@[expose]
noncomputable def gaussianK131RhCoeff : ℝ :=
  gaussianK131UnitWeight / (2 * (314159 / 100000 : ℝ))

/-- The inverse weight at the edge is positive. Together with the amplitude
this bounds the principal coefficient and recovery variation from below. -/
private theorem unit_weight_nonneg : 0 ≤ gaussianK131UnitWeight := by
  rw [gaussianK131UnitWeight, inverse_at_edge]
  exact mul_nonneg (mul_nonneg k131_amplitude_pos.le (Real.exp_pos _).le) (by norm_num only)

/-- The fixed K131 principal coefficient satisfies the curvature budget. -/
theorem gaussian_k131_rh_coeff_mem : gaussianK131RhCoeff ∈ Set.Icc 0 (7 / 480) := by
  rw [gaussianK131RhCoeff]
  refine ⟨div_nonneg unit_weight_nonneg (by norm_num only), ?_⟩
  rw [gaussianK131UnitWeight, k131_amplitude_eq, inverse_at_edge]
  have hx : (0 : ℝ) ≤ (27 / 16) * (9 / 4) := by norm_num only
  have ht := Real.sum_le_exp_of_nonneg hx 13
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at ht
  have he : Real.exp (-(27 / 16 : ℝ) * (9 / 4)) ≤ 9 / 400 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [ht]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  linarith only [he]

/-- The truncated exponential moment of the K131 inverse Mellin polynomial.
The square-recovery coefficients use rates 27/16 and 23/16. -/
@[expose]
noncomputable def gaussianK131Moment (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..9 / 4, Real.exp (-a * t) * gaussianK131Inverse t

private theorem inverse_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussianK131Inverse x := by
  unfold gaussianK131Inverse
  apply Finset.sum_nonneg
  intro j _
  have h : 0 ≤ inverseCoeffs j := by
    have hc : ∀ k : Fin 9, 0 ≤ inverseCoeffs k := by decide +kernel
    exact hc j
  exact mul_nonneg (Rat.cast_nonneg.mpr h) (pow_nonneg hx _)

private theorem moment_nonneg (a : ℝ) : 0 ≤ gaussianK131Moment a := by
  unfold gaussianK131Moment
  apply intervalIntegral.integral_nonneg (by norm_num only)
  intro t ht
  exact mul_nonneg (Real.exp_pos _).le (inverse_nonneg ht.1)

/-- The K131 coefficient multiplying the inverse square-root loss in the
finite Chebyshev square recovery. -/
@[expose]
noncomputable def gaussianK131RecoveryVariation : ℝ :=
  8 * gaussianK131UnitWeight +
    (gaussianK131Amplitude : ℝ) * Real.exp (-(9 / 16 : ℝ)) * gaussianK131Moment (23 / 16)

/-- The square-recovery variation is nonnegative, using the nonnegative
inverse Mellin polynomial on the moment support. -/
theorem gaussian_k131_recovery_nonneg : 0 ≤ gaussianK131RecoveryVariation := by
  unfold gaussianK131RecoveryVariation
  exact
    add_nonneg (mul_nonneg (by norm_num only) unit_weight_nonneg)
      (mul_nonneg (mul_nonneg k131_amplitude_pos.le (Real.exp_pos _).le) (moment_nonneg _))

private def gammaIntegralZero : ℚ :=
  ∑ j : Fin 9, inverseCoeffs j * ((2 * j.val + 3).factorial : ℚ) / (19 / 16 : ℚ) ^ (2 * j.val + 4)

/-- The gamma integral at zero has the stated exact rational value.
Sum the nine terms on a common denominator once.
Both reciprocal bounds use this identity. -/
private theorem k131_gamma_integral_zero_eq :
    gammaIntegralZero = 16137535984833796448326844416 / 37589973457545958193355601 := by
  have h :=
    scaled_k131_sum inverseCoeffs (fun j ↦ (2 * j + 3).factorial * 16 ^ (2 * j + 4))
      (fun j ↦ 19 ^ (2 * j + 4)) 14113074369162061319820958639848941568000 (by decide)
      (by decide +kernel)
  refine Eq.trans ?_ (h.trans (by decide +kernel))
  simp only [gammaIntegralZero, div_pow, div_div_eq_mul_div, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc]

private def kernelNumerator (x : ℚ) : ℚ :=
  x ^ 8 + 29 / 2 * x ^ 6 + 12 * x ^ 2 + 54

private def negativePole : ℚ :=
  gaussianK131Amplitude * kernelNumerator (19 / 16) ^ 2 / (19 / 16 : ℚ) ^ 20

private noncomputable def reciprocalLogLower : ℝ :=
  459469055436280922658411175473583991 / 250000000000000000000000000000000000

/-- The coefficient of the reciprocal-radius term in the expanded K131
comparison combines the shifted pole, Gamma integral and cutoff boundary. -/
noncomputable def gaussianK131Reciprocal : ℝ :=
  -3 * (negativePole : ℝ) *
      (1831 / 10000 - 973 / 5000 * Real.exp (1 / 20) + 1 / 80 * Real.exp (21 / 20) -
        13 / 1250 * Real.exp (9 / 4)) +
    3 * (gaussianK131Amplitude : ℝ) * Real.exp (-(9 / 8 : ℝ)) * (gammaIntegralZero : ℝ) +
    4 * gaussianK131UnitWeight * reciprocalLogLower

private theorem pole_cap :
    -3 * (negativePole : ℝ) *
        (1831 / 10000 - 973 / 5000 * Real.exp (1 / 20) + 1 / 80 * Real.exp (21 / 20) -
          13 / 1250 * Real.exp (9 / 4)) ≤
      16 := by
  have h₁ :=
    Analysis.exp_le_taylor_ratio (x := 1 / 20) (q := 1 / 4) (n := 13) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only)
  have h₂ := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 21 / 20) 13
  have h₃ :=
    Analysis.exp_le_taylor_ratio (x := 9 / 4) (q := 1 / 4) (n := 13) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at h₁ h₂ h₃
  norm_num only [negativePole, k131_amplitude_eq, kernelNumerator, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]
  linarith only [h₁, h₂, h₃]

private theorem gamma_cap :
    3 * (gaussianK131Amplitude : ℝ) * Real.exp (-(9 / 8 : ℝ)) * (gammaIntegralZero : ℝ) ≤ 61 := by
  have ht := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 9 / 8) 12
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at ht
  have he : Real.exp (-(9 / 8 : ℝ)) ≤ 13 / 40 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [ht]
  norm_num only [k131_amplitude_eq, k131_gamma_integral_zero_eq, Rat.cast_div, Rat.cast_ofNat]
  linarith only [he]

/-- The actual reciprocal-radius coefficient satisfies the rational bound
used by the K131 normalized curvature comparison. -/
theorem gaussian_k131_reciprocal_le : gaussianK131Reciprocal ≤ 81 := by
  have hw := gaussian_k131_rh_coeff_mem
  unfold gaussianK131RhCoeff at hw
  have hp : (0 : ℝ) < 2 * (314159 / 100000) := by norm_num only
  have hw₀ := (le_div_iff₀ hp).mp hw.1
  rw [zero_mul] at hw₀
  have hw₁ := (div_le_iff₀ hp).mp hw.2
  have hlog : reciprocalLogLower ≤ 2 := by norm_num only [reciprocalLogLower]
  unfold gaussianK131Reciprocal
  linarith only [pole_cap, gamma_cap, hw₁, mul_le_mul_of_nonneg_left hlog hw₀]

/-- With the analytic K131 coefficients fixed, the remaining scalar inputs
are the polynomial curvature budget and the two endpoint comparisons. -/
theorem gaussian_k131_gap_of_polynomials {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (P : ι → Polynomial ℝ) {L : ℝ} (hL : L ∈ Set.Icc (9055 / 4 : ℝ) 8000) :
    let a : ℝ := 465644807 / 400000
    let b : ℝ := 1036273 / 250
    let D := (81 / 100 : ℝ) * gaussianK131RecoveryVariation
    let G := fun y ↦
      (∑ i ∈ s, logPowerPoly (-p i) (P i) y) +
        (k131PrincipalError gaussianK131RhCoeff y +
          logPowerPoly (-(1 / 2 : ℝ)) (Polynomial.C (-D)) y)
    (∀ y ∈ Set.Ioo a b,
        (∑ i ∈ s, logPowerPoly (-p i) (logPowerCurvature (p i) (P i)) y) ≤ -43 / 50) →
      1 / 200 < G a → 1 / 200 < G b → 1 / 200 < G (gaussianBridgeScale L) := by
  exact
    k131_gap_of_poly_bounds s p P gaussian_k131_rh_coeff_mem
      (mul_nonneg (by norm_num only) gaussian_k131_recovery_nonneg) hL

end PseudoPrime.PrimeTestBounds.MillerRabin
