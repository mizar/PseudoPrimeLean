/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineBaseMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineBaseMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePrefixConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaTest
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import PseudoPrime.Analysis.ExponentialTailComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Scalar comparison for the spline conductor bound -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The quadratic coefficient used for the spline estimate on the half-line
starting at `log n = 10^18`. -/
def splineTailCoeff : ℝ :=
  0.270061294310423

/-- A rational lower bound on the margin between the spline mass ratio
and the normalized conductor term at the tail coefficient. -/
private theorem spline_tail_margin :
    (0.00000000000000085 : ℝ) < 1.2828549921807222 - 2 / (3 * Real.sqrt splineTailCoeff) := by
  let r : ℝ := 0.5196742194013697655
  have hr : r ≤ Real.sqrt splineTailCoeff :=
    Real.le_sqrt_of_sq_le (by norm_num only [r, splineTailCoeff])
  have hdiv :=
    div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 from by norm_num only)
      (show 0 < 3 * r from by norm_num only [r])
      (mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 3 from by norm_num only))
  have hexact : (0.00000000000000085 : ℝ) < 1.2828549921807222 - 2 / (3 * r) := by norm_num only [r]
  exact hexact.trans_le (sub_le_sub_left hdiv _)

/-- The exponential times the squared frequency decreases above its
stationary point. Square the existing bound for `x * exp (-x)` at `x = S/4`. -/
private theorem sq_exp_tail_le {a S : ℝ} (ha : 4 ≤ a) (hS : a ≤ S) :
    S ^ 2 * Real.exp (-S / 2) ≤ a ^ 2 * Real.exp (-a / 2) := by
  have hm :=
    Analysis.antitoneOn_mul_exp_neg
      (show a / 4 ∈ Set.Ici (1 : ℝ) from by
        change 1 ≤ a / 4; linarith only [ha])
      (show S / 4 ∈ Set.Ici (1 : ℝ) from by
        change 1 ≤ S / 4; linarith only [ha, hS])
      (div_le_div_of_nonneg_right hS (show (0 : ℝ) ≤ 4 from by norm_num only))
  have hpos : 0 ≤ S / 4 := by linarith only [ha, hS]
  have hsq := pow_le_pow_left₀ (mul_nonneg hpos (Real.exp_nonneg _)) hm 2
  simp only [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat] at hsq
  rw [show 2 * -(S / 4) = -S / 2 by ring, show 2 * -(a / 4) = -a / 2 by ring] at hsq
  simpa only [div_pow, div_mul_eq_mul_div] using
    (div_le_div_iff_of_pos_right (show (0 : ℝ) < 4 ^ 2 from by norm_num only)).mp
      (by simpa only [div_pow, div_mul_eq_mul_div] using hsq)

/-- The logarithmic entry point for a tail error budget `A > 0`.
The constant 80 is the lower endpoint for the scalar spline comparison. -/
noncomputable def splineTailLogEntry (A : ℝ) : ℝ :=
  let y := max 20 (Real.log A⁻¹)
  max 80 (2 * y + 4 * Real.log (4 * y))

/-- The size of the logarithmic entry point is at most four times the
auxiliary variable, by the tangent bound for the logarithm at four. -/
private theorem spline_log_four_mul_le {y : ℝ} (hy : 20 ≤ y) : Real.log (4 * y) ≤ y / 2 := by
  have hy' : 0 < y := (by norm_num only : (0 : ℝ) < 20).trans_le hy
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have h := Real.log_le_sub_one_of_pos (div_pos hy' (by norm_num only : (0 : ℝ) < 4))
  rw [Real.log_div hy'.ne' (by norm_num only : (4 : ℝ) ≠ 0)] at h
  rw [Real.log_mul (by norm_num only) hy'.ne']
  linarith only [h, h4, hy]

/-- The explicit logarithmic entry point makes the model error
`S² exp(-S/2)` at most the positive target budget `A`. -/
theorem spline_explicit_tail_gap {A S : ℝ} (hA : 0 < A) (hS : splineTailLogEntry A ≤ S) :
    80 ≤ S ∧ S ^ 2 * Real.exp (-S / 2) ≤ A := by
  let y := max 20 (Real.log A⁻¹)
  let S₀ := splineTailLogEntry A
  have hy : 20 ≤ y := le_max_left _ _
  have hy' : 0 < y := (by norm_num only : (0 : ℝ) < 20).trans_le hy
  have h80 : 80 ≤ S₀ := le_max_left _ _
  have hS₀ : 2 * y + 4 * Real.log (4 * y) ≤ S₀ := le_max_right _ _
  have hs : S₀ ≤ 4 * y := by
    apply max_le
    · linarith only [hy]
    · linarith only [spline_log_four_mul_le hy]
  have hSpos : 0 ≤ S₀ := (by norm_num only : (0 : ℝ) ≤ 80).trans h80
  have hsq := pow_le_pow_left₀ hSpos hs 2
  have h4y : 0 < 4 * y := mul_pos (by norm_num only) hy'
  have he : Real.exp (-S₀ / 2) ≤ Real.exp (-y) / (4 * y) ^ 2 := by
    calc
      _ ≤ Real.exp (-y + -(2 * Real.log (4 * y))) := Real.exp_le_exp.mpr (by linarith only [hS₀])
      _ = _ := by
        have hp : Real.exp (2 * Real.log (4 * y)) = (4 * y) ^ 2 := by
          simpa only [Nat.cast_ofNat, Real.exp_log h4y] using
            Real.exp_natCast_mul 2 (Real.log (4 * y))
        rw [Real.exp_add, Real.exp_neg (2 * Real.log (4 * y)), hp, div_eq_mul_inv]
  have hAy : Real.exp (-y) ≤ A := by
    have hlog : Real.log A⁻¹ ≤ y := le_max_right _ _
    refine (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hA), inv_inv]
  refine ⟨h80.trans hS, (sq_exp_tail_le (a := S₀) (by linarith only [h80]) hS).trans ?_⟩
  calc
    _ ≤ (4 * y) ^ 2 * (Real.exp (-y) / (4 * y) ^ 2) :=
      mul_le_mul hsq he (Real.exp_nonneg _) (sq_nonneg _)
    _ = Real.exp (-y) := by rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ h4y.ne')]
    _ ≤ _ := hAy

/-- The entry point for `L = log n`, obtained by inverting
`S = log (d * L²)` at the logarithmic entry point. -/
noncomputable def splineTailEntry (d A : ℝ) : ℝ :=
  max 8 (Real.exp (splineTailLogEntry A / 2) / Real.sqrt d)

/-- The explicit entry point in `L` implies the required lower bound on
`log (d * L²)`. -/
theorem spline_log_ge_entry {d A L : ℝ} (hd : 0 < d) (hL : splineTailEntry d A ≤ L) :
    splineTailLogEntry A ≤ Real.log (d * L ^ 2) := by
  have hs := Real.sqrt_pos.mpr hd
  have hL' : Real.exp (splineTailLogEntry A / 2) / Real.sqrt d ≤ L := (le_max_right _ _).trans hL
  have hp := (div_le_iff₀ hs).mp hL'
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hp 2
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_pow, Real.sq_sqrt hd.le] at h
  rw [show 2 * (splineTailLogEntry A / 2) = splineTailLogEntry A by ring, mul_comm] at h
  rw [← Real.log_exp (splineTailLogEntry A)]
  exact Real.log_le_log (Real.exp_pos _) h

/-- A coefficient above the critical value of a positive main-term
ratio has a positive normalized prime-sum margin. -/
theorem spline_margin_pos {C d N : ℝ} (hC : 0 < C) (hN : 0 < N) (hd : 4 / (9 * C ^ 2) < d) :
    0 < N * (C - 2 / (3 * Real.sqrt d)) := by
  have hden : 0 < 9 * C ^ 2 := mul_pos (by norm_num only) (sq_pos_of_pos hC)
  have hd₀ : 0 < d := (div_pos (by norm_num only) hden).trans hd
  have hs := Real.sqrt_pos.mpr hd₀
  have h := (div_lt_iff₀ hden).mp hd
  have hsq : (2 : ℝ) ^ 2 < (3 * Real.sqrt d * C) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd₀.le]
    nlinarith only [h]
  have hp :=
    (sq_lt_sq₀ (by norm_num only : (0 : ℝ) ≤ 2)
          (mul_nonneg (mul_nonneg (by norm_num only) hs.le) hC.le)).mp
      hsq
  apply mul_pos hN
  apply sub_pos.mpr
  apply (div_lt_iff₀ (mul_pos (by norm_num only : (0 : ℝ) < 3) hs)).mpr
  rwa [mul_comm C]

/-- At a positive quadratic cutoff, a scaled error below the prime-sum
margin forces a rejecting prime. This form uses an error comparison at the
actual cutoff and supplies the weak bound needed at numerical endpoints. -/
theorem spline_witness_of_scaled_gap {n : ℕ} {d A N J P E : ℝ} (hd : 0 < d)
    (hmargin : A ≤ J - 2 * N / (3 * Real.sqrt d)) (hL₀ : 0 < Real.log n)
    (herror :
      let S := Real.log (d * Real.log n ^ 2)
      E * Real.exp (-S / 2) < A)
    (hBounds :
      let X := d * Real.log n ^ 2
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧ J * Real.sqrt X - E ≤ P) :
    HasRejectingPrime n (d * Real.log n ^ 2) := by
  let L := Real.log (n : ℝ)
  let X := d * L ^ 2
  let S := Real.log X
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hroot : Real.sqrt X = Real.sqrt d * L := by
    dsimp only [X]
    rw [Real.sqrt_mul hd.le, Real.sqrt_sq hL₀.le]
  have hX : 0 < X := mul_pos hd (sq_pos_of_pos hL₀)
  have hsq : Real.exp (S / 2) ^ 2 = X := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, show 2 * (S / 2) = S by ring]
    exact Real.exp_log hX
  have hweight : Real.exp (-S / 2) = (Real.sqrt X)⁻¹ := by
    rw [neg_div, Real.exp_neg, ← hsq, Real.sqrt_sq (Real.exp_nonneg _)]
  change E * Real.exp (-S / 2) < A at herror
  rw [hweight, ← div_eq_mul_inv] at herror
  have hgap' := (div_lt_iff₀ (Real.sqrt_pos.mpr hX)).mp herror
  have hscale := mul_le_mul_of_nonneg_right hmargin (Real.sqrt_nonneg X)
  have he : 2 * N / (3 * Real.sqrt d) * Real.sqrt X = 2 * N * L / 3 := by
    rw [hroot, div_mul_eq_mul_div, ← mul_assoc, ← div_div, mul_comm (2 * N) (Real.sqrt d),
      mul_assoc, mul_div_assoc, mul_comm (Real.sqrt d), mul_div_cancel_right₀ _ hs.ne']
  rw [sub_mul, he] at hscale
  by_contra hn
  have hp (p : ℕ) (hp : p.Prime) (hle : (p : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (p : ZMod n) := not_not.mp (fun hf ↦ hn ⟨p, hp, hle, hf⟩)
  obtain ⟨hu, hl⟩ := hBounds hp
  linarith only [hu, hl, hscale, hgap']

/-- A positive normalized prime-sum margin gives a rejecting prime at
the explicit tail entry point, provided the analytic error is below the
scalar model there. Any larger coefficient gives a strict witness bound. -/
theorem spline_witness_of_explicit_tail {n : ℕ} {d c A N J P E : ℝ} (hd : 0 < d) (hdc : d < c)
    (hA : 0 < A) (hmargin : A ≤ J - 2 * N / (3 * Real.sqrt d))
    (hL : splineTailEntry d A ≤ Real.log n)
    (herror :
      let S := Real.log (d * Real.log n ^ 2)
      E * Real.exp (-S / 2) < S ^ 2 * Real.exp (-S / 2))
    (hBounds :
      let X := d * Real.log n ^ 2
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧ J * Real.sqrt X - E ≤ P) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hL₀ : 0 < Real.log (n : ℝ) :=
    (by norm_num only : (0 : ℝ) < 8).trans_le ((le_max_left _ _).trans hL)
  have hw :=
    spline_witness_of_scaled_gap hd hmargin hL₀
      (herror.trans_le (spline_explicit_tail_gap hA (spline_log_ge_entry hd hL)).2) hBounds
  obtain ⟨p, hp, hle, hreject⟩ := hw
  exact ⟨p, hp, hle.trans_lt (mul_lt_mul_of_pos_right hdc (sq_pos_of_pos hL₀)), hreject⟩

/-- Bounding `exp 1` below by a decimal rational gives a short certificate
for the exponential error at the scalar endpoint `S = 80`. -/
private theorem exp_neg_forty_le : Real.exp (-40) ≤ 0.0000000000000000043 := by
  have hlo : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2.71828 from by norm_num only) hlo 40
  have h40 : Real.exp 40 = Real.exp 1 ^ (40 : ℕ) := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_natCast_mul 40 1
  rw [← h40] at hp
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 40)]
  exact
    le_trans (show (1 : ℝ) ≤ 0.0000000000000000043 * 2.71828 ^ (40 : ℕ) from by norm_num only)
      (mul_le_mul_of_nonneg_left hp (by norm_num only))

/-- The normalized upper bound for the positive scalar errors is strictly
below the spline margin throughout `S ≥ 80`. This uses `π > 3` and the
nonpositive signed correction may therefore be discarded in this range. -/
theorem spline_tail_scalar_gap {S N : ℝ} (hS : 80 ≤ S) (hN : 2 ≤ N) :
    (0.374 + 155 * Real.exp (-S / 2) + 1.370249 * S ^ 2 / (8 * Real.pi)) * Real.exp (-S / 2) <
      N * (1.2828549921807222 - 2 / (3 * Real.sqrt splineTailCoeff)) := by
  have he : Real.exp (-S / 2) ≤ 0.0000000000000000043 :=
    (Real.exp_le_exp.mpr (by linarith only [hS])).trans exp_neg_forty_le
  have hs : S ^ 2 * Real.exp (-S / 2) ≤ 80 ^ 2 * 0.0000000000000000043 := by
    refine (sq_exp_tail_le (a := 80) (by norm_num only) hS).trans ?_
    rw [show -(80 : ℝ) / 2 = -40 by norm_num only]
    exact mul_le_mul_of_nonneg_left exp_neg_forty_le (sq_nonneg _)
  have hπ : (0 : ℝ) < 24 := by norm_num only
  have hc : 1.370249 / (8 * Real.pi) ≤ (1.370249 : ℝ) / 24 :=
    div_le_div_of_nonneg_left (by norm_num only) hπ (by linarith only [Real.pi_gt_three])
  have hquad :=
    mul_le_mul hc hs (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (div_nonneg (by norm_num only) hπ.le)
  have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) he 2
  have hfinal := mul_lt_mul_of_pos_left spline_tail_margin (show (0 : ℝ) < 2 from by norm_num only)
  have hm :=
    mul_le_mul_of_nonneg_right hN
      ((by norm_num only : (0 : ℝ) ≤ 0.00000000000000085).trans spline_tail_margin.le)
  rw [show (1.370249 : ℝ) * S ^ 2 / (8 * Real.pi) = (1.370249 / (8 * Real.pi)) * S ^ 2 by
      rw [div_mul_eq_mul_div]]
  nlinarith only [he, hquad, hsq, hfinal, hm]

/-- The logarithm of the quadratic cutoff is at least 81.5 once the logarithm
of the input reaches the advertised tail threshold. -/
private theorem spline_tail_log_cutoff {L : ℝ} (hL : 10 ^ 18 ≤ L) :
    81.5 ≤ Real.log (splineTailCoeff * L ^ 2) := by
  have hL0 : 0 < L := (by norm_num only : (0 : ℝ) < 10 ^ 18).trans_le hL
  have hc : 0 < splineTailCoeff := by norm_num only [splineTailCoeff]
  rw [Real.le_log_iff_exp_le (mul_pos hc (sq_pos_of_pos hL0))]
  have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
  have heq : Real.exp 81.5 ^ 2 = Real.exp 1 ^ (163 : ℕ) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num only
  apply
    (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (mul_nonneg hc.le (sq_nonneg _))
        (by decide : (2 : ℕ) ≠ 0)).mp
  rw [heq]
  calc
    _ ≤ (2.72 : ℝ) ^ (163 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _) he 163
    _ ≤ (splineTailCoeff * (10 ^ 18 : ℝ) ^ 2) ^ 2 := by norm_num only [splineTailCoeff]
    _ ≤ _ :=
      pow_le_pow_left₀ (mul_nonneg hc.le (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL 2) hc.le) 2

/-- A short exponential series estimate at three quarters sharpens the
decay bound at the actual logarithmic cutoff of the tail. -/
private theorem spline_tail_exp_bound : Real.exp (-81.5 / 2) ≤ 0.0000000000000000021 := by
  have ht := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 3 / 4) 4
  norm_num only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_ofNat] at ht
  have hc : Real.exp (-(3 / 4)) ≤ 0.48 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [ht]
  rw [show (-81.5 : ℝ) / 2 = -40 + -(3 / 4) by norm_num only, Real.exp_add]
  exact
    (mul_le_mul exp_neg_forty_le hc (Real.exp_nonneg _) (by norm_num only)).trans (by norm_num only)

/-- At the sharper cutoff, a jump as large as four thirds of the squared
staircase norm still leaves a positive margin. The squared norm controls
the jump term in the tail comparison. -/
private theorem spline_tail_norm_scalar_gap {S N : ℝ} (hS : 81.5 ≤ S) (hN : 2 ≤ N) :
    (0.374 + 155 * Real.exp (-S / 2) + (4 / 3 * N) * S ^ 2 / (8 * Real.pi)) * Real.exp (-S / 2) <
      N * (1.2828549921807222 - 2 / (3 * Real.sqrt splineTailCoeff)) := by
  have he : Real.exp (-S / 2) ≤ 0.0000000000000000021 :=
    (Real.exp_le_exp.mpr (by linarith only [hS])).trans spline_tail_exp_bound
  have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) he 2
  have hs : S ^ 2 * Real.exp (-S / 2) ≤ 81.5 ^ 2 * 0.0000000000000000021 :=
    (sq_exp_tail_le (a := 81.5) (by norm_num only) hS).trans
      (mul_le_mul_of_nonneg_left spline_tail_exp_bound (sq_nonneg _))
  have hc : (4 / 3 : ℝ) / (8 * Real.pi) ≤ (4 / 3 : ℝ) / 24 :=
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
      (by linarith only [Real.pi_gt_three])
  have hquad :=
    mul_le_mul hc hs (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (by norm_num only : (0 : ℝ) ≤ 4 / 3 / 24)
  have hN₀ := (by norm_num only : (0 : ℝ) ≤ 2).trans hN
  have hquadN := mul_le_mul_of_nonneg_left hquad hN₀
  have hsmall := mul_le_mul_of_nonneg_right hN (by norm_num only : (0 : ℝ) ≤ 0.000000000000000001)
  have hgap := mul_lt_mul_of_pos_left spline_tail_margin (zero_lt_two.trans_le hN)
  rw [show (4 / 3 * N) * S ^ 2 / (8 * Real.pi) = N * ((4 / 3 / (8 * Real.pi)) * S ^ 2) by ring]
  nlinarith only [he, hsq, hquadN, hsmall, hgap]

/-- A normalized gap between the two bounds for the prime sum yields a
rejecting prime. Keep the error parameter separate from the contradiction. -/
private theorem spline_tail_witness_of_gap {n : ℕ} {N J P E : ℝ} (hJ : N * 1.2828549921807222 ≤ J)
    (hL : 10 ^ 18 ≤ Real.log n)
    (hgap :
      E * Real.exp (-Real.log (splineTailCoeff * Real.log n ^ 2) / 2) <
        N * (1.2828549921807222 - 2 / (3 * Real.sqrt splineTailCoeff)))
    (hBounds :
      let X := splineTailCoeff * Real.log n ^ 2
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧ J * Real.sqrt X - E ≤ P) :
    HasRejectingPrime n (splineTailCoeff * Real.log n ^ 2) := by
  classical
  by_contra hn
  let L := Real.log (n : ℝ)
  let X := splineTailCoeff * L ^ 2
  let S := Real.log X
  have hpass (p : ℕ) (hp : p.Prime) (hle : (p : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (p : ZMod n) := not_not.mp (fun hf ↦ hn ⟨p, hp, hle, hf⟩)
  obtain ⟨hupper, hlower⟩ := hBounds hpass
  have hL0 : 0 < L := (by norm_num only : (0 : ℝ) < 10 ^ 18).trans_le hL
  have hc : 0 < splineTailCoeff := by norm_num only [splineTailCoeff]
  have hr : 0 < Real.sqrt splineTailCoeff := Real.sqrt_pos.2 hc
  have hXexp : Real.exp S = X := Real.exp_log (mul_pos hc (sq_pos_of_pos hL0))
  have hsqrt : Real.sqrt X = Real.sqrt splineTailCoeff * L := by
    rw [show X = splineTailCoeff * L ^ 2 from rfl, Real.sqrt_mul hc.le, Real.sqrt_sq hL0.le]
  have hsquare : Real.exp (S / 2) ^ 2 = X := by
    rw [← Real.exp_natCast_mul,
      show (↑(2 : ℕ) : ℝ) * (S / 2) = S by
        norm_num only; ring,
      hXexp]
  have hExp : Real.exp (-S / 2) = (Real.sqrt X)⁻¹ := by
    rw [neg_div, Real.exp_neg, ← hsquare, Real.sqrt_sq (Real.exp_nonneg _)]
  change _ * Real.exp (-S / 2) < _ at hgap
  rw [hExp, ← div_eq_mul_inv] at hgap
  have hstrict := (div_lt_iff₀ (hsqrt ▸ mul_pos hr hL0)).mp hgap
  have hcancel : (2 / (3 * Real.sqrt splineTailCoeff)) * Real.sqrt X = 2 * L / 3 := by
    rw [hsqrt]
    calc
      _ = (2 / 3) * ((Real.sqrt splineTailCoeff)⁻¹ * Real.sqrt splineTailCoeff) * L := by
        rw [div_eq_mul_inv (2 : ℝ), mul_inv_rev, div_eq_mul_inv (2 : ℝ)]
        ring
      _ = _ := by rw [inv_mul_cancel₀ hr.ne', mul_one, div_mul_eq_mul_div]
  have hscale := mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg X)
  rw [mul_sub, sub_mul, mul_assoc, mul_assoc, hcancel] at hstrict
  linarith only [hupper, hlower, hstrict, hscale]

/-- The two analytic bounds on the same spline prime sum imply a rejecting
prime on the tail. The uniform error bound is the coarse RH envelope, and
the signed correction is used only through its nonpositivity. -/
theorem spline_tail_witness_of_bounds {n : ℕ} {N J P : ℝ} (hN : 2 ≤ N)
    (hJ : N * 1.2828549921807222 ≤ J) (hL : 10 ^ 18 ≤ Real.log n)
    (hBounds :
      let X := splineTailCoeff * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X - (0.374 + 155 * Real.exp (-S / 2) + 1.370249 * S ^ 2 / (8 * Real.pi)) ≤
            P) :
    HasRejectingPrime n (splineTailCoeff * Real.log n ^ 2) := by
  exact
    spline_tail_witness_of_gap hJ hL
      (spline_tail_scalar_gap
        ((by norm_num only : (80 : ℝ) ≤ 81.5).trans (spline_tail_log_cutoff hL)) hN)
      hBounds

/-- Under RH, bound the single Chebyshev jump term of the spline lower
estimate by the positive error allowed in the scalar comparison. The
remaining inputs are the signed spline bounds on the same prime sum. -/
private theorem spline_tail_witness_of_jump_gap {n : ℕ} {N J P j B : ℝ} (hRH : RiemannHypothesis)
    (hJ : N * 1.2828549921807222 ≤ J) (hj₀ : 0 ≤ j) (hj : j ≤ B) (hL : 10 ^ 18 ≤ Real.log n)
    (hgap :
      let S := Real.log (splineTailCoeff * Real.log n ^ 2)
      (0.374 + 155 * Real.exp (-S / 2) + B * S ^ 2 / (8 * Real.pi)) * Real.exp (-S / 2) <
        N * (1.2828549921807222 - 2 / (3 * Real.sqrt splineTailCoeff)))
    (hBounds :
      let X := splineTailCoeff * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) -
              (0.374 + 155 * Real.exp (-S / 2)) ≤
            P) :
    HasRejectingPrime n (splineTailCoeff * Real.log n ^ 2) := by
  apply spline_tail_witness_of_gap hJ hL hgap (P := P)
  dsimp only
  intro hpass
  let X := splineTailCoeff * Real.log (n : ℝ) ^ 2
  let S := Real.log X
  have hS : 80 ≤ S := (by norm_num only : (80 : ℝ) ≤ 81.5).trans (spline_tail_log_cutoff hL)
  have hS₀ : 0 ≤ S := (by norm_num only : (0 : ℝ) ≤ 80).trans hS
  have hc : 0 ≤ splineTailCoeff := by norm_num only [splineTailCoeff]
  have hX : 101 ≤ X :=
    (by norm_num only [splineTailCoeff] : (101 : ℝ) ≤ splineTailCoeff * (10 ^ 18 : ℝ) ^ 2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL 2) hc)
  have hlog : 0 ≤ Real.log S := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 80).trans hS)
  have hπ := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8) Real.pi_pos.le
  have hE : |Chebyshev.psi X - X| / Real.sqrt X ≤ S ^ 2 / (8 * Real.pi) := by
    refine (AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH hRH hX).trans ?_
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ hlog) hS₀) hπ
  have hneg : -(S ^ 2 / (8 * Real.pi)) ≤ (Chebyshev.psi X - X) / Real.sqrt X := by
    have h := div_le_div_of_nonneg_right (neg_abs_le (Chebyshev.psi X - X)) (Real.sqrt_nonneg X)
    rw [neg_div] at h
    exact (neg_le_neg hE).trans h
  have hjump := mul_le_mul_of_nonneg_left hneg hj₀
  have hscale := mul_le_mul_of_nonneg_right hj (div_nonneg (sq_nonneg S) hπ)
  obtain ⟨hupper, hlower⟩ := hBounds hpass
  refine ⟨hupper, ?_⟩
  change J * Real.sqrt X - (0.374 + 155 * Real.exp (-S / 2) + B * S ^ 2 / (8 * Real.pi)) ≤ P
  rw [show B * S ^ 2 / (8 * Real.pi) = B * (S ^ 2 / (8 * Real.pi)) by rw [mul_div_assoc]]
  rw [mul_neg] at hjump
  linarith only [hlower, hjump, hscale]

/-- Under RH, bound the single Chebyshev jump term of the spline lower
estimate by the positive error allowed in the scalar comparison. The
remaining inputs are the signed spline bounds on the same prime sum. -/
theorem spline_tail_witness_of_jump_bounds {n : ℕ} {N J P j : ℝ} (hRH : RiemannHypothesis)
    (hN : 2 ≤ N) (hJ : N * 1.2828549921807222 ≤ J) (hj₀ : 0 ≤ j) (hj : j ≤ 1.370249)
    (hL : 10 ^ 18 ≤ Real.log n)
    (hBounds :
      let X := splineTailCoeff * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) -
              (0.374 + 155 * Real.exp (-S / 2)) ≤
            P) :
    HasRejectingPrime n (splineTailCoeff * Real.log n ^ 2) := by
  exact
    spline_tail_witness_of_jump_gap hRH hJ hj₀ hj hL
      (spline_tail_scalar_gap
        ((by norm_num only : (80 : ℝ) ≤ 81.5).trans (spline_tail_log_cutoff hL)) hN)
      hBounds

/-- Apply the tail comparison to the three-character prime-power sum of
the fixed spline. The analytic lower bound concerns its fixed envelope,
and the signed explicit-formula upper bound concerns the finite trace sum. -/
theorem spline_ukt_tail_witness {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hRH : RiemannHypothesis) (hL : 10 ^ 18 ≤ Real.log n) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 0 < m)
    (hcover : Finset.Ioc 0 ⌊Real.exp (Real.log (splineTailCoeff * Real.log n ^ 2) + 7)⌋₊ ⊆ M)
    (hJ : fixedSplineNormSq * 1.2828549921807222 ≤ fixedSplineMass)
    (hupper :
      let X := splineTailCoeff * Real.log n ^ 2
      (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        (∑ m ∈ M,
            (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
              (splinePairTrace hp hq hr m * fixedSpline (Real.log X - Real.log m))) ≤
          2 * fixedSplineNormSq * Real.log n / 3)
    (hlower :
      let X := splineTailCoeff * Real.log n ^ 2
      (∫ u : ℝ, Real.exp (-u / 2) * fixedSplineContinuousPart u) * Real.sqrt X -
          (0.374 + 155 * Real.exp (-Real.log X / 2)) ≤
        ∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            splineZetaTest (Real.log X) (Real.log m)) :
    HasRejectingPrime n (splineTailCoeff * Real.log n ^ 2) := by
  let X := splineTailCoeff * Real.log n ^ 2
  let P :=
    ∑ m ∈ M,
      (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
        (splinePairTrace hp hq hr m * fixedSpline (Real.log X - Real.log m))
  have hL₀ := (by norm_num only : (0 : ℝ) < 10 ^ 18).trans_le hL
  have hX : 0 < X := mul_pos (by norm_num only [splineTailCoeff]) (sq_pos_of_pos hL₀)
  have hN := (by norm_num only : (2 : ℝ) ≤ 2.03).trans fixed_spline_norm_sq_gt.le
  apply
    spline_tail_witness_of_jump_gap hRH hJ fixed_spline_jump_nonneg fixed_spline_jump_le_norm hL
      (spline_tail_norm_scalar_gap (spline_tail_log_cutoff hL) hN) (P := P)
  dsimp only
  intro hpass
  refine ⟨hupper hpass, ?_⟩
  have hcut : X ≤ Real.exp (Real.log X + 7) := by
    exact
      (Real.exp_log hX).symm.le.trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num only : (0 : ℝ) ≤ 7)))
  have hcover' : Finset.Ioc 0 ⌊X⌋₊ ⊆ M :=
    (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hcut)).trans hcover
  have henv :=
    spline_ukt_prime_sum_lower hn ho hu hprod hp hq hr X M fixedSpline fixedSplineEnvelope hpass hM
      (fun _ ↦ fixed_spline_envelope_nonneg) hX (fun _ ↦ fixed_spline_envelope_cell)
  rw [fixed_spline_prime_sum_split hX M hM hcover'] at henv
  rw [fixed_spline_continuous_mass] at hlower
  have htest :
    (∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          splineZetaTest (Real.log X) (Real.log m)) =
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          fixedSplineContinuousPart (Real.log X - Real.log m) := by
    exact Finset.sum_congr rfl (fun m hm ↦ by rw [spline_zeta_test_nat_log _ (hM m hm)])
  change
    (fixedSplineMass - fixedSplineJump) * Real.sqrt X - (0.374 + 155 * Real.exp (-Real.log X / 2)) ≤
      _ at hlower
  rw [spline_zeta_tsum_of_cover (Real.log X) M hM hcover, htest] at hlower
  have hroot : X / Real.sqrt X = Real.sqrt X := by
    apply (div_eq_iff (Real.sqrt_pos.2 hX).ne').2
    exact (Real.mul_self_sqrt hX.le).symm
  change
    fixedSplineMass * Real.sqrt X + fixedSplineJump * ((Chebyshev.psi X - X) / Real.sqrt X) -
        (0.374 + 155 * Real.exp (-Real.log X / 2)) ≤
      P
  rw [sub_div, hroot]
  calc
    _ =
        ((fixedSplineMass - fixedSplineJump) * Real.sqrt X -
            (0.374 + 155 * Real.exp (-Real.log X / 2))) +
          fixedSplineJump * (Chebyshev.psi X / Real.sqrt X) :=
      by ring
    _ ≤ _ := (add_le_add hlower le_rfl).trans henv

end PseudoPrime.PrimeTestBounds.MillerRabin

end

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The selected negative cells for the Appendix A refinement.
Cells outside this list keep their original controls. -/
private def refinedGainCells : List ℕ :=
  [8, 27, 342, 934, 1728, 2709, 3998, 5222, 6345, 7546, 8835, 10033, 11123, 12411, 13727, 15508,
    16299, 16530, 19643, 19945, 21252, 21768, 23674, 24469, 26179, 26905, 29625, 30682, 34453,
    35408, 41115, 44695]

/-- Sum the scaled control improvements over the 128 dyadic subcells,
weighted by the rational exponential bound at the parent cell's right endpoint. -/
private def refinedCellGain : ℕ → ℚ :=
  let controls := refinedPrefixControls 66560
  fun j ↦
  let (a, b, c, d) := controls j
  let gain :=
    (((List.range 128).map (fun i : ℕ ↦ cubicRefinementNumerator a b c d i)).sum : ℚ) /
      (3 * 128 ^ 3)
  splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 * gain

/-- Summing the integer numerators before scaling gives the same total
as summing the individual rational subcell gains. -/
private theorem refined_gain_numerator_sum (a b c d : ℤ) (cells : List ℕ) :
    (((cells.map fun (i : ℕ) ↦ cubicRefinementNumerator a b c d (i : ℤ)).sum : ℤ) : ℚ) /
        (3 * 128 ^ 3) =
      (cells.map
          (fun (i : ℕ) ↦
            cubicRefinementGain a b c d ((i : ℚ) / 128) (((i : ℚ) + 1) / 128))).sum := by
  induction cells with
  | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_div]
  | cons i cells ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [add_div, ih, cubic_refinement_numerator_eq, Int.cast_natCast]

/-- The executable integer accumulation equals the weighted rational
sum used in the subcell integration proof. -/
private theorem refined_cell_gain_eq (j : ℕ) :
    refinedCellGain j =
      let (a, b, c, d) := refinedPrefixControls 66560 j
      splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 *
        ((List.range 128).map
            (fun (i : ℕ) ↦
              cubicRefinementGain a b c d ((i : ℚ) / 128) (((i : ℚ) + 1) / 128))).sum := by
  unfold refinedCellGain
  rcases refinedPrefixControls 66560 j with ⟨a, b, c, d⟩
  dsimp only
  rw [refined_gain_numerator_sum]

/-- Rational lower estimate for the contribution of the selected refinements
to the main weighted integral, with the grid width and control scale applied. -/
def refinedSplineMassGain : ℚ :=
  (refinedGainCells.map refinedCellGain).sum / (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℚ) ^ 2))

/-- The weighted gain on one normalized subcell before applying its
physical width and the integer control scale. -/
private noncomputable def refinedSubcellIntegral (j i : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  let x : ℝ := (i : ℝ) / 128
  let y : ℝ := ((i : ℝ) + 1) / 128
  let H (t : ℝ) :=
    cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
      (splineLowerControl d) ((1 - t) * x + t * y)
  let K (t : ℝ) :=
    cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
      (splineLowerControl (cubicBlossom a b c d x x y))
      (splineLowerControl (cubicBlossom a b c d x y y))
      (splineLowerControl (cubicBlossom a b c d y y y)) t
  ∫ t in (0 : ℝ)..1,
    Real.exp (-((-13 / 2 : ℝ) + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240) / 2) * (K t - H t)

/-- The clipped self-convolution exceeds the refined cubic lower envelope
on each negative-side subcell. Both sides use the integer control scale. -/
theorem refined_subcell_clip_le {j i : ℕ} (hj : j < 66560) (hi : i < 128) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let x : ℝ := (i : ℝ) / 128
    let y : ℝ := ((i : ℝ) + 1) / 128
    let u : ℝ := -13 / 2 + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240
    let (a, b, c, d) := refinedSplineControls j
    cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
        (splineLowerControl (cubicBlossom a b c d x x y))
        (splineLowerControl (cubicBlossom a b c d x y y))
        (splineLowerControl (cubicBlossom a b c d y y y)) t ≤
      (6 * 10240 * (10 ^ 15 : ℝ) ^ 2) *
        splineLowerControl (∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)) := by
  have hi' : (i : ℝ) + 1 ≤ 128 := by exact_mod_cast Nat.succ_le_of_lt hi
  have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hx : (i : ℝ) / 128 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hi₀], by linarith only [hi']⟩
  have hy : ((i : ℝ) + 1) / 128 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hi₀], by linarith only [hi']⟩
  have hs₀ : 0 ≤ ((i : ℝ) + t) / 128 := by linarith only [hi₀, ht.1]
  have hs₁ : ((i : ℝ) + t) / 128 ≤ 1 := by linarith only [hi', ht.2]
  have hcell := integral_refined_spline_cell (hj.trans (by decide)) hs₀ hs₁
  rcases hctrl : refinedSplineControls j with ⟨a, b, c, d⟩
  rw [hctrl] at hcell
  dsimp only at hcell ⊢
  rw [show
      -13 / 2 + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 =
        ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 - 13 / 2
      by ring,
    hcell]
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  have hq : 0 < q := by
    dsimp [q]; norm_num only
  have hclip (z : ℝ) : q * splineLowerControl (z / q) = splineLowerControl z := by
    rw [splineLowerControl, splineLowerControl, show -(z / q) / 3 = (-z / 3) / q by ring,
      min_div_div_right hq.le, mul_comm q, div_mul_cancel₀ _ hq.ne']
  rw [hclip]
  have he : (1 - t) * ((i : ℝ) / 128) + t * (((i : ℝ) + 1) / 128) = ((i : ℝ) + t) / 128 := by ring
  simpa only [he] using (cubic_bernstein_refined_lower a b c d _ _ t hx hy ht).2

/-- Weighted excess of the clipped self-convolution over the original
envelope on one subcell, before applying the width and control scale. -/
private noncomputable def refinedActualSubcell (j i : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  ∫ t in (0 : ℝ)..1,
    let s := ((i : ℝ) + t) / 128
    let u := -13 / 2 + ((j : ℝ) + s) / 10240
    let F := ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)
    let H :=
      cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
        (splineLowerControl d) s
    Real.exp (-u / 2) * ((6 * 10240 * (10 ^ 15 : ℝ) ^ 2) * splineLowerControl F - H)

/-- On a negative-side subcell the weighted excess of the actual clipped
convolution dominates the gain in the lower-envelope certificate. -/
private theorem refined_subcell_integral_le_actual {j i : ℕ} (hj : j < 66560) (hi : i < 128) :
    refinedSubcellIntegral j i ≤ refinedActualSubcell j i := by
  unfold refinedSubcellIntegral refinedActualSubcell
  rcases hctrl : refinedSplineControls j with ⟨a, b, c, d⟩
  dsimp only
  have hs (t : ℝ) :
    (1 - t) * ((i : ℝ) / 128) + t * (((i : ℝ) + 1) / 128) = ((i : ℝ) + t) / 128 := by ring
  simp only [hs]
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  let s (t : ℝ) := ((i : ℝ) + t) / 128
  let u (t : ℝ) := -13 / 2 + ((j : ℝ) + s t) / 10240
  let H (t : ℝ) :=
    cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
      (splineLowerControl d) (s t)
  let G (t : ℝ) :=
    Real.exp (-(u t) / 2) * (q * splineLowerControl (cubicBernstein a b c d (s t) / q) - H t)
  have hG : Continuous G := by
    simp only [G, H, u, s, splineLowerControl, cubicBernstein]
    fun_prop
  refine intervalIntegral.integral_mono_on h01 (Continuous.intervalIntegrable ?_ _ _) ?_ ?_
  · simp only [cubicBernstein]
    fun_prop
  · apply (intervalIntegrable_congr ?_).mp (hG.intervalIntegrable _ _)
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le h01] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hi' : (i : ℝ) + 1 ≤ 128 := by exact_mod_cast Nat.succ_le_of_lt hi
    have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hcell :=
      integral_refined_spline_cell (hj.trans (by decide))
        (show 0 ≤ s t by
          dsimp only [s]; linarith only [hi₀, ht'.1])
        (show s t ≤ 1 by
          dsimp only [s]; linarith only [hi', ht'.2])
    rw [hctrl] at hcell
    dsimp only at hcell
    have hu : u t = ((j : ℝ) + s t) / 10240 - 13 / 2 := by
      dsimp only [u]; ring
    change
      G t =
        Real.exp (-(u t) / 2) *
          (q * splineLowerControl (∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u t - v)) -
            H t)
    unfold G
    rw [hu, hcell]
  · intro t ht
    have hc := refined_subcell_clip_le hj hi ht
    rw [hctrl] at hc
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hc _) (Real.exp_pos _).le

/-- Changing variables back to the physical grid recovers the actual
weighted integral on the subcell. The coarse cubic is evaluated at
the parent-cell coordinate of the same point. -/
private theorem refined_actual_subcell_eq (j i : ℕ) :
    let lo : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
    let hi : ℝ := lo + 1 / (128 * 10240)
    let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
    let (a, b, c, d) := refinedSplineControls j
    refinedActualSubcell j i / (128 * 10240 * q) =
      ∫ u in lo..hi,
        let s := 10240 * (u + 13 / 2) - (j : ℝ)
        let F := ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)
        let H :=
          cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
            (splineLowerControl d) s
        Real.exp (-u / 2) * (splineLowerControl F - H / q) := by
  let lo : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
  let δ : ℝ := 1 / (128 * 10240)
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  rcases hctrl : refinedSplineControls j with ⟨a, b, c, d⟩
  let f (u : ℝ) :=
    Real.exp (-u / 2) *
      (splineLowerControl (∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)) -
        cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
            (splineLowerControl d) (10240 * (u + 13 / 2) - j) /
          q)
  change refinedActualSubcell j i / (128 * 10240 * q) = ∫ u in lo..lo + δ, f u
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) f δ lo
  simp only [mul_zero, mul_one, add_zero, smul_eq_mul] at h
  rw [← h]
  have harg (t : ℝ) : lo + δ * t = -13 / 2 + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 := by
    dsimp only [lo, δ]
    ring
  have hs (t : ℝ) : 10240 * (lo + δ * t + 13 / 2) - (j : ℝ) = ((i : ℝ) + t) / 128 := by
    rw [harg]
    ring
  have he : refinedActualSubcell j i = q * ∫ t in (0 : ℝ)..1, f (lo + δ * t) := by
    rw [refinedActualSubcell, hctrl, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [f]
    rw [hs, harg]
    dsimp only [q]
    ring
  rw [he]
  dsimp only [δ, q]
  ring

/-- The list enumerator in the refinement certificate gives the usual
finite sum over the same subcells. -/
private theorem rational_sum_map_range (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ, ih]

/-- For a selected parent cell the weighted rational gain cannot be negative:
the control gains are nonnegative and all Taylor terms have positive argument. -/
private theorem refined_cell_gain_nonneg {j : ℕ} (hj : j < 66560) : 0 ≤ refinedCellGain j := by
  rw [refined_cell_gain_eq]
  rcases refinedPrefixControls 66560 j with ⟨a, b, c, d⟩
  apply mul_nonneg
  · have h : (j : ℚ) + 1 ≤ 66560 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hj) : ((j + 1 : ℕ) : ℚ) ≤ 66560)
    have hv : 0 ≤ (13 / 4 : ℚ) - ((j : ℚ) + 1) / 20480 := by linarith only [h]
    unfold splineExpTaylor
    exact Finset.sum_nonneg (fun i _ ↦ div_nonneg (pow_nonneg hv _) (Nat.cast_nonneg _))
  · apply List.sum_nonneg
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' : (i : ℝ) + 1 ≤ 128 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        (Nat.cast_le.mpr (Nat.succ_le_of_lt (List.mem_range.mp hi)) : ((i + 1 : ℕ) : ℝ) ≤ 128)
    have hzero : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    apply cubic_refinement_gain_nonneg
    · simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Set.mem_Icc]
      exact ⟨by linarith only [hzero], by linarith only [hi']⟩
    · simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat,
        Set.mem_Icc]
      exact ⟨by linarith only [hzero], by linarith only [hi']⟩

/-- Exact convolution controls for parent cell eight, which only needs the
first nine interior heights of the refined spline. -/
private theorem refined_gain_eight_controls :
    refinedSplineControls 8 =
      (342569432541374352, -590587104653646176, -1605783985935454054, -2680655179983928471) := by
  decide +kernel

/-- The 128 refinement gains in parent cell eight reduce to the two
same-sign blocks and the sign-changing cell between them. -/
private theorem refined_gain_eight_subcells :
    let f (i : ℕ) :=
      cubicRefinementGain 342569432541374352 (-590587104653646176) (-1605783985935454054)
        (-2680655179983928471) ((i : ℚ) / 128) (((i : ℚ) + 1) / 128)
    (∑ i ∈ Finset.range 128, f i) = 271882476520242197520341 / 6144 := by
  let f (i : ℕ) :=
    cubicRefinementGain 342569432541374352 (-590587104653646176) (-1605783985935454054)
      (-2680655179983928471) ((i : ℚ) / 128) (((i : ℚ) + 1) / 128)
  change (∑ i ∈ Finset.range 128, f i) = _
  have h₁ :=
    cubic_gain_dyadic_block (a := 342569432541374352) (b := -590587104653646176) (c :=
      -1605783985935454054) (d := -2680655179983928471) (sign := 1) (slope := -(1 / 3)) 0 15
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (Or.inl ⟨rfl, rfl⟩)
  have h₂ :=
    cubic_gain_dyadic_block (a := 342569432541374352) (b := -590587104653646176) (c :=
      -1605783985935454054) (d := -2680655179983928471) (sign := -1) (slope := 1) 16 112 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (Or.inr ⟨rfl, rfl⟩)
  have hleft :
    (∑ i ∈ Finset.range 15, f i) =
      15 *
        cubicRefinementGain 342569432541374352 (-590587104653646176) (-1605783985935454054)
          (-2680655179983928471) 0 (15 / 128) := by
    simpa only [f, Nat.zero_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      zero_div] using h₁
  have hright :
    (∑ i ∈ Finset.range 112, f (16 + i)) =
      112 *
        cubicRefinementGain 342569432541374352 (-590587104653646176) (-1605783985935454054)
          (-2680655179983928471) (16 / 128) (128 / 128) := by
    convert h₂ using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    simp only [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
  rw [show (128 : ℕ) = 16 + 112 from rfl, Finset.sum_range_add, hright,
    show (16 : ℕ) = 15 + 1 from rfl, Finset.sum_range_succ, hleft]
  decide +kernel

/-- The gain from parent cell eight alone yields this positive lower bound
on the entire rational mass gain. All remaining selected gains are nonnegative. -/
theorem refined_spline_mass_gain_ge_eight : (3 / 10 ^ 21 : ℚ) ≤ refinedSplineMassGain := by
  let scale : ℚ := 4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℚ) ^ 2)
  have h₈ : (3 / 10 ^ 21 : ℚ) ≤ refinedCellGain 8 / scale := by
    rw [refined_cell_gain_eq]
    unfold scale
    rw [refined_prefix_controls_eq (by decide : 8 < 66560) (by decide), refined_gain_eight_controls]
    dsimp only
    rw [rational_sum_map_range]
    simp only [Int.cast_ofNat, Int.cast_neg]
    rw [refined_gain_eight_subcells]
    decide +kernel
  apply h₈.trans
  apply div_le_div_of_nonneg_right _ (by norm_num only [scale])
  change refinedCellGain 8 ≤ refinedCellGain 8 + (refinedGainCells.tail.map refinedCellGain).sum
  apply le_add_of_nonneg_right
  apply List.sum_nonneg
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hbound : refinedGainCells.tail.all (fun k ↦ decide (k < 66560)) = true := by decide +kernel
  exact refined_cell_gain_nonneg (of_decide_eq_true (List.all_eq_true.mp hbound j hj))

/-- A single subcell contributes at least its rational control increment
times one quarter of the Taylor lower bound for its parent cell's weight. -/
private theorem refined_subcell_integral_lower {j i : ℕ} (hj : j < 66560) (hi : i < 128) :
    let (a, b, c, d) := refinedPrefixControls 66560 j
    (splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 : ℝ) *
          (cubicRefinementGain a b c d ((i : ℚ) / 128) (((i : ℚ) + 1) / 128) : ℝ) /
        4 ≤
      refinedSubcellIntegral j i := by
  rw [refined_prefix_controls_eq hj (by decide)]
  unfold refinedSubcellIntegral
  rcases refinedSplineControls j with ⟨a, b, c, d⟩
  have hi' : (i : ℝ) + 1 ≤ 128 := by exact_mod_cast Nat.succ_le_of_lt hi
  have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hx : (((i : ℚ) / 128 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Set.mem_Icc]
    constructor <;> linarith only [hi', hi₀]
  have hy : ((((i : ℚ) + 1) / 128 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat,
      Set.mem_Icc]
    constructor <;> linarith only [hi', hi₀]
  let w (t : ℝ) := Real.exp (-((-13 / 2 : ℝ) + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240) / 2)
  have hw : Continuous w := by
    unfold w; fun_prop
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 : ℝ) ≤ w t :=
    refined_cell_exp_weight hj (by linarith only [hi', ht.2])
  simpa only [Rat.cast_intCast, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_ofNat, w] using cubic_refinement_rat_integral a b c d _ _ hx hy w hw hm

/-- Total weighted integral gain from the selected subcells, with the
physical subcell width and the integer control scale applied. -/
noncomputable def refinedSplineGainIntegral : ℝ :=
  (refinedGainCells.map (fun j ↦ ((List.range 128).map (refinedSubcellIntegral j)).sum)).sum /
    (128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2))

/-- A constant weight and the factor one quarter commute with summation,
so pointwise subcell lower bounds add to a lower bound for the cell. -/
private theorem refined_sum_gain {α : Type*} {l : List α} {f g : α → ℝ} {w : ℝ}
    (h : ∀ i ∈ l, w * f i / 4 ≤ g i) : w * (l.map f).sum / 4 ≤ (l.map g).sum := by
  have hs : (l.map (fun i ↦ (w / 4) * f i)).sum ≤ (l.map g).sum :=
    List.sum_le_sum (fun i hi ↦ (show w / 4 * f i = w * f i / 4 by ring).le.trans (h i hi))
  rw [List.sum_map_mul_left, div_mul_eq_mul_div] at hs
  exact hs

/-- Exact rational arithmetic bounds the total gain in the weighted
integrals of all selected subcells. -/
theorem refined_spline_mass_gain_le : (refinedSplineMassGain : ℝ) ≤ refinedSplineGainIntegral := by
  have hj (j : ℕ) (h : j ∈ refinedGainCells) : j < 66560 := by
    have hb : refinedGainCells.all (fun k ↦ decide (k < 66560)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hb j h)
  have hcell (j : ℕ) (hj' : j ∈ refinedGainCells) :
    (refinedCellGain j : ℝ) / 4 ≤ ((List.range 128).map (refinedSubcellIntegral j)).sum := by
    rw [refined_cell_gain_eq]
    rcases he : refinedPrefixControls 66560 j with ⟨a, b, c, d⟩
    simp only [Rat.cast_mul, Rat.cast_list_sum, List.map_map]
    apply refined_sum_gain
    intro i hi
    have h := refined_subcell_integral_lower (hj j hj') (List.mem_range.mp hi)
    rw [he] at h
    exact h
  have h := refined_sum_gain (w := 1) (fun j hj' ↦ by simpa only [one_mul] using hcell j hj')
  rw [one_mul] at h
  unfold refinedSplineMassGain refinedSplineGainIntegral
  simp only [Rat.cast_div, Rat.cast_list_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    List.map_map]
  rw [show
      (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2)) =
        4 * (128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2))
      by ring,
    ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num only)

/-- The certified positive rational gain also bounds the actual weighted
integral gain, with the physical grid and control normalization included. -/
theorem refined_spline_gain_integral_ge_eight : (3 / 10 ^ 21 : ℝ) ≤ refinedSplineGainIntegral := by
  have h := (Rat.cast_le (K := ℝ)).mpr refined_spline_mass_gain_ge_eight
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at h
  exact h.trans refined_spline_mass_gain_le

/-- The difference from the coarse envelope integrated over the subcells
of one negative-side parent cell. -/
private noncomputable def refinedActualCell (j : ℕ) : ℝ :=
  ((List.range 128).map
      (fun i : ℕ ↦
        let lo : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
        let hi : ℝ := lo + 1 / (128 * 10240)
        let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
        let (a, b, c, d) := refinedSplineControls j
        ∫ u in lo..hi,
          let s := 10240 * (u + 13 / 2) - (j : ℝ)
          let F := ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)
          let H :=
            cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
              (splineLowerControl d) s
          Real.exp (-u / 2) * (splineLowerControl F - H / q))).sum

/-- The total weighted excess of the actual clipped convolution over
the parent-cell envelope, summed over the selected negative-side cells. -/
noncomputable def refinedSplineActualGain : ℝ :=
  (refinedGainCells.map refinedActualCell).sum

/-- The normalized sum equals the sum of the physical weighted integrals
over the selected subcells. -/
private theorem refined_spline_actual_gain_eq :
    (refinedGainCells.map (fun j ↦ ((List.range 128).map (refinedActualSubcell j)).sum)).sum /
        (128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2)) =
      refinedSplineActualGain := by
  unfold refinedSplineActualGain
  let den : ℝ := 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2)
  rw [div_eq_mul_inv _ den, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold refinedActualCell
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← div_eq_mul_inv]
  exact refined_actual_subcell_eq j i

/-- The refined lower envelopes certify part of the gap between the
actual clipped convolution and the original coarse envelope. -/
theorem refined_spline_gain_le_actual : refinedSplineGainIntegral ≤ refinedSplineActualGain := by
  rw [← refined_spline_actual_gain_eq, refinedSplineGainIntegral]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  apply List.sum_le_sum
  intro j hj
  have hb : refinedGainCells.all (fun k ↦ decide (k < 66560)) = true := by decide +kernel
  have hj' : j < 66560 := of_decide_eq_true (List.all_eq_true.mp hb j hj)
  exact List.sum_le_sum (fun i hi ↦ refined_subcell_integral_le_actual hj' (List.mem_range.mp hi))

/-- The actual weighted excess includes the certified positive contribution
from cell eight, with the grid width and height scale applied. -/
theorem refined_spline_actual_gain_ge_eight : (3 / 10 ^ 21 : ℝ) ≤ refinedSplineActualGain :=
  refined_spline_gain_integral_ge_eight.trans refined_spline_gain_le_actual

/-- The actual weighted clipped convolution integrated across a full
negative-side parent cell. -/
private noncomputable def refinedNegativeCell (j : ℕ) : ℝ :=
  ∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
    Real.exp (-u / 2) *
      splineLowerControl (∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))

/-- The subcell partition integrates the entire difference between the
actual weighted clipped convolution and the coarse envelope. -/
private theorem refined_actual_cell_eq (j : ℕ) :
    refinedActualCell j = refinedNegativeCell j - refinedBaseCell true j := by
  let p (i : ℕ) : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
  have hp₀ : p 0 = refinedConvKnot j := by
    simp only [p, refinedConvKnot, Nat.cast_zero]
    ring
  have hp₁ : p 128 = refinedConvKnot (j + 1) := by
    simp only [p, refinedConvKnot, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hstep (i : ℕ) : p i + 1 / (128 * 10240) = p (i + 1) := by
    simp only [p, Nat.cast_add, Nat.cast_one]
    ring
  let F (u : ℝ) := ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
  let f (u : ℝ) := Real.exp (-u / 2) * splineLowerControl (F u)
  have hF : Continuous F := continuous_refined_self_convolution
  have hf : Continuous f := by
    simp only [f, splineLowerControl]; fun_prop
  unfold refinedActualCell refinedBaseCell refinedNegativeCell
  rcases refinedSplineControls j with ⟨a, b, c, d⟩
  let H (u : ℝ) :=
    cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
      (splineLowerControl d) (10240 * (u + 13 / 2) - j)
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  let g (u : ℝ) := Real.exp (-u / 2) * (H u / q)
  let dfg (u : ℝ) := Real.exp (-u / 2) * (splineLowerControl (F u) - H u / q)
  have hg : Continuous g := by
    simp only [g, H, cubicBernstein]; fun_prop
  have hd : Continuous dfg := by
    have he : dfg = fun u ↦ f u - g u := by
      funext u
      simp only [dfg, f, g, mul_sub]
    rw [he]
    exact hf.sub hg
  change
    ((List.range 128).map (fun i ↦ ∫ u in p i..p i + 1 / (128 * 10240), dfg u)).sum =
      (∫ u in refinedConvKnot j..refinedConvKnot (j + 1), f u) -
        ∫ u in refinedConvKnot j..refinedConvKnot (j + 1), g u
  simp only [hstep]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ ↦ hd.intervalIntegrable (p i) (p (i + 1))),
    hp₀, hp₁]
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [dfg, f, g, mul_sub]

/-- The actual selected-cell excess adds to the coarse lower envelope.
The remaining negative cells have nonnegative excess and can be discarded. -/
theorem refined_base_mass_add_gain :
    ((∑ j ∈ Finset.range 66560, refinedBaseCell true j) +
          (∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j))) +
        refinedSplineActualGain ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 := by
  let F (u : ℝ) := ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
  let g (u : ℝ) := Real.exp (-u / 2) * splineLowerControl (F u)
  let f (u : ℝ) := Real.exp (-u / 2) * F u
  let p (j : ℕ) := refinedConvKnot (66560 + j)
  let S := refinedGainCells.toFinset
  have hF : Continuous F := continuous_refined_self_convolution
  have hg : Continuous g := by
    simp only [g, splineLowerControl]; fun_prop
  have hf : Continuous f := by
    dsimp only [f]; fun_prop
  have h₀ : refinedConvKnot 0 = -13 / 2 := by norm_num only [refinedConvKnot, Nat.cast_zero]
  have hz : refinedConvKnot 66560 = 0 := by norm_num only [refinedConvKnot, Nat.cast_ofNat]
  have hp₀ : p 0 = 0 := hz
  have hp₁ : p 512000 = 50 := by norm_num only [p, refinedConvKnot, Nat.reduceAdd, Nat.cast_ofNat]
  have hl :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a :=
      refinedConvKnot) (n := 66560)
      (fun j _ ↦ hg.intervalIntegrable (refinedConvKnot j) (refinedConvKnot (j + 1)))
  have hr :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := p) (n :=
      512000) (fun j _ ↦ hf.intervalIntegrable (p j) (p (j + 1)))
  rw [h₀, hz] at hl
  rw [hp₀, hp₁] at hr
  have hsub : S ⊆ Finset.range 66560 := by
    intro j hj
    apply Finset.mem_range.mpr
    have hb : refinedGainCells.all (fun k ↦ decide (k < 66560)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hb j (List.mem_toFinset.mp hj))
  have hgain :
    refinedSplineActualGain ≤
      ∑ j ∈ Finset.range 66560, (refinedNegativeCell j - refinedBaseCell true j) := by
    unfold refinedSplineActualGain
    rw [← List.sum_toFinset _ (by decide +kernel : refinedGainCells.Nodup)]
    simp only [refined_actual_cell_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j hj _
    exact sub_nonneg.mpr (refined_base_cell_le true ((Finset.mem_range.mp hj).trans (by decide)))
  have hneg :
    (∑ j ∈ Finset.range 66560, refinedBaseCell true j) + refinedSplineActualGain ≤
      ∫ u in (-13 / 2 : ℝ)..0, g u := by
    rw [← hl]
    change _ ≤ ∑ j ∈ Finset.range 66560, refinedNegativeCell j
    rw [Finset.sum_sub_distrib] at hgain
    rw [add_comm (∑ j ∈ Finset.range 66560, refinedBaseCell true j)]
    exact le_sub_iff_add_le.mp hgain
  have hpos :
    (∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j)) ≤ ∫ u in (0 : ℝ)..50, f u := by
    rw [← hr]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : 66560 + j < 578560 := Nat.add_lt_add_left (Finset.mem_range.mp hj) _
    simpa only [p, f, F, ← Nat.add_assoc, Bool.false_eq_true, ite_false] using
      refined_base_cell_le false hj'
  rw [add_right_comm]
  unfold splineTranslatedMass
  simp only [add_zero, sub_zero]
  exact add_le_add hneg hpos

/-- For a logarithmic cutoff of at least 80, the refined explicit-formula
and Chebyshev errors together fit below the quadratic scalar tail bound. -/
private theorem refined_tail_error_lt {S : ℝ} (hS : 80 ≤ S) :
    0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi) < S ^ 2 := by
  have h₀ : 0 ≤ S := by linarith only [hS]
  have hlog := Real.log_nonneg (show 1 ≤ S by linarith only [hS])
  have hexp := Real.exp_le_one_iff.mpr (show -S / 2 ≤ 0 by linarith only [h₀])
  have hπ : 0 < 8 * Real.pi := by linarith only [Real.pi_gt_three]
  have hcoeff : 1.371 / (8 * Real.pi) ≤ (1 : ℝ) / 10 := by
    apply (div_le_iff₀ hπ).mpr
    linarith only [Real.pi_gt_three]
  have hterm :=
    mul_le_mul_of_nonneg_left (show S - Real.log S ≤ S by linarith only [hlog])
      (show 0 ≤ 1.371 * S by positivity)
  have hdiv := div_le_div_of_nonneg_right hterm hπ.le
  have hprod := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg S)
  rw [show 1.371 / (8 * Real.pi) * S ^ 2 = 1.371 * S * S / (8 * Real.pi) by ring] at hprod
  have hsq : 6400 ≤ S ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ S - 80 by linarith only [hS])
        (show 0 ≤ S + 80 by linarith only [h₀])]
  linarith only [hexp, hdiv, hprod, hsq]

/-- A lower bound on the mass-to-norm ratio and the refined prime-sum
estimates imply a strict witness bound past the explicit logarithmic entry point.
The upper prime-sum estimate may discard any nonpositive correction. -/
theorem refined_spline_tail_witness {n : ℕ} {C d c N J P : ℝ} (hC : 0 < C) (hN : 0 < N)
    (hd : 4 / (9 * C ^ 2) < d) (hdc : d < c) (hJ : N * C ≤ J)
    (hL : splineTailEntry d (N * (C - 2 / (3 * Real.sqrt d))) ≤ Real.log n)
    (hBounds :
      let X := d * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X -
              (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤
            P) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hd₀ : 0 < d := (show 0 ≤ 4 / (9 * C ^ 2) by positivity).trans_lt hd
  have hS : 80 ≤ Real.log (d * Real.log n ^ 2) :=
    (le_max_left _ _).trans (spline_log_ge_entry hd₀ hL)
  have hmargin : N * (C - 2 / (3 * Real.sqrt d)) ≤ J - 2 * N / (3 * Real.sqrt d) := by
    rw [mul_sub, ← mul_div_assoc, mul_comm N 2]
    exact sub_le_sub_right hJ _
  exact
    spline_witness_of_explicit_tail hd₀ hdc (spline_margin_pos hC hN hd) hmargin hL
      (mul_lt_mul_of_pos_right (refined_tail_error_lt hS) (Real.exp_pos _)) hBounds

/-- The logarithmic entry point for a target coefficient `c` and a certified
mass-to-norm lower bound `C`. The comparison uses the midpoint of `c` and the
critical coefficient `4 / (9 * C ^ 2)`, with the norm `N` setting the margin. -/
noncomputable def refinedSplineTailEntry (C N c : ℝ) : ℝ :=
  let d := (c + 4 / (9 * C ^ 2)) / 2
  splineTailEntry d (N * (C - 2 / (3 * Real.sqrt d)))

/-- For every real coefficient above the critical value, the midpoint
comparison gives a strict rejecting-prime bound at the explicit entry point.
The prime-sum estimates are required only at the midpoint cutoff. -/
theorem refined_spline_witness_above_threshold {n : ℕ} {C c N J P : ℝ} (hC : 0 < C) (hN : 0 < N)
    (hc : 4 / (9 * C ^ 2) < c) (hJ : N * C ≤ J) (hL : refinedSplineTailEntry C N c ≤ Real.log n)
    (hBounds :
      let d := (c + 4 / (9 * C ^ 2)) / 2
      let X := d * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X -
              (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤
            P) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  exact
    refined_spline_tail_witness (d := (c + 4 / (9 * C ^ 2)) / 2) hC hN (by linarith only [hc])
      (by linarith only [hc]) hJ hL hBounds

/-- Increasing a positive margin can only decrease the logarithmic entry.
The inverse margin decreases, and the formula is increasing in the capped logarithm. -/
private theorem spline_log_entry_antitone {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    splineTailLogEntry B ≤ splineTailLogEntry A := by
  have hB := hA.trans_le hAB
  have hy : max 20 (Real.log B⁻¹) ≤ max 20 (Real.log A⁻¹) :=
    max_le_max le_rfl (Real.log_le_log (inv_pos.mpr hB) (inv_anti₀ hA hAB))
  have hw : 0 < 4 * max 20 (Real.log B⁻¹) :=
    mul_pos (by norm_num only) ((by norm_num only : (0 : ℝ) < 20).trans_le (le_max_left _ _))
  exact
    max_le_max le_rfl
      (add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num only))
        (mul_le_mul_of_nonneg_left
          (Real.log_le_log hw (mul_le_mul_of_nonneg_left hy (by norm_num only)))
          (by norm_num only)))

/-- A smaller positive lower bound on the norm gives a sufficient entry point.
The midpoint stays fixed, and the actual norm improves its positive margin. -/
theorem refined_spline_entry_of_norm_lower {C c N₀ N : ℝ} (hC : 0 < C) (hN₀ : 0 < N₀) (hN : N₀ ≤ N)
    (hc : 4 / (9 * C ^ 2) < c) : refinedSplineTailEntry C N c ≤ refinedSplineTailEntry C N₀ c := by
  let d := (c + 4 / (9 * C ^ 2)) / 2
  have hd : 4 / (9 * C ^ 2) < d := by
    dsimp only [d]; linarith only [hc]
  have hm := spline_margin_pos hC (show (0 : ℝ) < 1 by norm_num only) hd
  rw [one_mul] at hm
  have hmargin := spline_log_entry_antitone (mul_pos hN₀ hm) (mul_le_mul_of_nonneg_right hN hm.le)
  exact
    max_le_max le_rfl
      (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmargin (by norm_num only)))
        (Real.sqrt_nonneg d))

/-- A certified lower bound on the norm suffices in the entry formula for an
arbitrary coefficient above the critical value. The comparison at the
midpoint still uses the actual norm and mass of the trial function. -/
theorem refined_spline_witness_of_norm_lower {n : ℕ} {C c N₀ N J P : ℝ} (hC : 0 < C) (hN₀ : 0 < N₀)
    (hN : N₀ ≤ N) (hc : 4 / (9 * C ^ 2) < c) (hJ : N * C ≤ J)
    (hL : refinedSplineTailEntry C N₀ c ≤ Real.log n)
    (hBounds :
      let d := (c + 4 / (9 * C ^ 2)) / 2
      let X := d * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X -
              (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤
            P) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  refined_spline_witness_above_threshold hC (hN₀.trans_le hN) hc hJ
    ((refined_spline_entry_of_norm_lower hC hN₀ hN hc).trans hL) hBounds

/-- The proposed refined mass-to-norm lower bound places the scalar critical
coefficient strictly between these two exact decimal rationals. -/
theorem refined_spline_critical_interval :
    (0.2700612758898217516114 : ℝ) < 4 / (9 * (1.28285503593182889755 : ℝ) ^ 2) ∧
      4 / (9 * (1.28285503593182889755 : ℝ) ^ 2) < 0.2700612758898217516115 := by
  constructor <;> norm_num only

private theorem refined_endpoint_exp : Real.exp (-(113 : ℝ) / 2) ≤ 3 / 10 ^ 25 := by
  have heq : Real.exp (-(113 : ℝ) / 2) ^ 2 = (Real.exp 1)⁻¹ ^ 113 := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num only
  have hlow : (2.718 : ℝ) ≤ Real.exp 1 :=
    (by norm_num only : (2.718 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have hinv := inv_anti₀ (by norm_num only : (0 : ℝ) < 2.718) hlow
  apply (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num only) (by decide : 2 ≠ 0)).mp
  rw [heq]
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg _)) hinv 113).trans (by norm_num only)

private theorem refined_endpoint_margin :
    (23 / 10 ^ 23 : ℝ) <
      1.2828550359318288975508 - 2 / (3 * Real.sqrt 0.2700612758898217516112) := by
  let r : ℝ := 0.51967420167814926043568745542799242099
  have hr : r ≤ Real.sqrt 0.2700612758898217516112 := Real.le_sqrt_of_sq_le (by norm_num only [r])
  have hdiv :=
    div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 2) (by norm_num only [r] : 0 < 3 * r)
      (mul_le_mul_of_nonneg_left hr (by norm_num only : (0 : ℝ) ≤ 3))
  exact
    (by norm_num only [r] : (23 / 10 ^ 23 : ℝ) < 1.2828550359318288975508 - 2 / (3 * r)).trans_le
      (sub_le_sub_left hdiv _)

private theorem refined_endpoint_scalar_gap {S N : ℝ} (hS : 113 ≤ S) (hN : 2 ≤ N) :
    (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) *
        Real.exp (-S / 2) <
      N * (1.2828550359318288975508 - 2 / (3 * Real.sqrt 0.2700612758898217516112)) := by
  have he :=
    (Real.exp_le_exp.mpr (by linarith only [hS] : -S / 2 ≤ -(113 : ℝ) / 2)).trans
      refined_endpoint_exp
  have hquad :=
    (sq_exp_tail_le (a := 113) (by norm_num only) hS).trans
      (mul_le_mul_of_nonneg_left refined_endpoint_exp (sq_nonneg _))
  have hS₀ : 0 ≤ S := by linarith only [hS]
  have hlog := Real.log_nonneg (by linarith only [hS] : 1 ≤ S)
  have hπ : 0 < 8 * Real.pi := by linarith only [Real.pi_gt_three]
  have hc : 1.371 / (8 * Real.pi) ≤ (1.371 : ℝ) / 24 :=
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
      (by linarith only [Real.pi_gt_three])
  have hweight := mul_le_mul_of_nonneg_left (show S - Real.log S ≤ S by linarith only [hlog]) hS₀
  have ht :=
    mul_le_mul_of_nonneg_right hweight
      (mul_nonneg (div_nonneg (by norm_num only : (0 : ℝ) ≤ 1.371) hπ.le)
        (Real.exp_nonneg (-S / 2)))
  have hbound :=
    mul_le_mul hc hquad (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (by norm_num only : (0 : ℝ) ≤ 1.371 / 24)
  have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) he 2
  have hm :=
    mul_le_mul_of_nonneg_right hN
      ((by norm_num only : (0 : ℝ) ≤ 23 / 10 ^ 23).trans refined_endpoint_margin.le)
  have hm' := mul_lt_mul_of_pos_left refined_endpoint_margin (by norm_num only : (0 : ℝ) < 2)
  simp only [add_mul]
  rw [show
      1.371 * S * (S - Real.log S) / (8 * Real.pi) * Real.exp (-S / 2) =
        S * (S - Real.log S) * (1.371 / (8 * Real.pi) * Real.exp (-S / 2))
      by ring]
  rw [show
      S * S * (1.371 / (8 * Real.pi) * Real.exp (-S / 2)) =
        1.371 / (8 * Real.pi) * (S ^ 2 * Real.exp (-S / 2))
      by ring] at ht
  nlinarith only [he, ht, hbound, hsq, hm, hm']

private theorem refined_endpoint_log_cutoff {L : ℝ} (hL : 10 ^ 25 ≤ L) :
    113 ≤ Real.log (0.2700612758898217516112 * L ^ 2) := by
  have hL₀ := (by norm_num only : (0 : ℝ) < 10 ^ 25).trans_le hL
  have hd : (0 : ℝ) < 0.2700612758898217516112 := by norm_num only
  rw [Real.le_log_iff_exp_le (mul_pos hd (sq_pos_of_pos hL₀))]
  have he : Real.exp 113 = (Real.exp 1) ^ 113 := by
    rw [← Real.exp_natCast_mul]
    norm_num only
  rw [he]
  calc
    _ ≤ (2.72 : ℝ) ^ 113 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num only)) 113
    _ ≤ 0.2700612758898217516112 * (10 ^ 25 : ℝ) ^ 2 := by norm_num only
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL 2) hd.le

/-- With an input logarithm at least `10^25`, the Appendix A mass ratio and the
two prime-sum bounds imply a rejecting prime at the smaller rational endpoint.
The proof compares the numerical error directly at logarithmic cutoff 113. -/
theorem refined_endpoint_witness {n : ℕ} {N J P : ℝ} (hN : 2 ≤ N)
    (hJ : N * 1.2828550359318288975508 ≤ J) (hL : 10 ^ 25 ≤ Real.log n)
    (hBounds :
      let X := 0.2700612758898217516112 * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X -
              (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤
            P) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  let d : ℝ := 0.2700612758898217516112
  let C : ℝ := 1.2828550359318288975508
  have hmargin : N * (C - 2 / (3 * Real.sqrt d)) ≤ J - 2 * N / (3 * Real.sqrt d) := by
    rw [mul_sub, ← mul_div_assoc, mul_comm N 2]
    exact sub_le_sub_right hJ _
  exact
    spline_witness_of_scaled_gap (by norm_num only [d]) hmargin
      ((by norm_num only : (0 : ℝ) < 10 ^ 25).trans_le hL)
      (refined_endpoint_scalar_gap (refined_endpoint_log_cutoff hL) hN) hBounds

/-- Under RH, the Lee–Nosal bound absorbs the Chebyshev jump at the
Appendix A endpoint. The hypotheses supply the jump size and the two
estimates for the same signed prime sum before the jump is absorbed. -/
theorem refined_endpoint_witness_of_jump {n : ℕ} {N J P j : ℝ} (hRH : RiemannHypothesis)
    (hN : 2 ≤ N) (hJ : N * 1.2828550359318288975508 ≤ J) (hj₀ : 0 ≤ j) (hj : j ≤ 1.371)
    (hL : 10 ^ 25 ≤ Real.log n)
    (hBounds :
      let X := 0.2700612758898217516112 * Real.log n ^ 2
      let S := Real.log X
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) -
              (0.38 + 156 * Real.exp (-S / 2)) ≤
            P) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  apply refined_endpoint_witness hN hJ hL (P := P)
  dsimp only
  intro hpass
  let X := 0.2700612758898217516112 * Real.log (n : ℝ) ^ 2
  let S := Real.log X
  let E := S * (S - Real.log S) / (8 * Real.pi)
  have hX : 101 ≤ X :=
    (by norm_num only : (101 : ℝ) ≤ 0.2700612758898217516112 * (10 ^ 25 : ℝ) ^ 2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL 2) (by norm_num only))
  have habs : |Chebyshev.psi X - X| / Real.sqrt X ≤ E :=
    AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH hRH hX
  have hE : 0 ≤ E := (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans habs
  have hneg : -E ≤ (Chebyshev.psi X - X) / Real.sqrt X := by
    have h := div_le_div_of_nonneg_right (neg_abs_le (Chebyshev.psi X - X)) (Real.sqrt_nonneg X)
    rw [neg_div] at h
    exact (neg_le_neg habs).trans h
  have hjump := mul_le_mul_of_nonneg_left hneg hj₀
  have hscale := mul_le_mul_of_nonneg_right hj hE
  obtain ⟨hupper, hlower⟩ := hBounds hpass
  refine ⟨hupper, ?_⟩
  change
    J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) - (0.38 + 156 * Real.exp (-S / 2)) ≤
      P at hlower
  change
    J * Real.sqrt X -
        (0.38 + 156 * Real.exp (-S / 2) + 1.371 * S * (S - Real.log S) / (8 * Real.pi)) ≤
      P
  rw [show 1.371 * S * (S - Real.log S) / (8 * Real.pi) = 1.371 * E by
      dsimp only [E]; ring]
  rw [mul_neg] at hjump
  linarith only [hlower, hjump, hscale]

end PseudoPrime.PrimeTestBounds.MillerRabin
