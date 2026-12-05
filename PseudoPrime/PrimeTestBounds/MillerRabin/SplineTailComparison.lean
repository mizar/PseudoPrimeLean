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
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaTest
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
