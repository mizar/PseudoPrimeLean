/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixPrimePower
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalarShape
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixMiddleGamma
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCutCosine
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedWeightedSplineHeights
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The lower signed prime-power bound above the reflected Fourier cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- From logarithmic cutoff seven, the prime cutoff exceeds the domain threshold
for the Lee–Nosal bound on `ψ`. -/
private theorem prime_cutoff_ge_101 {X : ℝ} (hX : 0 < X) (hS : 7 ≤ Real.log X) : 101 ≤ X := by
  calc
    _ ≤ (2 : ℝ) ^ 7 := by norm_num only
    _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_two.le 7
    _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 7 1).symm
    _ ≤ Real.exp (Real.log X) :=
      Real.exp_le_exp.mpr
        (by simpa only [Nat.cast_ofNat, mul_one] using hS)
    _ = _ := Real.exp_log hX

/-- Under RH the envelope error absorbs the Chebyshev jump for every `X ≥ 101`.
The jump bound and the error in the continuous formula are supplied separately. -/
private theorem refined_envelope_absorb_jump (hRH : RiemannHypothesis) {X J P j : ℝ} (hX : 101 ≤ X)
    (hj₀ : 0 ≤ j) (hj : j ≤ 1.371)
    (hP :
      J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) -
          (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
        P) :
    J * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤ P := by
  let S := Real.log X
  let E := S * (S - Real.log S) / (8 * Real.pi)
  have habs : |Chebyshev.psi X - X| / Real.sqrt X ≤ E :=
    AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH hRH hX
  have hE := (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans habs
  have hneg : -E ≤ (Chebyshev.psi X - X) / Real.sqrt X := by
    have h := div_le_div_of_nonneg_right (neg_abs_le (Chebyshev.psi X - X)) (Real.sqrt_nonneg X)
    rw [neg_div] at h
    exact (neg_le_neg habs).trans h
  have hjump := mul_le_mul_of_nonneg_left hneg hj₀
  have hscale := mul_le_mul_of_nonneg_right hj hE
  rw [mul_neg] at hjump
  unfold refinedMidEnvelopeError
  rw [show refinedMidScalarA * (Real.log X * (Real.log X - Real.log (Real.log X))) = 1.371 * E by
      unfold refinedMidScalarA; dsimp only [E, S]; ring]
  linarith only [hP, hjump, hscale]

/-- Transfer a lower bound for the continuous Appendix A prime-power sum
to the signed sum for a uniform Korselt triple. The RH estimate for the
Chebyshev jump applies from `X = 101`. -/
private theorem refined_prime_lower_of_zeta {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 101 ≤ X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hlow : (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
        refinedAppendixZetaTest (Real.log X) (Real.log m)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  apply refined_envelope_absorb_jump hRH hX hj₀.le hj.le
  have hX₀ : 0 < X := (by norm_num only : (0 : ℝ) < 101).trans_le hX
  have hsigned := refined_appendix_sum_le_signed hn ho hu hprod hp hq hr hX₀ hpass
  rw [refined_appendix_sum_split_zeta hX₀, mul_div_assoc] at hsigned
  have hroot : X / Real.sqrt X = Real.sqrt X := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hX₀).ne').mpr
    exact (Real.mul_self_sqrt hX₀.le).symm
  rw [sub_div, mul_sub, hroot]
  unfold refinedMidPrimeSum
  linarith only [hlow, hsigned]

/-- Under RH and the all-pass hypothesis for a uniform Korselt triple,
weighted remainder estimates imply the signed prime-sum lower bound at
any `X ≥ 101`. The reflected Fourier budget is certified on that range. -/
theorem refined_prime_lower_of_weighted_bounds {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X M K : ℝ}
    (hX : 101 ≤ X) (hK : 0 ≤ K) (hE : 2 * M + K / 2 ≤ 156)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hsize : ∀ u ≥ Real.log X, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2))
    (hdiff : ∀ y > 0, |refinedAppendixRemainder (Real.log X) -
      refinedAppendixRemainder (Real.log X - y)| ≤
      2 * K * Real.exp (-Real.log X / 2) * (Real.exp (y / 2) - 1)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  apply refined_prime_lower_of_zeta hRH hn ho hu hprod hp hq hr hX hpass
  have hX₀ : 0 < X := (by norm_num only : (0 : ℝ) < 101).trans_le hX
  have hS : (155 / 10 ^ 8 : ℝ) ≤ Real.log X := by
    apply (Real.le_log_iff_exp_le hX₀).mpr
    exact ((Real.exp_le_exp.mpr (by norm_num only : (155 / 10 ^ 8 : ℝ) ≤ 1)).trans
      (Real.exp_one_lt_three.le.trans (by norm_num only))).trans hX
  have hlow := refined_zeta_lower_of_weighted_bounds hRH hX₀ hK hsize hdiff
    (refined_angular_fourier_from_origin hS)
  have he := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg (-Real.log X / 2))
  linarith only [hlow, he]

/-- Above 28.251, the short overlap of the translated spline gives a
weighted Appendix A remainder height of 58. -/
private theorem refined_remainder_height_edge {u : ℝ} (hu : 28.251 ≤ u) :
    |refinedAppendixRemainder u| ≤ 58 * Real.exp (-u / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have h₀ : 0 ≤ u := (by norm_num only : (0 : ℝ) ≤ 28.251).trans hu
  have hK := refined_mid_weighted_kernel_edge hu
  change |refinedSplineTranslatedKernel e u| * Real.exp ((u - e) / 2) ≤
    2.56 * max (50 + e - u) 0 at hK
  have hD : max (50 + e - u) 0 ≤ 22 :=
    max_le (by dsimp only [e]; linarith only [hu]) (by norm_num only)
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e])
      (by norm_num only [e])).trans (by norm_num only [e])
  have hKw : |refinedSplineTranslatedKernel e u| * Real.exp (u / 2) ≤ 2.56 * 22 * 1.001 := by
    rw [show u / 2 = (u - e) / 2 + e / 2 by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hD (by norm_num only)))
      he (Real.exp_nonneg _) (by norm_num only)
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  rw [refinedAppendixRemainder, ite_eq_left h₀, refinedAppendixEnvelope,
    refined_spline_clip_kernel_eq h₀]
  have h := mul_le_mul_of_nonneg_right
    (abs_sub (refinedSplineTranslatedKernel e u) (refinedAppendixJump * Real.exp (-u / 2)))
    (Real.exp_nonneg (u / 2))
  rw [add_mul, abs_mul (a := refinedAppendixJump), abs_of_nonneg hj₀.le,
    abs_of_nonneg (Real.exp_nonneg _), mul_assoc refinedAppendixJump, ← Real.exp_add,
    show -u / 2 + u / 2 = 0 by ring, Real.exp_zero, mul_one] at h
  have hB : |refinedSplineTranslatedKernel e u - refinedAppendixJump * Real.exp (-u / 2)| *
      Real.exp (u / 2) ≤ 58 := h.trans (by linarith only [hKw, hj])
  refine ((le_div_iff₀ (Real.exp_pos (u / 2))).mpr hB).trans_eq ?_
  rw [neg_div, Real.exp_neg, div_eq_mul_inv]

/-- From cutoff 28.251 the signed prime-sum lower bound follows from a
weighted difference bound with constant 80. The certified overlap supplies
the weighted height and the clipped partition supplies Fourier decay. -/
theorem refined_prime_lower_of_edge_bounds {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hX : 101 ≤ X) (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hdiff : ∀ y > 0, |refinedAppendixRemainder (Real.log X) -
      refinedAppendixRemainder (Real.log X - y)| ≤
      160 * Real.exp (-Real.log X / 2) * (Real.exp (y / 2) - 1)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  refine refined_prime_lower_of_weighted_bounds (M := 58) (K := 80)
    hRH hn ho hu hprod hp hq hr hX (by norm_num only) (by norm_num only) hpass
    (fun _ h ↦ refined_remainder_height_edge (hS.trans h)) ?_
  simpa only [show (2 : ℝ) * 80 = 160 by norm_num only] using hdiff

/-- If the cutoff is on or past the right support endpoint, the translated
kernel at a short backward displacement has weighted size at most three
times that displacement. -/
private theorem refined_kernel_short_displacement {S y : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S)
    (hy : 0 < y) (hy' : y ≤ 10) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y)| ≤
      (3 * y) * Real.exp (-(S - y) / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have hu : 28.251 ≤ S - y := by linarith only [hS, hy']
  have hK := refined_mid_weighted_kernel_edge hu
  have hD : max (50 + e - (S - y)) 0 ≤ y :=
    max_le (by dsimp only [e]; linarith only [hS]) hy.le
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e])
      (by norm_num only [e])).trans (by norm_num only [e])
  have hB : |refinedSplineTranslatedKernel e (S - y)| * Real.exp ((S - y) / 2) ≤ 3 * y := by
    rw [show (S - y) / 2 = (S - y - e) / 2 + e / 2 by ring, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hD (by norm_num only)))
      he (Real.exp_nonneg _) (mul_nonneg (by norm_num only) hy.le)).trans
      (by linarith only [hy])
  calc
    _ ≤ (3 * y) / Real.exp ((S - y) / 2) := (le_div_iff₀ (Real.exp_pos _)).mpr hB
    _ = _ := by rw [neg_div, Real.exp_neg, div_eq_mul_inv]

/-- The exact right-hand remainder and the shrinking overlap near its
endpoint give a weighted difference bound with constant 100. -/
private theorem refined_gamma_diff_at_support {S y : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S)
    (hy : 0 < y) :
    |refinedAppendixRemainder S - refinedAppendixRemainder (S - y)| ≤
      200 * Real.exp (-S / 2) * (Real.exp (y / 2) - 1) := by
  let j := refinedAppendixJump
  let a := Real.exp (-S / 2)
  let b := Real.exp (y / 2)
  obtain ⟨hj₀, hj₁⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  have hj : j ≤ 2 := hj₁.le.trans (by norm_num only)
  have ha : 0 ≤ a := Real.exp_nonneg _
  have hb : 1 + y / 2 ≤ b := by simpa only [add_comm] using Real.add_one_le_exp (y / 2)
  have hb₀ : 0 ≤ b - 1 := by linarith only [hb, hy]
  have hExp : Real.exp (-(S - y) / 2) = a * b := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [refined_remainder_right_exact hS]
  change |-j * a - refinedAppendixRemainder (S - y)| ≤ 200 * a * (b - 1)
  rcases le_or_gt y 10 with hshort | hlong
  · have hpos : 0 ≤ S - y := by linarith only [hS, hshort]
    let F := refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y)
    have hF : |F| ≤ (3 * y) * (a * b) := by
      simpa only [F, hExp] using refined_kernel_short_displacement hS hy hshort
    rw [refinedAppendixRemainder, ite_eq_left hpos, refinedAppendixEnvelope,
      refined_spline_clip_kernel_eq hpos, hExp]
    change |-j * a - (F - j * (a * b))| ≤ _
    rw [show -j * a - (F - j * (a * b)) = j * (a * (b - 1)) - F by ring]
    have hj' := mul_le_mul_of_nonneg_right hj hb₀
    have hyb : y * b ≤ 12 * (b - 1) := by
      have h := mul_le_mul_of_nonneg_right hshort hb₀
      nlinarith only [h, hb]
    calc
      _ ≤ |j * (a * (b - 1))| + |F| := abs_sub _ _
      _ ≤ j * (a * (b - 1)) + (3 * y) * (a * b) := by
        rw [abs_of_nonneg (mul_nonneg hj₀.le (mul_nonneg ha hb₀))]
        exact add_le_add le_rfl hF
      _ = (j * (b - 1) + 3 * (y * b)) * a := by ring
      _ ≤ (200 * (b - 1)) * a :=
        mul_le_mul_of_nonneg_right (by linarith only [hj', hyb, hb₀]) ha
      _ = _ := by ring
  · have hsize := refined_remainder_certified_of_boundary refined_boundary_controls_certified
      (S - y)
    rw [hExp] at hsize
    have hlong' : 6 ≤ b := by linarith only [hb, hlong]
    calc
      _ ≤ |-j * a| + |refinedAppendixRemainder (S - y)| := abs_sub _ _
      _ ≤ j * a + 150 * (a * b) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hj₀.le, abs_of_nonneg ha]
        exact add_le_add le_rfl hsize
      _ = (j + 150 * b) * a := by ring
      _ ≤ (200 * (b - 1)) * a :=
        mul_le_mul_of_nonneg_right (by linarith only [hj, hlong']) ha
      _ = _ := by ring

/-- Under RH and the uniform all-pass hypothesis, the signed prime-sum
lower bound is certified from the exact right support endpoint onward. -/
theorem refined_prime_lower_at_support {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hX : 0 < X) (hS : 50 + 155 / 10 ^ 8 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  have hX' := prime_cutoff_ge_101 hX ((by norm_num only :
    (7 : ℝ) ≤ 50 + 155 / 10 ^ 8).trans hS)
  refine refined_prime_lower_of_weighted_bounds (M := 2) (K := 100)
    hRH hn ho hu hprod hp hq hr hX' (by norm_num only) (by norm_num only) hpass ?_ ?_
  · intro u hu
    rw [refined_remainder_right_exact (hS.trans hu), abs_mul, abs_neg, abs_of_nonneg hj₀.le,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hj.le.trans (by norm_num only)) (Real.exp_nonneg _)
  · intro y hy
    simpa only [show (2 : ℝ) * 100 = 200 by norm_num only] using
      refined_gamma_diff_at_support hS hy

/-- For a uniform Korselt triple passing all prime bases up to `X`, the certified reflected
Fourier and arithmetic estimates give the signed prime-sum lower bound on `log X ≥ 53`. -/
theorem refined_prime_lower_log53 {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 53 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X :=
  refined_prime_lower_at_support hRH hn ho hu hprod hp hq hr hX
    ((by norm_num only : (50 + 155 / 10 ^ 8 : ℝ) ≤ 53).trans hS) hpass

end PseudoPrime.PrimeTestBounds.MillerRabin
