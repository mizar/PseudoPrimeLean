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
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixMiddleGamma
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCutCosine
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedTailKernelDifference
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleGammaBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedWeightedSplineHeights
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedRemainderBound
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
      Real.exp_le_exp.mpr (by simpa only [Nat.cast_ofNat, mul_one] using hS)
    _ = _ := Real.exp_log hX

/-- Under RH the envelope error absorbs the Chebyshev jump for every `X ≥ 101`.
The jump bound and the error in the continuous formula are supplied separately. -/
private theorem refined_envelope_absorb_jump (hRH : RiemannHypothesis) {X J P j b : ℝ}
    (hX : 101 ≤ X) (hj₀ : 0 ≤ j) (hj : j ≤ 1.371)
    (hP :
      J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) -
          (0.38 + 156 * Real.exp (-Real.log X / 2) + b) ≤
        P) :
    J * Real.sqrt X - (refinedMidEnvelopeError (Real.log X) + b) ≤ P := by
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

/-- Transfer the continuous Appendix A estimate to the signed sum, keeping the
Chebyshev jump as an explicit term. -/
private theorem refined_prime_lower_with_jump {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X b : ℝ} (hX : 0 < X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hlow :
      (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
          (0.38 + 156 * Real.exp (-Real.log X / 2) + b) ≤
        ∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixZetaTest (Real.log X) (Real.log m)) :
    refinedAppendixMass * Real.sqrt X +
          refinedAppendixJump * ((Chebyshev.psi X - X) / Real.sqrt X) -
        (0.38 + 156 * Real.exp (-Real.log X / 2) + b) ≤
      refinedMidPrimeSum hp hq hr X := by
  have hsigned := refined_appendix_sum_le_signed hn ho hu hprod hp hq hr hX hpass
  rw [refined_appendix_sum_split_zeta hX, mul_div_assoc] at hsigned
  have hroot : X / Real.sqrt X = Real.sqrt X := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hX).ne').mpr
    exact (Real.mul_self_sqrt hX.le).symm
  rw [sub_div, mul_sub, hroot]
  unfold refinedMidPrimeSum
  linarith only [hlow, hsigned]

/-- Absorb the Chebyshev jump using the Lee–Nosal estimate at cutoffs at least 101. -/
private theorem refined_prime_lower_of_zeta {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X b : ℝ} (hX : 101 ≤ X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hlow :
      (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
          (0.38 + 156 * Real.exp (-Real.log X / 2) + b) ≤
        ∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixZetaTest (Real.log X) (Real.log m)) :
    refinedAppendixMass * Real.sqrt X - (refinedMidEnvelopeError (Real.log X) + b) ≤
      refinedMidPrimeSum hp hq hr X := by
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  exact
    refined_envelope_absorb_jump hRH hX hj₀.le hj.le
      (refined_prime_lower_with_jump hn ho hu hprod hp hq hr
        ((by norm_num only : (0 : ℝ) < 101).trans_le hX) hpass hlow)

/-- Under RH and the all-pass hypothesis for a uniform Korselt triple,
weighted remainder estimates imply the signed prime-sum lower bound at
any `X ≥ 101`. The reflected Fourier budget is certified on that range. -/
theorem refined_prime_lower_of_weighted_bounds {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X M K : ℝ} (hX : 101 ≤ X)
    (hK : 0 ≤ K) (hE : 2 * M + K / 2 ≤ 156)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hsize : ∀ u ≥ Real.log X, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2))
    (hdiff :
      ∀ y > 0,
        |refinedAppendixRemainder (Real.log X) - refinedAppendixRemainder (Real.log X - y)| ≤
          2 * K * Real.exp (-Real.log X / 2) * (Real.exp (y / 2) - 1)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  refine
    (sub_le_sub_left (le_of_eq (add_zero _)) _).trans
      (refined_prime_lower_of_zeta (b := 0) hRH hn ho hu hprod hp hq hr hX hpass ?_)
  have hX₀ : 0 < X := (by norm_num only : (0 : ℝ) < 101).trans_le hX
  have hS : (155 / 10 ^ 8 : ℝ) ≤ Real.log X := by
    apply (Real.le_log_iff_exp_le hX₀).mpr
    exact
      ((Real.exp_le_exp.mpr (by norm_num only : (155 / 10 ^ 8 : ℝ) ≤ 1)).trans
            (Real.exp_one_lt_three.le.trans (by norm_num only))).trans
        hX
  have hlow :=
    refined_zeta_lower_of_weighted_bounds hRH hX₀ hK hsize hdiff
      (refined_angular_fourier_from_origin hS)
  have he := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg (-Real.log X / 2))
  linarith only [hlow, he]

/-- Above 28.251, an overlap length bound gives a weighted remainder
height after allowing for the translation and the removed jump. -/
private theorem refined_remainder_height_overlap {u D M : ℝ} (hu : 28.251 ≤ u)
    (hD : max (50 + 155 / 10 ^ 8 - u) 0 ≤ D) (hM : 2.56 * D * 1.001 + 1.371 ≤ M) :
    |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have h₀ : 0 ≤ u := (by norm_num only : (0 : ℝ) ≤ 28.251).trans hu
  have hK := refined_mid_weighted_kernel_edge hu
  change
    |refinedSplineTranslatedKernel e u| * Real.exp ((u - e) / 2) ≤ 2.56 * max (50 + e - u) 0 at hK
  have hD₀ : 0 ≤ D := (le_max_right _ _).trans hD
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  have hKw : |refinedSplineTranslatedKernel e u| * Real.exp (u / 2) ≤ 2.56 * D * 1.001 := by
    rw [show u / 2 = (u - e) / 2 + e / 2 by ring, Real.exp_add, ← mul_assoc]
    exact
      mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hD (by norm_num only))) he (Real.exp_nonneg _)
        (mul_nonneg (by norm_num only) hD₀)
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  rw [refinedAppendixRemainder, ite_eq_left h₀, refinedAppendixEnvelope,
    refined_spline_clip_kernel_eq h₀]
  have h :=
    mul_le_mul_of_nonneg_right
      (abs_sub (refinedSplineTranslatedKernel e u) (refinedAppendixJump * Real.exp (-u / 2)))
      (Real.exp_nonneg (u / 2))
  rw [add_mul, abs_mul (a := refinedAppendixJump), abs_of_nonneg hj₀.le,
    abs_of_nonneg (Real.exp_nonneg _), mul_assoc refinedAppendixJump, ← Real.exp_add,
    show -u / 2 + u / 2 = 0 by ring, Real.exp_zero, mul_one] at h
  have hB :
    |refinedSplineTranslatedKernel e u - refinedAppendixJump * Real.exp (-u / 2)| *
        Real.exp (u / 2) ≤
      M :=
    h.trans (by linarith only [hKw, hj, hM])
  refine ((le_div_iff₀ (Real.exp_pos (u / 2))).mpr hB).trans_eq ?_
  rw [neg_div, Real.exp_neg, div_eq_mul_inv]

/-- The overlap length is at most 22 from cutoff 28.251. -/
private theorem refined_remainder_height_edge {u : ℝ} (hu : 28.251 ≤ u) :
    |refinedAppendixRemainder u| ≤ 58 * Real.exp (-u / 2) :=
  refined_remainder_height_overlap hu
    (max_le (by linarith only [hu] : 50 + 155 / 10 ^ 8 - u ≤ (22 : ℝ)) (by norm_num only))
    (by norm_num only)

/-- From cutoff 28.251 the signed prime-sum lower bound follows from a
weighted difference bound with constant 80. The certified overlap supplies
the weighted height and the clipped partition supplies Fourier decay. -/
theorem refined_prime_lower_of_edge_bounds {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 101 ≤ X)
    (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hdiff :
      ∀ y > 0,
        |refinedAppendixRemainder (Real.log X) - refinedAppendixRemainder (Real.log X - y)| ≤
          160 * Real.exp (-Real.log X / 2) * (Real.exp (y / 2) - 1)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  refine
    refined_prime_lower_of_weighted_bounds (M := 58) (K := 80) hRH hn ho hu hprod hp hq hr hX
      (by norm_num only) (by norm_num only) hpass
      (fun _ h ↦ refined_remainder_height_edge (hS.trans h)) ?_
  simpa only [show (2 : ℝ) * 80 = 160 by norm_num only] using hdiff

/-- Turn a short kernel difference into a remainder difference by allowing
for the exponential jump and comparing both exponentials at the right endpoint. -/
private theorem refined_remainder_short_diff {S y C : ℝ} (hS : 1 ≤ S) (hy : 0 < y) (hy' : y ≤ 1)
    (hF :
      |refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y) -
            refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y + y)| ≤
        (15 * y + C * (1 - Real.exp (-y / 2))) * Real.exp (-(S - y) / 2)) :
    |refinedAppendixRemainder S - refinedAppendixRemainder (S - y)| ≤
      (C + 47) * Real.exp (-S / 2) * (Real.exp (y / 2) - 1) := by
  let e : ℝ := 155 / 10 ^ 8
  let F := refinedSplineTranslatedKernel e
  let a := Real.exp (-S / 2)
  let b := Real.exp (y / 2)
  let j := refinedAppendixJump
  have ha : 0 ≤ a := Real.exp_nonneg _
  have hb : 1 + y / 2 ≤ b := by simpa only [add_comm] using Real.add_one_le_exp (y / 2)
  have hb₀ : 0 ≤ b - 1 := by linarith only [hb, hy]
  have hud : 0 ≤ S - y := by linarith only [hS, hy']
  have hExp : Real.exp (-(S - y) / 2) = a * b := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hInv : Real.exp (-y / 2) * b = 1 := by
    rw [← Real.exp_add, show -y / 2 + y / 2 = 0 by ring, Real.exp_zero]
  rw [sub_add_cancel, abs_sub_comm, hExp] at hF
  have hFb : |F S - F (S - y)| ≤ (15 * (y * b) + C * (b - 1)) * a := by
    refine hF.trans_eq ?_
    have hprod : (1 - Real.exp (-y / 2)) * b = b - 1 := by rw [sub_mul, hInv, one_mul]
    calc
      _ = (15 * (y * b) + C * ((1 - Real.exp (-y / 2)) * b)) * a := by ring
      _ = _ := by rw [hprod]
  have hyb : y * b ≤ 3 * (b - 1) := by
    have h := mul_le_mul_of_nonneg_right hy' hb₀
    nlinarith only [h, hb]
  obtain ⟨hj₀, hj₁⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  have hj : j ≤ 2 := hj₁.le.trans (by norm_num only)
  have hG (u : ℝ) (hu : 0 ≤ u) : refinedAppendixRemainder u = F u - j * Real.exp (-u / 2) := by
    rw [refinedAppendixRemainder, ite_eq_left hu, refinedAppendixEnvelope,
      refined_spline_clip_kernel_eq hu]
  rw [hG S (by linarith only [hS]), hG (S - y) hud, hExp]
  change |F S - j * a - (F (S - y) - j * (a * b))| ≤ (C + 47) * a * (b - 1)
  rw [show F S - j * a - (F (S - y) - j * (a * b)) = (F S - F (S - y)) + j * (a * (b - 1)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hj₀.le (mul_nonneg ha hb₀))]
  have hjb := mul_le_mul_of_nonneg_right hj hb₀
  have hUp : (15 * (y * b) + C * (b - 1)) + j * (b - 1) ≤ (C + 47) * (b - 1) := by
    nlinarith only [hyb, hjb]
  calc
    _ ≤ (15 * (y * b) + C * (b - 1)) * a + j * (a * (b - 1)) := add_le_add hFb le_rfl
    _ = ((15 * (y * b) + C * (b - 1)) + j * (b - 1)) * a := by ring
    _ ≤ ((C + 47) * (b - 1)) * a := mul_le_mul_of_nonneg_right hUp ha
    _ = _ := by ring

/-- The exponential decay at and beyond the split point bounds the tail integral. -/
private theorem refined_exp_gamma_split {y : ℝ} (hy : 1 ≤ y) : Real.exp (-2 * y) ≤ 0.136 := by
  have h₁ : (2.718 : ℝ) ≤ Real.exp 1 :=
    (by norm_num only : (2.718 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have hp : (2.718 : ℝ) ^ 2 ≤ Real.exp (2 * y) := by
    refine (pow_le_pow_left₀ (by norm_num only) h₁ 2).trans ?_
    rw [pow_two, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hy])
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (by norm_num only) hp).trans (by norm_num only)

/-- Past one unit, the Gamma remainder kernel is bounded by a
fixed multiple of its exponential numerator. -/
private theorem refined_gamma_remainder_far {y : ℝ} (hy : 1 < y) :
    splineGammaRemainderKernel y ≤ 1.16 * Real.exp (-(5 / 2) * y) := by
  have he := refined_exp_gamma_split hy.le
  have hd : 0 < 1 - Real.exp (-2 * y) := by linarith only [he]
  rw [splineGammaRemainderKernel, div_le_iff₀ hd]
  nlinarith only [mul_nonneg (Real.exp_nonneg (-(5 / 2) * y)) (sub_nonneg.mpr he),
    Real.exp_nonneg (-(5 / 2) * y)]

/-- Splitting the Gamma remainder at one uses the short
convolution difference near the origin and exponential decay afterwards. -/
private theorem refined_gamma_bound_of_split {S M D B : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hsize : |refinedAppendixRemainder S| ≤ M * Real.exp (-S / 2))
    (hdiff :
      ∀ y : ℝ,
        0 < y →
          y ≤ 1 →
          |refinedAppendixRemainder S - refinedAppendixRemainder (S - y)| ≤
            D * Real.exp (-S / 2) * (Real.exp (y / 2) - 1))
    (hB : D / 6 + 0.07888 * (M + 150) ≤ B) :
    let g (y : ℝ) :=
      splineGammaRemainderKernel y * (refinedAppendixRemainder S - refinedAppendixRemainder (S - y))
    MeasureTheory.IntegrableOn g (Set.Ioi 0) ∧
      |∫ y in Set.Ioi (0 : ℝ), g y| ≤ B * Real.exp (-S / 2) := by
  let a := Real.exp (-S / 2)
  let c : ℝ := 1
  let G := refinedAppendixRemainder
  let g (y : ℝ) := splineGammaRemainderKernel y * (G S - G (S - y))
  have ha : 0 ≤ a := Real.exp_nonneg _
  have hM₀ : 0 ≤ M + 150 := by linarith only [hM]
  have hGc := continuous_refined_appendix_remainder refined_boundary_controls_certified
  have hKm : Measurable splineGammaRemainderKernel := by
    unfold splineGammaRemainderKernel; fun_prop
  have hm : Measurable g :=
    hKm.mul (continuous_const.sub (hGc.comp (continuous_const.sub continuous_id))).measurable
  have band {I : Set ℝ} {w : ℝ → ℝ} (hI : MeasurableSet I) (hw : MeasureTheory.IntegrableOn w I)
    (h : ∀ y ∈ I, ‖g y‖ ≤ w y) :
    MeasureTheory.IntegrableOn g I ∧ ‖∫ y in I, g y‖ ≤ ∫ y in I, w y := by
    have hae : ∀ᵐ y ∂MeasureTheory.volume.restrict I, ‖g y‖ ≤ w y :=
      (MeasureTheory.ae_restrict_iff' hI).2 (Filter.Eventually.of_forall h)
    exact ⟨hw.mono' hm.aestronglyMeasurable hae, MeasureTheory.norm_integral_le_of_norm_le hw hae⟩
  have hShort :=
    band (I := Set.Ioc 0 c) measurableSet_Ioc
      (((integrableOn_exp_neg_Ioi 0).mono_set Set.Ioc_subset_Ioi_self).const_mul (D * a / 4))
      (fun y hy ↦ by
        have hy₀ : 0 < y := hy.1
        have hq := (spline_gamma_kernel_mul_le hy₀).1
        rw [Real.norm_eq_abs]
        change |splineGammaRemainderKernel y * _| ≤ _
        rw [abs_mul, abs_of_nonneg hq]
        calc
          _ ≤ splineGammaRemainderKernel y * (D * a * (Real.exp (y / 2) - 1)) :=
            mul_le_mul_of_nonneg_left (hdiff y hy₀ hy.2) hq
          _ = (D * a) * (splineGammaRemainderKernel y * (Real.exp (y / 2) - 1)) := by ring
          _ ≤ (D * a) * (Real.exp (-y) / 4) :=
            mul_le_mul_of_nonneg_left (appendix_gamma_kernel_quarter hy₀) (mul_nonneg hD ha)
          _ = _ := by ring)
  have hNegExp : MeasureTheory.IntegrableOn (fun y : ℝ ↦ Real.exp (-2 * y)) (Set.Ioi c) :=
    integrableOn_exp_mul_Ioi (by norm_num only : (-2 : ℝ) < 0) c
  have hLong :=
    band (I := Set.Ioi c) measurableSet_Ioi (hNegExp.const_mul (1.16 * (M + 150) * a))
      (fun y hy ↦ by
        have hy₀ : 0 < y := (by norm_num only [c] : 0 < c).trans hy
        have hq := (spline_gamma_kernel_mul_le hy₀).1
        have hb := Real.one_le_exp (by linarith only [hy₀] : 0 ≤ y / 2)
        have hE : Real.exp (-(S - y) / 2) = a * Real.exp (y / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hLeft :=
          refined_remainder_certified_of_boundary refined_boundary_controls_certified (S - y)
        rw [hE] at hLeft
        have hd : |G S - G (S - y)| ≤ (M + 150) * a * Real.exp (y / 2) := by
          refine (abs_sub _ _).trans ?_
          exact
            (add_le_add hsize hLeft).trans
              (by nlinarith only [mul_nonneg (mul_nonneg hM ha) (sub_nonneg.mpr hb)])
        rw [Real.norm_eq_abs]
        change |splineGammaRemainderKernel y * _| ≤ _
        rw [abs_mul, abs_of_nonneg hq]
        refine
          (mul_le_mul (refined_gamma_remainder_far hy) hd (abs_nonneg _)
                (mul_nonneg (by norm_num only) (Real.exp_nonneg _))).trans_eq
            ?_
        rw [show
            (1.16 * Real.exp (-(5 / 2) * y)) * ((M + 150) * a * Real.exp (y / 2)) =
              1.16 * (M + 150) * a * (Real.exp (-(5 / 2) * y) * Real.exp (y / 2))
            by ring,
          ← Real.exp_add, show -(5 / 2) * y + y / 2 = -2 * y by ring])
  have hc : (0 : ℝ) ≤ c := by norm_num only [c]
  have hsplit :=
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hShort.1 hLong.1
  rw [Set.Ioc_union_Ioi_eq_Ioi hc] at hsplit
  have hshr : (∫ y in Set.Ioc 0 c, Real.exp (-y)) ≤ 2 / 3 := by
    have hI :=
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_exp_neg_Ioi 0).mono_set (fun _ (hy : _ ∈ Set.Ioc (0 : ℝ) c) ↦ hy.1))
        (integrableOn_exp_neg_Ioi c)
    rw [Set.Ioc_union_Ioi_eq_Ioi hc, integral_exp_neg_Ioi_zero, integral_exp_neg_Ioi] at hI
    have he : (1 / 3 : ℝ) ≤ Real.exp (-c) := by
      rw [Real.exp_neg, ← one_div]
      exact
        one_div_le_one_div_of_le (Real.exp_pos _)
          ((Real.exp_le_exp.mpr (by norm_num only [c])).trans Real.exp_one_lt_three.le)
    linarith only [hI, he]
  have hExp : Real.exp (-2 * c) ≤ 0.136 := refined_exp_gamma_split le_rfl
  refine ⟨Set.Ioc_union_Ioi_eq_Ioi hc ▸ hShort.1.union hLong.1, ?_⟩
  rw [← Real.norm_eq_abs, hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hShort.2 hLong.2).trans ?_)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by norm_num only : (-2 : ℝ) < 0)]
  have h₁ :=
    mul_le_mul_of_nonneg_left hshr (div_nonneg (mul_nonneg hD ha) (by norm_num only : (0 : ℝ) ≤ 4))
  have h₂ := mul_le_mul_of_nonneg_left hExp (mul_nonneg hM₀ ha)
  have h₃ := mul_le_mul_of_nonneg_right hB ha
  change (D * a / 4) * _ + 1.16 * (M + 150) * a * (-Real.exp (-2 * c) / (-2)) ≤ B * a
  nlinarith only [h₁, h₂, h₃]

/-- The continuous formula has a uniform remainder from logarithmic cutoff 28.251. -/
private theorem refined_zeta_at_log28 (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hS : 28.251 ≤ Real.log X) :
    (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest (Real.log X) (Real.log m) := by
  have hdiff (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :=
    refined_remainder_short_diff (by linarith only [hS]) hy hy'
      (refined_mid_kernel_difference (by linarith only [hS, hy']) hy.le
        (refined_spline_linear_weighted_le refined_weighted_sample))
  obtain ⟨hQ, hΓ⟩ :=
    refined_gamma_bound_of_split (B := 36) (M := 58) (D := 116) (by norm_num only)
      (by norm_num only) (refined_remainder_height_edge hS)
      (by simpa only [show (69 : ℝ) + 47 = 116 by norm_num only] using hdiff) (by norm_num only)
  have hf : (155 / 10 ^ 8 : ℝ) ≤ Real.log X :=
    (by norm_num only : (155 / 10 ^ 8 : ℝ) ≤ 28.251).trans hS
  have hb :=
    refined_zeta_lower_of_gamma_bound hRH hX (fun _ h ↦ refined_remainder_height_edge (hS.trans h))
      hQ hΓ (refined_angular_fourier_from_origin hf)
  linarith only [hb, Real.exp_nonneg (-Real.log X / 2)]

/-- Under RH and the uniform all-pass hypothesis, the signed prime-sum
lower bound holds from logarithmic cutoff 28.251. -/
theorem refined_prime_lower_log28 {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  have hX' := prime_cutoff_ge_101 hX ((by norm_num only : (7 : ℝ) ≤ 28.251).trans hS)
  simpa only [add_zero] using
    (refined_prime_lower_of_zeta (b := 0) hRH hn ho hu hprod hp hq hr hX' hpass
      (by simpa only [add_zero] using refined_zeta_at_log28 hRH hX hS))

/-- A one-sided Chebyshev deficit supplies the jump correction for a given
lower bound on the continuous remainder. -/
private theorem refined_prime_lower_from_psi {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X B b J : ℝ} (hX : 0 < X)
    (hJ : 0 < refinedAppendixJump ∧ refinedAppendixJump < J) (hB : 0 ≤ B)
    (hpsi : X - B * Real.sqrt X ≤ Chebyshev.psi X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hZ :
      (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
          (0.38 + 156 * Real.exp (-Real.log X / 2) + b) ≤
        ∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixZetaTest (Real.log X) (Real.log m)) :
    refinedAppendixMass * Real.sqrt X - (0.38 + 156 * Real.exp (-Real.log X / 2) + b + J * B) ≤
      refinedMidPrimeSum hp hq hr X := by
  obtain ⟨hj₀, hj⟩ := hJ
  have hnorm : -B ≤ (Chebyshev.psi X - X) / Real.sqrt X := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hX)).mpr
    linarith only [hpsi]
  have hjump := mul_le_mul_of_nonneg_left hnorm hj₀.le
  have hcap := mul_le_mul_of_nonneg_right hj.le hB
  have h := refined_prime_lower_with_jump hn ho hu hprod hp hq hr hX hpass hZ
  rw [mul_neg] at hjump
  linarith only [h, hjump, hcap]

/-- A one-sided Chebyshev deficit at the cutoff supplies the jump correction
in the signed prime sum from logarithmic cutoff 28.251. -/
theorem refined_prime_lower_log28_of_psi {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X B : ℝ} (hX : 0 < X)
    (hS : 28.251 ≤ Real.log X) (hB : 0 ≤ B) (hpsi : X - B * Real.sqrt X ≤ Chebyshev.psi X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - (0.38 + 156 * Real.exp (-Real.log X / 2) + 1.371 * B) ≤
      refinedMidPrimeSum hp hq hr X := by
  simpa only [add_zero] using
    refined_prime_lower_from_psi (b := 0) hn ho hu hprod hp hq hr hX
      (refined_appendix_jump_bounds refined_boundary_controls_certified) hB hpsi hpass
      (by simpa only [add_zero] using refined_zeta_at_log28 hRH hX hS)

/-- The Lee–Nosal deficit under RH enters the signed lower bound with
coefficient 1.37021, using the sharper bound for the certified boundary. -/
theorem refined_prime_lower_log28_sharp {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let S := Real.log X
    refinedAppendixMass * Real.sqrt X -
        (0.38 + 156 * Real.exp (-S / 2) + 1.37021 * (S * (S - Real.log S) / (8 * Real.pi))) ≤
      refinedMidPrimeSum hp hq hr X := by
  let S := Real.log X
  let B := S * (S - Real.log S) / (8 * Real.pi)
  have h101 := prime_cutoff_ge_101 hX ((by norm_num only : (7 : ℝ) ≤ 28.251).trans hS)
  have ha : |Chebyshev.psi X - X| / Real.sqrt X ≤ B :=
    AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH hRH h101
  have hB := (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg X)).trans ha
  have hdef := (div_le_iff₀ (Real.sqrt_pos.mpr hX)).mp ha
  have hpsi : X - B * Real.sqrt X ≤ Chebyshev.psi X := by
    linarith only [hdef, neg_le_abs (Chebyshev.psi X - X)]
  simpa only [add_zero] using
    refined_prime_lower_from_psi (b := 0) hn ho hu hprod hp hq hr hX
      (refined_appendix_jump_sharp refined_boundary_controls_certified) hB hpsi hpass
      (by simpa only [add_zero] using refined_zeta_at_log28 hRH hX hS)

/-- From cutoff 23 the low kernel bound and the jump give weighted height 76.
From cutoff 28.251 the existing overlap estimate is stronger. -/
private theorem refined_remainder_height_log23 {u : ℝ} (hu : 23 ≤ u) :
    |refinedAppendixRemainder u| ≤ 76 * Real.exp (-u / 2) := by
  rcases le_or_gt 28.251 u with h | h
  · exact
      (refined_remainder_height_edge h).trans
        (mul_le_mul_of_nonneg_right (by norm_num only) (Real.exp_nonneg _))
  let e : ℝ := 155 / 10 ^ 8
  have hu₀ : 0 ≤ u := by linarith only [hu]
  have hF := refined_low_kernel_weighted_le hu
  change |refinedSplineTranslatedKernel e u| * Real.exp (u / 2) ≤ _ at hF
  have hBound : |refinedSplineTranslatedKernel e u| ≤ 74 * Real.exp (-u / 2) := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (hF.trans (by linarith only [h]))
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  rw [refinedAppendixRemainder, ite_eq_left hu₀, refinedAppendixEnvelope,
    refined_spline_clip_kernel_eq hu₀]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hj₀.le, abs_of_nonneg (Real.exp_nonneg _)]
  linarith only [hBound,
    mul_le_mul_of_nonneg_right (hj.le.trans (by norm_num only : (1.371 : ℝ) ≤ 2))
      (Real.exp_nonneg (-u / 2))]

/-- From logarithmic cutoff 23, an extra absolute error of one thousandth
absorbs the wider Gamma remainder bound in the continuous formula. -/
private theorem refined_zeta_at_log23 (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hS : 23 ≤ Real.log X) :
    (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2) + 0.001) ≤
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest (Real.log X) (Real.log m) := by
  have hdiff (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :=
    refined_remainder_short_diff (by linarith only [hS]) hy hy'
      (refined_low_kernel_difference (by linarith only [hS, hy']) hy.le
        (refined_spline_linear_weighted_le refined_weighted_sample))
  obtain ⟨hQ, hΓ⟩ :=
    refined_gamma_bound_of_split (B := 48) (M := 76) (D := 174) (by norm_num only)
      (by norm_num only) (refined_remainder_height_log23 hS)
      (by simpa only [show (127 : ℝ) + 47 = 174 by norm_num only] using hdiff) (by norm_num only)
  have hf : (155 / 10 ^ 8 : ℝ) ≤ Real.log X := (by norm_num only : (155 / 10 ^ 8 : ℝ) ≤ 23).trans hS
  have hb :=
    refined_zeta_lower_of_gamma_bound hRH hX (fun _ h ↦ refined_remainder_height_log23 (hS.trans h))
      hQ hΓ (refined_angular_fourier_from_origin hf)
  have he := refined_mid_exp23_le hS
  linarith only [hb, he]

/-- Under RH and the uniform all-pass hypothesis, the signed prime-sum
lower bound from cutoff 23 allows an extra absolute error of one thousandth. -/
theorem refined_prime_lower_log23_tight {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 23 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - (refinedMidEnvelopeError (Real.log X) + 0.001) ≤
      refinedMidPrimeSum hp hq hr X :=
  refined_prime_lower_of_zeta hRH hn ho hu hprod hp hq hr
    (prime_cutoff_ge_101 hX ((by norm_num only : (7 : ℝ) ≤ 23).trans hS)) hpass
    (refined_zeta_at_log23 hRH hX hS)

/-- The same low-cutoff lower bound with a supplied one-sided Chebyshev
deficit replaces the Lee–Nosal jump error by 1.371 times that deficit. -/
theorem refined_prime_lower_log23_of_psi {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X B : ℝ} (hX : 0 < X)
    (hS : 23 ≤ Real.log X) (hB : 0 ≤ B) (hpsi : X - B * Real.sqrt X ≤ Chebyshev.psi X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2) + 0.001 + 1.371 * B) ≤
      refinedMidPrimeSum hp hq hr X :=
  refined_prime_lower_from_psi hn ho hu hprod hp hq hr hX
    (refined_appendix_jump_bounds refined_boundary_controls_certified) hB hpsi hpass
    (refined_zeta_at_log23 hRH hX hS)

/-- The signed prime-sum lower bound with a half-unit allowance follows
from the stronger bound at the same cutoff. -/
theorem refined_prime_lower_log23 {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 23 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - (refinedMidEnvelopeError (Real.log X) + 0.5) ≤
      refinedMidPrimeSum hp hq hr X := by
  exact
    le_trans (by linarith only)
      (refined_prime_lower_log23_tight hRH hn ho hu hprod hp hq hr hX hS hpass)

/-- The signed prime-sum lower bound at cutoff 29.001 follows from the
bound at cutoff 28.251. -/
theorem refined_prime_lower_log29 {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 29.001 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X :=
  refined_prime_lower_log28 hRH hn ho hu hprod hp hq hr hX
    ((by norm_num only : (28.251 : ℝ) ≤ 29.001).trans hS) hpass

/-- Under RH and the uniform all-pass hypothesis, the signed prime-sum
lower bound is certified from the exact right support endpoint onward. -/
theorem refined_prime_lower_at_support {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 50 + 155 / 10 ^ 8 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X :=
  refined_prime_lower_log28 hRH hn ho hu hprod hp hq hr hX
    ((by norm_num only : (28.251 : ℝ) ≤ 50 + 155 / 10 ^ 8).trans hS) hpass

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
