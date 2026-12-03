/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighThreeMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData
import PseudoPrime.AnalyticNumberTheory.GRH.QuasiRiemannConsequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformZeroPhase

/-! # Signed zero upper bound under uniform Korselt Miller–Rabin passage -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed zero contribution of the three Jacobi pair characters is
bounded by (H17) when every prime below the tested cutoff passes Miller–Rabin. -/
public theorem high_gaussian_zero_upper_of_pass (K : HighGaussianKernel) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr);
    -(∑' ρ : ℂ, K.zeroTerm a X ρ).re - (∑' ρ : ℂ, K.zeroTerm b X ρ).re -
        (∑' ρ : ℂ, K.zeroTerm c X ρ).re ≤
      3 / 8 * Real.log n - 6 * (K.massPole : ℝ) + 3 * K.xiMass.re +
        (∑' m : { m : ℕ // ⌊X⌋₊ < m },
          ArithmeticFunction.vonMangoldt m.val *
            (3 - ((a m.val).re + (b m.val).re + (c m.val).re)) *
            (m.val : ℝ) ^ (-(K.pole : ℝ) - 1 / 2) *
            (highGaussianMassPolynomial K).eval₂ (Rat.castHom ℝ) (Real.log m.val)) := by
  intro a b c
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, hsmall⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hm := high_gaussian_three_mass K hprod a b c hpq hpr hqr ha hb hc hg hg.riemann hX hsmall
  have hterm {d : ℕ} [NeZero d] (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive)
    (hne : χ ≠ 1) : -(∑' ρ : ℂ, K.zeroTerm χ X ρ).re ≤ ∑' ρ : ℂ, ‖K.zeroTerm χ X ρ‖ :=
    (neg_le_abs _).trans
      ((Complex.abs_re_le_norm _).trans
        (norm_tsum_le_tsum_norm (high_gaussian_zero_summable K hd hg hprim hne hX).norm))
  linarith only [hm, hterm hpq ha.1 ha.2.1, hterm hpr hb.1 hb.2.1, hterm hqr hc.1 hc.2.1]

/-- Under GRH and passage up to the cutoff, subtract the combined mass in
the selected phase windows from the three-character absolute zero bound. -/
public theorem high_gaussian_zero_upper_with_phase (K : HighGaussianKernel) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {X : ℝ} (hX : 0 < X) (s : Set ℂ)
    (δ : ℝ)
    (hphase :
      ∀ ρ ∈ s,
        ∀
          z ∈
            ({K.zeroTerm (NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)) X ρ,
                K.zeroTerm (NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)) X ρ,
                K.zeroTerm (NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)) X ρ} :
              Set ℂ),
          δ * ‖z‖ ≤ ‖z‖ + z.re)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr);
    -(∑' ρ : ℂ, K.zeroTerm a X ρ).re - (∑' ρ : ℂ, K.zeroTerm b X ρ).re -
        (∑' ρ : ℂ, K.zeroTerm c X ρ).re ≤
      3 / 8 * Real.log n - 6 * (K.massPole : ℝ) + 3 * K.xiMass.re +
          (∑' m : { m : ℕ // ⌊X⌋₊ < m },
            ArithmeticFunction.vonMangoldt m.val *
              (3 - ((a m.val).re + (b m.val).re + (c m.val).re)) *
              (m.val : ℝ) ^ (-(K.pole : ℝ) - 1 / 2) *
              (highGaussianMassPolynomial K).eval₂ (Rat.castHom ℝ) (Real.log m.val)) -
        δ *
          ((∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm a X z‖) ρ) +
            (∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm b X z‖) ρ) +
            (∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm c X z‖) ρ)) := by
  intro a b c
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, hsmall⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hm := high_gaussian_three_mass K hprod a b c hpq hpr hqr ha hb hc hg hg.riemann hX hsmall
  have h₁ :=
    high_gaussian_zero_le_of_phase K hpq hg ha.1 ha.2.1 hX s
      (fun ρ hρ ↦ hphase ρ hρ _ (Set.mem_insert _ _)) le_rfl
  have h₂ :=
    high_gaussian_zero_le_of_phase K hpr hg hb.1 hb.2.1 hX s
      (fun ρ hρ ↦ hphase ρ hρ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) le_rfl
  have h₃ :=
    high_gaussian_zero_le_of_phase K hqr hg hc.1 hc.2.1 hX s
      (fun ρ hρ ↦
        hphase ρ hρ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      le_rfl
  linarith only [hm, h₁, h₂, h₃]

/-- A common relative rotation at two cutoffs gives a deduction from the
explicit three-character mass at one cutoff. The three estimates are added
before choosing the cutoff, so all characters use the same choice. -/
public theorem high_gaussian_three_zero_le_two_cutoffs (K : HighGaussianKernel) {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {X t : ℝ}
    (hX : 0 < X) (ht : 0 < t) (s : Set ℂ) {δ : ℝ}
    (hs : ∀ ρ ∈ s, ‖1 + (t : ℂ) ^ (Complex.I * (ρ.im : ℂ))‖ ≤ 2 - δ)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let S := fun x ↦
      -(∑' ρ : ℂ, K.zeroTerm a x ρ).re - (∑' ρ : ℂ, K.zeroTerm b x ρ).re -
        (∑' ρ : ℂ, K.zeroTerm c x ρ).re
    min (S X) (S (X * t)) ≤
      3 / 8 * Real.log n - 6 * (K.massPole : ℝ) + 3 * K.xiMass.re +
          (∑' m : { m : ℕ // ⌊X⌋₊ < m },
            ArithmeticFunction.vonMangoldt m.val *
              (3 - ((a m.val).re + (b m.val).re + (c m.val).re)) *
              (m.val : ℝ) ^ (-(K.pole : ℝ) - 1 / 2) *
              (highGaussianMassPolynomial K).eval₂ (Rat.castHom ℝ) (Real.log m.val)) -
        δ / 2 *
          ((∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm a X z‖) ρ) +
            (∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm b X z‖) ρ) +
            (∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm c X z‖) ρ)) := by
  intro a b c S
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, hsmall⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hm := high_gaussian_three_mass K hprod a b c hpq hpr hqr ha hb hc hg hg.riemann hX hsmall
  have h₁ := high_gaussian_zero_le_at_two_cutoffs K hpq hg ha.1 ha.2.1 hX ht s hs le_rfl
  have h₂ := high_gaussian_zero_le_at_two_cutoffs K hpr hg hb.1 hb.2.1 hX ht s hs le_rfl
  have h₃ := high_gaussian_zero_le_at_two_cutoffs K hqr hg hc.1 hc.2.1 hX ht s hs le_rfl
  have hl := min_le_left (S X) (S (X * t))
  have hr' := min_le_right (S X) (S (X * t))
  dsimp only [S] at hl hr' ⊢
  linarith only [hm, h₁, h₂, h₃, hl, hr']

/-- Under GRH and passage up to the tested cutoff, the signed sum plus the
full phase surplus equals the explicit three-character absolute mass formula. -/
public theorem high_gaussian_zero_add_surplus_eq_mass (K : HighGaussianKernel) {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr);
    -(∑' ρ : ℂ, K.zeroTerm a X ρ).re - (∑' ρ : ℂ, K.zeroTerm b X ρ).re -
          (∑' ρ : ℂ, K.zeroTerm c X ρ).re +
        (∑' ρ : ℂ, (‖K.zeroTerm a X ρ‖ + (K.zeroTerm a X ρ).re)) +
        (∑' ρ : ℂ, (‖K.zeroTerm b X ρ‖ + (K.zeroTerm b X ρ).re)) +
        (∑' ρ : ℂ, (‖K.zeroTerm c X ρ‖ + (K.zeroTerm c X ρ).re)) =
      3 / 8 * Real.log n - 6 * (K.massPole : ℝ) + 3 * K.xiMass.re +
        (∑' m : { m : ℕ // ⌊X⌋₊ < m },
          ArithmeticFunction.vonMangoldt m.val *
            (3 - ((a m.val).re + (b m.val).re + (c m.val).re)) *
            (m.val : ℝ) ^ (-(K.pole : ℝ) - 1 / 2) *
            (highGaussianMassPolynomial K).eval₂ (Rat.castHom ℝ) (Real.log m.val)) := by
  intro a b c
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, hsmall⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hm := high_gaussian_three_mass K hprod a b c hpq hpr hqr ha hb hc hg hg.riemann hX hsmall
  have hterm {d : ℕ} [NeZero d] (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive)
    (hne : χ ≠ 1) :
    -(∑' ρ : ℂ, K.zeroTerm χ X ρ).re =
      (∑' ρ : ℂ, ‖K.zeroTerm χ X ρ‖) - ∑' ρ : ℂ, (‖K.zeroTerm χ X ρ‖ + (K.zeroTerm χ X ρ).re) := by
    have hz := high_gaussian_zero_summable K hd hg hprim hne hX
    rw [Complex.re_tsum hz]
    exact signed_zero_sum_eq_mass_sub _ hz.norm
  rw [sub_eq_add_neg (-(∑' ρ : ℂ, K.zeroTerm a X ρ).re),
    sub_eq_add_neg _ ((∑' ρ : ℂ, K.zeroTerm c X ρ).re), hterm hpq (χ := a) ha.1 ha.2.1,
    hterm hpr (χ := b) hb.1 hb.2.1, hterm hqr (χ := c) hc.1 hc.2.1]
  rw [← hm]
  abel

end PseudoPrime.PrimeTestBounds.MillerRabin
