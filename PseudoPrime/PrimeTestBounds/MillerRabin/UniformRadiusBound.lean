/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticRadius

/-! # Compose and transfer analytic uniform radius cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH a uniform Korselt triple has a prime witness below r² when
its logarithm is at most τr and r lies in the closed cell. -/
@[expose]
public def UniformRadiusBound (τ a b : ℝ) : Prop :=
  ∀ {n : ℕ},
    1 < n →
      Odd n →
      UniformKorseltTriple n →
      AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
      ∀ {r : ℝ}, r ∈ Set.Icc a b → Real.log n ≤ τ * r → HasRejectingPrime n (r ^ 2)

/-- Propagate the ψ input to a squared radius by monotonicity of the square. -/
private theorem psi_at_radius {r a b η : ℝ} (ha : 25 ≤ a) (hr : r ∈ Set.Icc a b)
    (hψ : ∀ x ∈ Set.Icc (a ^ 2) (b ^ 2), x - η * Real.sqrt x ≤ Chebyshev.psi x) :
    -(η * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by
  have ha0 : 0 ≤ a := (by norm_num only : (0 : ℝ) ≤ 25).trans ha
  have hr0 := ha0.trans hr.1
  have h := hψ (r ^ 2) ⟨pow_le_pow_left₀ ha0 hr.1 2, pow_le_pow_left₀ hr0 hr.2 2⟩
  rw [Real.sqrt_sq hr0] at h
  linarith only [h]

/-- A positive base gap certifies a radius cell with no correction required. -/
public theorem UniformRadiusBound.of_gap {a b η τ : ℝ} (ha : 25 ≤ a) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hψ : ∀ x ∈ Set.Icc (a ^ 2) (b ^ 2), x - η * Real.sqrt x ≤ Chebyshev.psi x)
    (hgap : ∀ r ∈ Set.Icc a b, 0 < uniformAnalyticGap η τ r) : UniformRadiusBound τ a b := by
  intro n hn ho hu hg r hr hL
  have hr25 := ha.trans hr.1
  have hr1 := (by norm_num only : (1 : ℝ) ≤ 25).trans hr25
  have hx : (625 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (625 : ℝ) ≤ 25 ^ 2).trans (pow_le_pow_left₀ (by norm_num only) hr25 2)
  exact uniform_witness_of_gap hn ho hu hg hη hτ hr1 hx hL (psi_at_radius ha hr hψ) (hgap r hr)

/-- A positive gap after a certified credit from the first Gamma pole and
31-term reflected prefix also gives a radius cell. -/
public theorem UniformRadiusBound.of_credit {a b η τ C : ℝ} (ha : 25 ≤ a) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hψ : ∀ x ∈ Set.Icc (a ^ 2) (b ^ 2), x - η * Real.sqrt x ≤ Chebyshev.psi x)
    (hcredit :
      ∀ r ∈ Set.Icc a b,
        C ≤
          3 * quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) +
            4 * ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight (r ^ 2) n)
    (hgap : ∀ r ∈ Set.Icc a b, 0 ≤ uniformAnalyticGap η τ r + C) : UniformRadiusBound τ a b := by
  intro n hn ho hu hg r hr hL
  have hr25 := ha.trans hr.1
  have hr1 := (by norm_num only : (1 : ℝ) ≤ 25).trans hr25
  have hx : (625 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (625 : ℝ) ≤ 25 ^ 2).trans (pow_le_pow_left₀ (by norm_num only) hr25 2)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ r ^ 2 := fun k hk ↦
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans ((by norm_num only : (31 : ℝ) ≤ 625).trans hx)
  exact
    uniform_witness_of_credit hn ho hu hg hη hτ hr1 hx hL (psi_at_radius ha hr hψ) (Finset.Ioc 0 31)
      ht (hcredit r hr) (hgap r hr)

/-- Adjacent radius cells with a common conductor slope cover their union. -/
public theorem UniformRadiusBound.join {τ a b c d : ℝ} (h₁ : UniformRadiusBound τ a b)
    (h₂ : UniformRadiusBound τ c d) (hcb : c ≤ b) : UniformRadiusBound τ a d := by
  intro n hn ho hu hg r hr hL
  by_cases hb : r ≤ b
  · exact h₁ hn ho hu hg ⟨hr.1, hb⟩ hL
  · exact h₂ hn ho hu hg ⟨hcb.trans (le_of_not_ge hb), hr.2⟩ hL

/-- Squared endpoint comparisons enclose √c log n in the radius cell.
The same comparison at the reciprocal slope controls the conductor term. -/
public theorem UniformRadiusBound.to_bound {c a b : ℚ} {τ lo hi : ℝ}
    (h : UniformRadiusBound τ lo hi) (hc : 0 ≤ (c : ℝ)) (ha : 0 ≤ (a : ℝ)) (hτ : 0 ≤ τ)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hl : lo ^ 2 ≤ (c : ℝ) * (a : ℝ) ^ 2)
    (hu : (c : ℝ) * (b : ℝ) ^ 2 ≤ hi ^ 2) (ht : 1 ≤ (c : ℝ) * τ ^ 2) :
    BoundOn UniformKorseltTriple c a b := by
  intro n hn ho _ hu' hg hL hU
  have hr := radius_mem_Icc hc ha hlo hhi ⟨hL, hU⟩ hl hu
  have hw := h hn ho hu' hg hr (log_le_mul_radius hc hτ (ha.trans hL) ht)
  rwa [mul_pow, Real.sq_sqrt hc] at hw

end PseudoPrime.PrimeTestBounds.MillerRabin
