/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Certificates
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Scalar certificates for endpoints of central uniform gaps -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The real scalar expression evaluated with upper inputs ℓ, P, S and T
for the logarithm and powers at a fixed endpoint. -/
@[expose]
public noncomputable def uniformGapEndpoint (η τ r l P S T : ℝ) : ℝ :=
  let A : ℝ := 27 / 25
  let C : ℝ := A ^ 5 / 120 * (58721 / 10 ^ 6)
  let Z : ℝ := 21 / 8 + l
  let M := fun k : ℕ ↦
    2 * T * l ^ k + S * Analysis.logPowerTailPoly (29 / 50) k l +
      3 / 4 * (T * Analysis.logPowerTailPoly (83 / 100) k l)
  A ^ 5 * (3117 / 400 - 7 / 200 - 61 / 250 * η - 351 / (200 * r)) -
    (3 * τ / 8 - A ^ 5 * (24439 / 50000)) * r -
    39 / 1000 * A ^ 2 -
    (2 * τ * r + 5517 / 1000) * C * P * Z ^ 5 -
    C * P * quarterMomentPolynomial Z -
    4 * (3 / 8 * M 0 + 81 / 200 * M 1 + 729 / 5000 * M 2)

/-- Rational certificates for the three powers and the logarithm transfer
a scalar lower comparison to the real gap at the given radius. -/
public theorem uniform_gap_at_le {η τ g : ℝ} {r l P S T : ℚ} {j : ℕ} (hτ : 2 ≤ τ) (hr : 0 < (r : ℝ))
    (hx : 1 ≤ (r : ℝ) ^ 2) (hl : Analysis.rationalLogIntervalCheck (r ^ 2) j 48 0 l = true)
    (hP : AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck (r ^ 2) 0 P 27 25 = true)
    (hS : AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck (r ^ 2) 0 S 29 50 = true)
    (hT : AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck (r ^ 2) 0 T 83 100 = true)
    (hscalar : g ≤ uniformGapEndpoint η τ (r : ℝ) l P S T) :
    g ≤ uniformAnalyticGap η τ (r : ℝ) := by
  have h₁ := (Analysis.rationalLogIntervalCheck_sound hl).2
  have h₂ := (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound hP).2
  have h₃ := (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound hS).2
  have h₄ := (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound hT).2
  simp only [Rat.cast_pow, Nat.cast_ofNat, neg_div] at h₁ h₂ h₃ h₄
  exact hscalar.trans (uniform_gap_lower_inputs hτ hr le_rfl le_rfl hx h₁ h₂ h₃ h₄)

/-- A common endpoint bound propagates to the full closed radius interval
by concavity on radii at least 25. -/
public theorem uniform_gap_ge_on {η τ a b g r : ℝ} (hτ : 2 ≤ τ) (hτ' : τ ≤ 5 / 2) (ha : 25 ≤ a)
    (hb : a ≤ b) (hleft : g ≤ uniformAnalyticGap η τ a) (hright : g ≤ uniformAnalyticGap η τ b)
    (hr : r ∈ Set.Icc a b) : g ≤ uniformAnalyticGap η τ r := by
  have hseg : r ∈ segment ℝ a b := by rwa [segment_eq_Icc hb]
  exact
    (le_min hleft hright).trans
      ((uniform_analytic_gap_concave_25 hτ hτ').ge_on_segment ha (ha.trans hb) hseg)

end PseudoPrime.PrimeTestBounds.MillerRabin
