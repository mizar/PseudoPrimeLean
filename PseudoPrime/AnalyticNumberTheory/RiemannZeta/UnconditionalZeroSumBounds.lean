/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroContribution
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.InversePowerZeroMass
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LocalZeroComparison

/-!
# Unconditional logarithmic zeta-zero sum bounds

The all-height zero-free region suppresses the low zeros. Summable xi inverse-power
masses control both the finite ledgers and the full nontrivial zero series, with a
quantitative inverse-square-root tail above any positive height cutoff.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For positive x and any complex point, the norm of the logarithmic zeta zero
contribution equals x to its real part times multiplicity divided by norm squared.
Expand the complex power norm. This identity does not assume a critical-line location. -/
theorem norm_logZeroContribution {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    ‖riemannZetaLogZeroContribution x ρ‖ =
      x ^ ρ.re * (riemannZetaZeroMultiplicity ρ : ℝ) / Complex.normSq ρ := by
  rw [riemannZetaLogZeroContribution, norm_div, norm_mul, norm_neg, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_pow, ← Complex.normSq_eq_norm_sq]
  ring

/-- For an actual zeta zero of nonnegative real part, its inverse-square multiplicity
weight equals the xi indicator weight. Transfer the zero and analytic multiplicity.
This identifies the summands in unconditional mass and tail estimates. -/
theorem nontrivial_inverse_square_eq_weight {ρ : ℂ} (hz : riemannZeta ρ = 0) (hre : 0 ≤ ρ.re) :
    (riemannZetaZeroMultiplicity ρ : ℝ) / Complex.normSq ρ =
      RiemannXi.inversePowerZeroWeight 2 ρ := by
  have hxi := RiemannXi.xi_zero_of_zeta_zero_of_re_nonneg hz hre
  rw [RiemannXi.inversePowerZeroWeight, ite_eq_left hxi,
    RiemannXi.zeroMultiplicity_eq_zetaMultiplicity_of_zero hxi, Real.rpow_two,
    Complex.normSq_eq_norm_sq]

/-- For a cutoff x and complex point, retain its logarithmic zeta zero contribution
exactly when it is an actual zero of nonnegative real part, and return zero otherwise.
This removes trivial zeros and gives an absolutely summable family for x at least one,
used when exhausting finite explicit-formula ledgers. -/
noncomputable def nontrivialLogZeroTerm (x : ℝ) (ρ : ℂ) : ℂ :=
  if riemannZeta ρ = 0 ∧ 0 ≤ ρ.re then riemannZetaLogZeroContribution x ρ else 0

/-- For x at least one, every nontrivial logarithmic zero term is bounded by x times
the unconditional xi inverse-square weight. Use the real-part bound one at actual zeros
and zero elsewhere. This is a summable majorant for finite-ledger exhaustion. -/
theorem norm_nontrivialLogZeroTerm_le {x : ℝ} (hx : 1 ≤ x) (ρ : ℂ) :
    ‖nontrivialLogZeroTerm x ρ‖ ≤ x * RiemannXi.inversePowerZeroWeight 2 ρ := by
  rw [nontrivialLogZeroTerm]
  split
  next
    h =>
    rw [norm_logZeroContribution (zero_lt_one.trans_le hx), ←
      nontrivial_inverse_square_eq_weight h.1 h.2, ← mul_div_assoc]
    have he := Real.rpow_le_rpow_of_exponent_le hx (re_zero_le_one h.1)
    rw [Real.rpow_one] at he
    exact
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
        (Complex.normSq_nonneg _)
  next h =>
    rw [norm_zero]
    exact mul_nonneg (zero_le_one.trans hx) (RiemannXi.inversePowerZeroWeight_nonneg 2 ρ)

/-- For x at least one, the nontrivial logarithmic zeta-zero contributions form an
absolutely summable complex family. Dominate their norms by x times the unconditional
xi inverse-square mass. No RH or zero enumeration is required. -/
theorem summable_nontrivialLogZeroTerm {x : ℝ} (hx : 1 ≤ x) : Summable (nontrivialLogZeroTerm x) :=
  Summable.of_norm_bounded
    ((RiemannXi.summable_inversePowerZeroWeight (by norm_num only : (1 : ℝ) < 2)).mul_left x)
    (norm_nontrivialLogZeroTerm_le hx)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
