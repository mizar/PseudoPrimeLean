/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorIndexBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiLower
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterInteriorCost

/-! # The large-index finite-Chebyshev witness -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Above a positive subgroup-index threshold, a positive difference between
the finite Chebyshev lower bound and principal cost forces a witness ≤ r². -/
public theorem exists_reject_of_psi_gap {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hJ : 1 ≤ J)
    (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {r η : ℝ} (hr : 0 < r)
    (hX : 17 ≤ r ^ 2) (hlog : Real.log (r ^ 2) ≤ 16)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t)
    (hgap :
      (32 - 2 * Real.log r) * Real.log n +
          (13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + 45000) / (J : ℝ) <
        interiorPsiLower η r) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  by_contra hnone
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hJ)
  have hup :=
    interior_principal_le hn ho hr (by linarith only [hX]) hlog hJpos (Nat.cast_le.mpr hi) hg hnone
  exact (not_lt_of_ge ((interior_psi_lower_le hr hX hlog hpsi).trans hup)) hgap

/-- A strict scalar gap with a certified low-interval contribution forces a
rejecting prime up to `r²` at width `a`.
Use the assumed Chebyshev lower bound over the full interval and bound the
principal cost by dividing by the supplied lower bound on the Fermat index. -/
public theorem exists_reject_of_width_credit {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hJ : 1 ≤ J) (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {a r η A B credit : ℝ} (ha : 0 < a)
    (hcap : a ≤ 18) (hr : 1 ≤ r) (hX : 17 ≤ r ^ 2) (hlog : Real.log (r ^ 2) ≤ 2 * a)
    (hgamma : -6 * a + (3 / 2 : ℝ) * Real.log (r ^ 2) + 18 ≤ 0) (hA : 4 * Real.exp a ≤ A)
    (hB : 156 * Real.exp (a / 2) + 832 * Real.exp (a / 2 - 9) ≤ B)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t)
    (hcredit : credit ≤ interiorLowIntegral a r)
    (hgap :
      (4 * a - Real.log (r ^ 2)) * Real.log n +
          (A * (r + r⁻¹) + B * (Real.sqrt r + (Real.sqrt r)⁻¹) + 2 * (A + B)) / (J : ℝ) <
        interiorWidthPsiLower a η r + credit) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  by_contra hnone
  have hr0 := zero_lt_one.trans_le hr
  have hlogn := Real.log_nonneg (show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn.le)
  have hup := quarter_interior_width_cost hn ho ha hcap hr hlog hlogn le_rfl hgamma hA hB hg hnone
  have hlo := interior_width_psi_keep_low ha hr0 hX hlog hpsi
  have hA0 := (mul_nonneg (by norm_num only) (Real.exp_nonneg a)).trans hA
  have hB0 :=
    (add_nonneg (mul_nonneg (by norm_num only) (Real.exp_nonneg _))
          (mul_nonneg (by norm_num only) (Real.exp_nonneg _))).trans
      hB
  have hS : 0 ≤ A * (r + r⁻¹) + B * (Real.sqrt r + (Real.sqrt r)⁻¹) + 2 * (A + B) :=
    add_nonneg
      (add_nonneg (mul_nonneg hA0 (add_nonneg hr0.le (inv_nonneg.mpr hr0.le)))
        (mul_nonneg hB0 (add_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))))
      (mul_nonneg (by norm_num only) (add_nonneg hA0 hB0))
  have hd :=
    div_le_div_of_nonneg_left hS (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hJ)) (Nat.cast_le.mpr hi)
  dsimp only at hup hlo
  linarith only [hup, hlo, hd, hcredit, hgap]

/-- A strict scalar gap at width `a` forces a rejecting prime up to `r²`.
Use the assumed Chebyshev lower bound over the full interval and bound the
principal cost by dividing by the supplied lower bound on the Fermat index. -/
public theorem exists_reject_of_width_gap {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hJ : 1 ≤ J) (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {a r η A B : ℝ} (ha : 0 < a)
    (hcap : a ≤ 18) (hr : 1 ≤ r) (hX : 17 ≤ r ^ 2) (hlog : Real.log (r ^ 2) ≤ 2 * a)
    (hgamma : -6 * a + (3 / 2 : ℝ) * Real.log (r ^ 2) + 18 ≤ 0) (hA : 4 * Real.exp a ≤ A)
    (hB : 156 * Real.exp (a / 2) + 832 * Real.exp (a / 2 - 9) ≤ B)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t)
    (hgap :
      (4 * a - Real.log (r ^ 2)) * Real.log n +
          (A * (r + r⁻¹) + B * (Real.sqrt r + (Real.sqrt r)⁻¹) + 2 * (A + B)) / (J : ℝ) <
        interiorWidthPsiLower a η r) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  exact
    exists_reject_of_width_credit hn ho hJ hi hg ha hcap hr hX hlog hgamma hA hB hpsi
      (interior_low_integral_nonneg ha hX hlog) (by simpa only [add_zero] using hgap)

end PseudoPrime.PrimeTestBounds.MillerRabin
