/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthGap

/-! # Witness routing for the variable-width cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A positive gap with low-interval credit at `r = s * log n` yields a rejecting prime at any
coefficient at least `s ^ 2`, given the width and Chebyshev conditions.
The support and Gamma sign conditions are stated in the radius variable. -/
public theorem exists_reject_width_credit_cell {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hJ : 1 ≤ J) (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {a η A B s c r credit : ℝ}
    (ha : 0 < a) (hcap : a ≤ 18) (hA : 4 * Real.exp a ≤ A)
    (hB : 156 * Real.exp (a / 2) + 832 * Real.exp (a / 2 - 9) ≤ B) (hs : s ≠ 0) (hc : s ^ 2 ≤ c)
    (hrEq : r = s * Real.log n) (hr : 1 ≤ r) (hX : 17 ≤ r ^ 2) (hlog : Real.log r ≤ a)
    (hγ : -6 * a + 3 * Real.log r + 18 ≤ 0)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t)
    (hcredit : credit ≤ interiorLowIntegral a r)
    (hgap : 0 < interiorWidthGap a η s (J : ℝ) A B r + credit) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ c * (Real.log n) ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hlog2 : Real.log (r ^ 2) = 2 * Real.log r := by
    rw [Real.log_pow]
    norm_num only
  have hrDiv : r / s = Real.log n := (div_eq_iff hs).mpr (hrEq.trans (mul_comm _ _))
  unfold interiorWidthGap at hgap
  rw [mul_div_assoc, hrDiv] at hgap
  have hgap' :
    (4 * a - Real.log (r ^ 2)) * Real.log n +
        (A * (r + r⁻¹) + B * (Real.sqrt r + (Real.sqrt r)⁻¹) + 2 * (A + B)) / (J : ℝ) <
      interiorWidthPsiLower a η r + credit := by
    rw [hlog2]
    linarith only [hgap]
  obtain ⟨p, hp, hb, hreject⟩ :=
    exists_reject_of_width_credit hn ho hJ hi hg ha hcap hr hX
      (by
        rw [hlog2]; linarith only [hlog])
      (by
        rw [hlog2]; linarith only [hγ])
      hA hB hpsi hcredit hgap'
  have hrBound : r ^ 2 ≤ c * (Real.log n) ^ 2 := by
    rw [hrEq, mul_pow]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  exact ⟨p, hp, hb.trans hrBound, hreject⟩

/-- A positive gap at `r = s * log n` yields a rejecting prime at any
coefficient at least `s ^ 2`, given the width and Chebyshev conditions.
The support and Gamma sign conditions are stated in the radius variable. -/
public theorem exists_reject_width_cell {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hJ : 1 ≤ J)
    (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {a η A B s c r : ℝ} (ha : 0 < a)
    (hcap : a ≤ 18) (hA : 4 * Real.exp a ≤ A)
    (hB : 156 * Real.exp (a / 2) + 832 * Real.exp (a / 2 - 9) ≤ B) (hs : s ≠ 0) (hc : s ^ 2 ≤ c)
    (hrEq : r = s * Real.log n) (hr : 1 ≤ r) (hX : 17 ≤ r ^ 2) (hlog : Real.log r ≤ a)
    (hγ : -6 * a + 3 * Real.log r + 18 ≤ 0)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t)
    (hgap : 0 < interiorWidthGap a η s (J : ℝ) A B r) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ c * (Real.log n) ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hrlog : Real.log (r ^ 2) ≤ 2 * a := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [hlog]
  exact
    exists_reject_width_credit_cell hn ho hJ hi hg ha hcap hA hB hs hc hrEq hr hX hlog hγ hpsi
      (interior_low_integral_nonneg ha hX hrlog) (by simpa only [add_zero] using hgap)

end PseudoPrime.PrimeTestBounds.MillerRabin
