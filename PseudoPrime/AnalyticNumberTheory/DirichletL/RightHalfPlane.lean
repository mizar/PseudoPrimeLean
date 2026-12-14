/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/
module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import PseudoPrime.AnalyticNumberTheory.DirichletL.ConductorPrimeFactors
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.RightHalfPlane

/-! # Two-sided bounds for Dirichlet L-functions to the right of one -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/--
Inputs: a positive modulus `N` and a complex argument with real part greater than one.
Claim: the norm of the principal-character L-function is at most `N` times the norm of ζ.
Proof: use the finite Euler-factor formula, bound each factor by two, and bound their product
by `2 ^ ω(N) ≤ N`.
Role: compares values at the same complex argument, retaining the height in the zeta factor.
-/
theorem principal_le_q_zeta {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunctionTrivChar N s‖ ≤ (N : ℝ) * ‖riemannZeta s‖ := by
  have hsne : s ≠ 1 := by
    intro heq
    rw [heq, Complex.one_re] at hs
    norm_num only at hs
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hsne, norm_mul]
  have hfac : ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (N : ℝ) := by
    calc
      ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ ∏ p ∈ N.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ p ∈ N.primeFactors, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun p hp => norm_nonneg _)
          (by
            intro p hp
            have hprime := Nat.mem_primeFactors.mp hp
            have hpcast : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.1.one_le
            have hpow : (p : ℝ) ^ (-s.re) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hpcast (by linarith only [hs])
            have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
              rw [Complex.norm_natCast_cpow_of_pos hprime.1.pos]
              simp only [Complex.neg_re]
            calc
              ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
              _ = 1 + ‖(p : ℂ) ^ (-s)‖ := by simp only [norm_one]
              _ ≤ 1 + 1 :=
                add_le_add (le_of_eq rfl)
                  (by
                    rw [hnorm]; exact hpow)
              _ = 2 := by norm_num only)
      _ = (2 : ℝ) ^ N.primeFactors.card := by simp only [Finset.prod_const]
      _ ≤ (N : ℝ) := by
        exact_mod_cast two_pow_card_primeFactors_le (Nat.pos_of_ne_zero (NeZero.ne N))
  exact mul_le_mul_of_nonneg_right hfac (norm_nonneg (riemannZeta s))

/-- For any character and any s to the right of one, the norm is at most
Re(s)/(Re(s)-1). Compare with the real zeta value to obtain an upper bound
independent of the conductor and the height. -/
theorem LFunction_norm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ s.re / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact
    (RiemannZeta.norm_LSeries_le_zeta (fun n _ ↦ χ.norm_le_one (n : ZMod N)) hs).trans
      (RiemannZeta.zeta_real_norm_le hs)

/-- In the three-factor product with nonnegative factors A, B, D, a common bound P
on A and D gives 1 ≤ P B. Compare fourth powers to obtain the lower bound for B. -/
private theorem middle_factor_lower {A B D P : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hA : A ≤ P) (hD : D ≤ P) (h : 1 ≤ A ^ 3 * B ^ 4 * D) : 1 ≤ P * B := by
  have hp := ha.trans hA
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hA 3) (pow_nonneg hb 4)
  have h₂ := mul_le_mul h₁ hD hd (mul_nonneg (pow_nonneg hp _) (pow_nonneg hb _))
  by_contra! hlt
  apply (pow_lt_one₀ (mul_nonneg hp hb) hlt (by decide : (4 : ℕ) ≠ 0)).not_ge
  exact (h.trans h₂).trans_eq (by ring)

/-- For any character and Re(s) > 1, the norm is at least (Re(s)-1)/Re(s).
Apply the three-factor inequality at offset Re(s)-1 and bound both outer
factors at the same real part. This supplies explicit Jensen and remainder
bounds without a small-offset assumption. -/
theorem LFunction_norm_lower {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : (s.re - 1) / s.re ≤ ‖χ.LFunction s‖ := by
  have hx := sub_pos.mpr hs
  have h := DirichletCharacter.norm_LFunction_product_ge_one χ hx s.im
  rw [Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel, mul_comm Complex.I, Complex.re_add_im,
    norm_mul, norm_mul, norm_pow, norm_pow] at h
  have hw : ((s.re : ℂ) + 2 * Complex.I * s.im).re = s.re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero]
  have hD := LFunction_norm_le (χ ^ 2) (hs.trans_eq hw.symm)
  rw [hw] at hD
  have hA := LFunction_norm_le (1 : DirichletCharacter ℂ N) (s := (s.re : ℂ)) hs
  rw [Complex.ofReal_re] at hA
  have hprod := middle_factor_lower (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hA hD h
  rwa [div_mul_eq_mul_div, one_le_div hx, mul_comm, ← div_le_iff₀ (zero_lt_one.trans hs)] at hprod

end PseudoPrime.AnalyticNumberTheory.DirichletL
