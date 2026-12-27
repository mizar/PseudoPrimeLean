/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.Basic
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Euler-series identities for higher logarithmic derivatives -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/--
Inputs: a complex sequence on the natural numbers, a derivative order, and a natural-number
argument.
Claim: Iterating `logMul` multiplies the original coefficient by the corresponding power of the
complex logarithm.
Proof: Induction matches the successor rules for function iteration and powers.
Role: converts coefficients of higher-order Euler series to real weights used in prime counting.
-/
theorem logMul_iterate_apply (n : ℕ) (f : ℕ → ℂ) (k : ℕ) :
    LSeries.logMul^[n] f k = (Complex.log k) ^ n * f k := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log k * (LSeries.logMul^[n] f k) = (Complex.log k) ^ (n + 1) * f k
    rw [ih]
    rw [pow_succ]
    ring

/--
Inputs: a Dirichlet character, a point with real part greater than `1`, and a derivative order.
Claim: The iterated derivative of the logarithmic derivative is a Dirichlet series whose
coefficients are the von Mangoldt function times powers of the complex logarithm.
Proof: Extend the Euler-product logarithmic-derivative formula on the right half-plane to
iterated derivatives and apply the corresponding mathlib formula.
Role: connects derivative lower bounds from local zero detection to the Euler series used in
zero-density estimates.
-/
theorem iteratedDeriv_euler {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re)
    (n : ℕ) :
    iteratedDeriv n (logDeriv (DirichletCharacter.LFunction χ)) s =
      -(((-1 : ℂ) ^ n) *
          LSeries
            (LSeries.logMul^[n]
              (fun k : ℕ ↦ χ (k : ZMod N) * (ArithmeticFunction.vonMangoldt k : ℂ)))
            s) := by
  let f : ℕ → ℂ := fun k ↦ χ (k : ZMod N) * (ArithmeticFunction.vonMangoldt k : ℂ)
  let U : Set ℂ := {z | (1 : EReal) < z.re}
  have hU : IsOpen U := by
    change IsOpen {z : ℂ | (1 : EReal) < z.re}
    exact Complex.isOpen_re_gt_EReal 1
  have hsU : s ∈ U := by
    change (1 : EReal) < (s.re : EReal)
    exact_mod_cast hs
  have hEq : Set.EqOn (LSeries f) (fun z ↦ -logDeriv (DirichletCharacter.LFunction χ) z) U := by
    intro z hz
    have hz' : 1 < z.re := by
      change (1 : EReal) < (z.re : EReal) at hz
      exact_mod_cast hz
    simpa only [f, logDeriv_apply, neg_div] using DirichletL.LSeries_mangoldt_eq_neg_logDeriv χ hz'
  have hwithin := iteratedDerivWithin_congr (n := n) hEq
  have hleft := iteratedDerivWithin_of_isOpen (n := n) (f := LSeries f) hU
  have hright :=
    iteratedDerivWithin_of_isOpen (n := n) (f := fun z ↦
      -logDeriv (DirichletCharacter.LFunction χ) z) hU
  have hderiv :
    iteratedDeriv n (LSeries f) s =
      iteratedDeriv n (fun z ↦ -logDeriv (DirichletCharacter.LFunction χ) z) s := by
    calc
      iteratedDeriv n (LSeries f) s = iteratedDerivWithin n (LSeries f) U s := (hleft hsU).symm
      _ = iteratedDerivWithin n (fun z ↦ -logDeriv (DirichletCharacter.LFunction χ) z) U s :=
        hwithin hsU
      _ = iteratedDeriv n (fun z ↦ -logDeriv (DirichletCharacter.LFunction χ) z) s := hright hsU
  let τ : ℝ := (1 + s.re) / 2
  have hτ1 : 1 < τ := by
    dsimp only [τ]
    linarith only [hs]
  have hτs : τ < s.re := by
    dsimp only [τ]
    linarith only [hs]
  have hfτ : LSeriesSummable f (τ : ℂ) := by
    apply DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ
    simpa only [Complex.ofReal_re] using hτ1
  have hab : LSeries.abscissaOfAbsConv f < s.re := by
    have hle : LSeries.abscissaOfAbsConv f ≤ (τ : EReal) := by
      simpa only [Complex.ofReal_re] using hfτ.abscissaOfAbsConv_le
    have hts : (τ : EReal) < (s.re : EReal) := by exact_mod_cast hτs
    exact hle.trans_lt hts
  have hseries := LSeries_iteratedDeriv n (f := f) hab
  rw [hseries] at hderiv
  change
    (-1 : ℂ) ^ n * LSeries (LSeries.logMul^[n] f) s =
      iteratedDeriv n (-(logDeriv (DirichletCharacter.LFunction χ))) s at hderiv
  rw [iteratedDeriv_neg] at hderiv
  have hresult := congrArg (fun z : ℂ ↦ -z) hderiv.symm
  simpa only [neg_neg] using hresult

/--
Inputs: a Dirichlet character, a derivative order, and a positive natural-number coefficient.
Claim: Each term of the twisted higher-order von Mangoldt series is bounded by the untwisted
real weight $\Lambda(k)(\log k)^n/k^{\Re s}$.
Proof: Expand the coefficient using `logMul_iterate_apply` and use that character values have
norm at most `1`.
Role: provides a common nonnegative majorant when passing the iterated-derivative series to a
mean square over characters.
-/
theorem twisted_logTerm_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (n k : ℕ) {s : ℂ}
    (hk : 0 < k) :
    ‖LSeries.term
          (LSeries.logMul^[n] (fun j : ℕ ↦ χ (j : ZMod N) * (ArithmeticFunction.vonMangoldt j : ℂ)))
          s k‖ ≤
      ArithmeticFunction.vonMangoldt k * (Real.log k) ^ n / (k : ℝ) ^ s.re := by
  have hlog : ‖Complex.log (k : ℂ)‖ = Real.log k := by
    rw [← Complex.natCast_log]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg k)]
  have hLambda : ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ = ArithmeticFunction.vonMangoldt k := by
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hbase := DirichletCharacter.norm_le_one χ (k : ZMod N)
  rw [LSeries.term_of_ne_zero (Nat.ne_of_gt hk), logMul_iterate_apply, norm_div, norm_mul, norm_pow,
    hlog, norm_mul, hLambda, show ((k : ℂ)) = ((k : ℝ) : ℂ) from (Complex.ofReal_natCast k).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hk)]
  have hlogpow : 0 ≤ (Real.log k) ^ n := pow_nonneg (Real.log_natCast_nonneg k) n
  have hnumerator :
    (Real.log k) ^ n * (‖χ (k : ZMod N)‖ * ArithmeticFunction.vonMangoldt k) ≤
      ArithmeticFunction.vonMangoldt k * (Real.log k) ^ n := by
    calc
      (Real.log k) ^ n * (‖χ (k : ZMod N)‖ * ArithmeticFunction.vonMangoldt k) ≤
          (Real.log k) ^ n * (1 * ArithmeticFunction.vonMangoldt k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbase ArithmeticFunction.vonMangoldt_nonneg) hlogpow
      _ = ArithmeticFunction.vonMangoldt k * (Real.log k) ^ n := by ring
  have hden : 0 < (k : ℝ) ^ s.re := Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  exact div_le_div_of_nonneg_right hnumerator (le_of_lt hden)

/--
Inputs: a derivative order, a positive natural index, and a complex argument `s`.

Claim: the norm of the corresponding untwisted differentiated Euler-series term equals its
positive von Mangoldt logarithmic weight at `s.re`.

Proof: rewrite the iterated logarithmic multiplier, identify the norm of the real logarithm, and
evaluate the norm of the complex power using its positive real base.

Role: transfers the coefficient energy of a finite Euler block to the real weight bound used by
the dyadic large-sieve estimate.
-/
theorem norm_mangoldt_term_eq (n k : ℕ) {s : ℂ} (hk : 0 < k) :
    ‖LSeries.term (LSeries.logMul^[n] (fun j : ℕ ↦ (ArithmeticFunction.vonMangoldt j : ℂ))) s k‖ =
      ArithmeticFunction.vonMangoldt k * (Real.log k) ^ n / (k : ℝ) ^ s.re := by
  have hlog : ‖Complex.log (k : ℂ)‖ = Real.log k := by
    rw [← Complex.natCast_log]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg k)]
  have hLambda : ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ = ArithmeticFunction.vonMangoldt k := by
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [LSeries.term_of_ne_zero (Nat.ne_of_gt hk), logMul_iterate_apply, norm_div, norm_mul, norm_pow,
    hlog, hLambda, show ((k : ℂ)) = ((k : ℝ) : ℂ) from (Complex.ofReal_natCast k).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hk)]
  ring

/--
Inputs: a real number `σ > 1` and a derivative order `n`.
Claim: The weight `Λ(k) (log k)^n / k^σ` is summable over the natural numbers.
Proof: Use absolute convergence of the von Mangoldt Dirichlet series and finitely many
derivatives via `logMul`.
Role: supplies the nonnegative series used to control truncation errors for finite Dirichlet
polynomials.
-/
theorem summable_mangoldt_log {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    Summable (fun k : ℕ => ArithmeticFunction.vonMangoldt k * (Real.log k) ^ n / (k : ℝ) ^ σ) := by
  let g : ℕ → ℂ := fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)
  let τ : ℝ := (1 + σ) / 2
  have hτ1 : 1 < τ := by
    dsimp only [τ]
    linarith only [hσ]
  have hτσ : τ < σ := by
    dsimp only [τ]
    linarith only [hσ]
  have hgτ : LSeriesSummable g (τ : ℂ) := by
    dsimp only [g]
    exact
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa only [Complex.ofReal_re] using hτ1)
  have hle : LSeries.abscissaOfAbsConv g ≤ (τ : EReal) := by
    simpa only [Complex.ofReal_re] using hgτ.abscissaOfAbsConv_le
  have hts : (τ : EReal) < (σ : EReal) := by exact_mod_cast hτσ
  have hEq := LSeries.abscissaOfAbsConv_logPowMul (f := g) (m := n)
  have hpow : LSeries.abscissaOfAbsConv (LSeries.logMul^[n] g) < σ := by
    calc
      LSeries.abscissaOfAbsConv (LSeries.logMul^[n] g) = LSeries.abscissaOfAbsConv g := hEq
      _ < σ := hle.trans_lt hts
  have hgs : LSeriesSummable (LSeries.logMul^[n] g) (σ : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa only [Complex.ofReal_re] using hpow)
  have hnormsumm : Summable (fun k : ℕ => ‖LSeries.term (LSeries.logMul^[n] g) (σ : ℂ) k‖) := by
    change Summable (fun k : ℕ => LSeries.term (LSeries.logMul^[n] g) (σ : ℂ) k) at hgs
    exact summable_norm_iff.mpr hgs
  have hterm :
    ∀ k : ℕ,
      ‖LSeries.term (LSeries.logMul^[n] g) (σ : ℂ) k‖ =
        ArithmeticFunction.vonMangoldt k * (Real.log k) ^ n / (k : ℝ) ^ σ := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp only [LSeries.term_zero, norm_zero, ArithmeticFunction.map_zero, CharP.cast_eq_zero,
        zero_mul, zero_div]
    · simpa only [Complex.ofReal_re] using
        norm_mangoldt_term_eq n k (s := (σ : ℂ)) (Nat.pos_of_ne_zero hk)
  exact hnormsumm.congr hterm

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
