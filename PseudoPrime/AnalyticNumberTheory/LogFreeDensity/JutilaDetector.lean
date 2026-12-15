/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.JutilaPseudocharacters
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PseudoPrime.Analysis.InverseMellin
public import PseudoPrime.AnalyticNumberTheory.DirichletL.BoundaryGrowth
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.MobiusDetection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import PseudoPrime.AnalyticNumberTheory.Arithmetic.GrahamSieveWeights
import PseudoPrime.AnalyticNumberTheory.Arithmetic.SquarefreeReciprocalSums
import PseudoPrime.AnalyticNumberTheory.DirichletL.Growth
import PseudoPrime.Analysis.GammaVerticalNumericalBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Dirichlet series and Mellin inversion for Jutila's pseudocharacters -/

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- A single coefficient at a positive integer has the indicated one-term Dirichlet sum. -/
private theorem single_coeff_hasSum {d : ℕ} (hd : d ≠ 0) (c z : ℂ) :
    LSeriesHasSum (fun k ↦ if k = d then c else 0) z (c / (d : ℂ) ^ z) := by
  unfold LSeriesHasSum
  have eq :
    LSeries.term (fun k ↦ if k = d then c else 0) z =
      (fun n ↦ if n = d then c / (d : ℂ) ^ z else 0) := by
    funext n
    by_cases h : n = d
    · subst n
      simp only [ite_true, LSeries.term_of_ne_zero hd]
    · simp only [ite_eq_right h]
      by_cases hn : n = 0
      · subst n
        exact LSeries.term_zero _ _
      · rw [LSeries.term_of_ne_zero hn, ite_eq_right h, zero_div]
  rw [eq]
  exact hasSum_ite_eq _ _

/-- Convolution with a single coefficient selects the multiples of its index and
uses the original sequence at the quotient. -/
private theorem single_coeff_convolution {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) (c : ℂ) (f : ℕ → ℂ) :
    LSeries.convolution (fun k ↦ if k = d then c else 0) f n =
      if d ∣ n then c * f (n / d) else 0 := by
  simp only [LSeries.convolution_def]
  by_cases h : d ∣ n
  · rw [ite_eq_left h]
    have hm : (d, n / d) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' h, hn⟩
    rw [Finset.sum_eq_single_of_mem (d, n / d) hm]
    · simp only [ite_true]
    · intro p hp hne
      have hp₁ : p.1 ≠ d := by
        intro he
        have hh := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [he, ← Nat.mul_div_cancel' h] at hh
        exact hne (Prod.ext he (Nat.eq_of_mul_eq_mul_left hd.bot_lt hh))
      simp only [ite_eq_right hp₁, zero_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro p hp
    have hp₁ : p.1 ≠ d := by
      intro he
      have hh := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [he] at hh
      exact h ⟨p.2, hh.symm⟩
    simp only [ite_eq_right hp₁, zero_mul]

/-- Restriction of a Dirichlet series to multiples of a positive index is
multiplication by a monomial in the half-plane of convergence. -/
private theorem multiples_hasSum {d : ℕ} (hd : d ≠ 0) {z v : ℂ} {f : ℕ → ℂ}
    (hf : LSeriesHasSum f z v) (c : ℂ) :
    LSeriesHasSum (fun n ↦ if d ∣ n then c * f (n / d) else 0) z ((c / (d : ℂ) ^ z) * v) := by
  exact
    (LSeriesHasSum_congr z _ (single_coeff_convolution hd · c f)).mp
      ((single_coeff_hasSum hd c z).convolution hf)

/-- The Dirichlet series for the product of two pseudocharacters factors as the
ordinary L-function times the finite divisor correction. This is the right-line
identity for the correlation kernel prior to exponential smoothing. -/
public theorem jutila_correlation_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r s : ℕ)
    {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * ((jutilaWeight r n * jutilaWeight s n : ℚ) : ℂ)) z
      ((∑ U ∈ (r.primeFactors ∪ s.primeFactors).powerset,
          (jutilaCorrCoeff r s U : ℂ) * χ ((∏ p ∈ U, p : ℕ) : ZMod q) /
            ((∏ p ∈ U, p : ℕ) : ℂ) ^ z) *
        χ.LFunction z) := by
  let S := (r.primeFactors ∪ s.primeFactors).powerset
  let d := fun U : Finset ℕ ↦ ∏ p ∈ U, p
  let w := fun U : Finset ℕ ↦ (jutilaCorrCoeff r s U : ℂ) * χ (d U)
  let f := fun U : Finset ℕ ↦ fun n : ℕ ↦ if d U ∣ n then w U * χ (n / d U) else 0
  have hχ : LSeriesHasSum (fun n : ℕ ↦ χ n) z (χ.LFunction z) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).LSeriesHasSum
  have hs : LSeriesHasSum (∑ U ∈ S, f U) z (∑ U ∈ S, (w U / (d U : ℂ) ^ z) * χ.LFunction z) := by
    apply LSeriesHasSum.sum
    intro U hU
    have hd : d U ≠ 0 :=
      (Finset.prod_ne_zero_iff.mpr fun p hp ↦
        ((Finset.mem_union.mp (Finset.mem_powerset.mp hU hp)).elim
            (@Nat.prime_of_mem_primeFactors r p) (@Nat.prime_of_mem_primeFactors s p)).ne_zero)
    exact multiples_hasSum hd hχ (w U)
  rw [← Finset.sum_mul] at hs
  refine (LSeriesHasSum_congr z _ (f := ∑ U ∈ S, f U) ?_).mp hs
  intro n hn
  simp only [Finset.sum_apply, jutila_correlation_expand r s hn, Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hd : d U ∣ n
  · have hd' : (∏ p ∈ U, p) ∣ n := hd
    simp only [f, w, ite_eq_left hd, ite_eq_left hd']
    have hmul : χ (d U) * χ (n / d U : ℕ) = χ n := by
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [mul_assoc, hmul, mul_comm]
  · simp only [f, d, ite_eq_right hd, Rat.cast_zero, mul_zero]

/-- The finite Euler correction for a single Jutila pseudocharacter. A prime
factor of the modulus contributes (1-p\chi(p)p^{-z}). -/
public noncomputable def jutilaEuler {q : ℕ} (χ : DirichletCharacter ℂ q) (r : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ r.primeFactors, (1 + -(p : ℂ) * χ p / (p : ℂ) ^ z)

/-- Powers of a finite product of natural numbers multiply in the complex embedding. -/
private theorem nat_prod_cpow (U : Finset ℕ) (z : ℂ) :
    ((∏ p ∈ U, p : ℕ) : ℂ) ^ z = ∏ p ∈ U, (p : ℂ) ^ z := by
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.cast_one, Complex.one_cpow]
  | insert p U hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul, Complex.natCast_mul_cpow, ih]

/-- The absolutely convergent series twisted by one pseudocharacter equals the
ordinary Dirichlet L-function times the finite Euler correction. -/
public theorem jutila_weight_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℕ) {z : ℂ}
    (hz : 1 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * (jutilaWeight r n : ℂ)) z
      (jutilaEuler χ r z * χ.LFunction z) := by
  have h := jutila_correlation_hasSum χ r 1 hz
  simp only [jutilaWeight_one, mul_one, Nat.primeFactors_one, Finset.union_empty] at h
  have he :
    jutilaEuler χ r z =
      ∑ U ∈ r.primeFactors.powerset,
        (jutilaCorrCoeff r 1 U : ℂ) * χ ((∏ p ∈ U, p : ℕ) : ZMod q) /
          ((∏ p ∈ U, p : ℕ) : ℂ) ^ z := by
    rw [jutilaEuler, Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro U hU
    rw [jutilaCorrCoeff_one (Finset.mem_powerset.mp hU), Rat.cast_prod, nat_prod_cpow,
      Finset.prod_div_distrib, Nat.cast_prod, map_prod]
    simp only [Rat.cast_neg, Rat.cast_natCast, Finset.prod_mul_distrib]
  rwa [he]

/-- The finite Euler correction is entire. Each denominator is a complex power
of a fixed positive prime and does not vanish. -/
public theorem differentiable_jutilaEuler {q : ℕ} (χ : DirichletCharacter ℂ q) (r : ℕ) :
    Differentiable ℂ (jutilaEuler χ r) := by
  unfold jutilaEuler
  apply Differentiable.fun_finsetProd
  intro p hp
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  let : NeZero (p : ℂ) := ⟨hp₀⟩
  exact
    Differentiable.add (differentiable_const _)
      (Differentiable.div (differentiable_const _) (differentiable_const_cpow_of_neZero _) fun z ↦
        Complex.cpow_ne_zero_iff.mpr (Or.inl hp₀))

/-- A finite divisor mollifier for a Jutila pseudocharacter. The contribution at each
divisor is multiplied by the Euler correction for the primes that it does not absorb. -/
public noncomputable def jutilaMollifier {q : ℕ} (χ : DirichletCharacter ℂ q) (r V : ℕ) (ξ : ℕ → ℚ)
    (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.Ioc 0 V,
    (ξ d : ℂ) * χ d * (jutilaWeight r d : ℂ) / (d : ℂ) ^ z * jutilaEuler χ (r / r.gcd d) z

/-- Jutila's mollified Dirichlet series equals the product of the ordinary L-function
and the finite mollifier on the right of absolute convergence. -/
public theorem jutila_mollifier_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℕ}
    (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ) {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum
      (fun n : ℕ ↦
        χ n * (jutilaWeight r n : ℂ) * ((∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, ξ d : ℚ) : ℂ))
      z (jutilaMollifier χ r V ξ z * χ.LFunction z) := by
  let S := Finset.Ioc 0 V
  let a := fun d : ℕ ↦ (ξ d : ℂ) * χ d * (jutilaWeight r d : ℂ)
  let f := fun d n : ℕ ↦
    if d ∣ n then a d * (χ (n / d : ℕ) * (jutilaWeight (r / r.gcd d) (n / d) : ℂ)) else 0
  have hf :
    LSeriesHasSum (∑ d ∈ S, f d) z
      (∑ d ∈ S, (a d / (d : ℂ) ^ z) * (jutilaEuler χ (r / r.gcd d) z * χ.LFunction z)) := by
    apply LSeriesHasSum.sum
    intro d hd
    exact
      multiples_hasSum (Finset.mem_Ioc.mp hd).1.ne' (jutila_weight_hasSum χ (r / r.gcd d) hz) (a d)
  have he :
    (∑ d ∈ S, (a d / (d : ℂ) ^ z) * (jutilaEuler χ (r / r.gcd d) z * χ.LFunction z)) =
      jutilaMollifier χ r V ξ z * χ.LFunction z := by
    simp only [jutilaMollifier, Finset.sum_mul, a, S, mul_assoc]
  rw [he] at hf
  refine (LSeriesHasSum_congr z _ (f := ∑ d ∈ S, f d) ?_).mp hf
  intro n hn
  have hi : n.divisors ∩ S = S.filter (fun d ↦ d ∣ n) := by
    ext d
    simp only [Finset.mem_inter, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, hn⟩, h.1⟩⟩
  simp only [Finset.sum_apply, Rat.cast_sum, Finset.mul_sum, S]
  rw [hi, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdv : d ∣ n
  · have hd₀ := (Finset.mem_Ioc.mp hd).1.ne'
    have hψ := jutilaWeight_mul_arg hr hd₀ (n / d)
    rw [Nat.mul_div_cancel' hdv] at hψ
    have hχ : χ d * χ (n / d : ℕ) = χ n := by
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdv]
    simp only [f, a, ite_eq_left hdv, hψ, Rat.cast_mul]
    rw [← hχ]
    ring
  · simp only [f, ite_eq_right hdv]

/-- The finite mollifier is entire, since all divisors in the sum are positive
and the finite Euler corrections are entire. -/
public theorem differentiable_jutilaMollifier {q : ℕ} (χ : DirichletCharacter ℂ q) (r V : ℕ)
    (ξ : ℕ → ℚ) : Differentiable ℂ (jutilaMollifier χ r V ξ) := by
  unfold jutilaMollifier
  apply Differentiable.fun_sum
  intro d hd
  have hd₀ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hd).1.ne'
  let : NeZero (d : ℂ) := ⟨hd₀⟩
  exact
    (Differentiable.div (differentiable_const _) (differentiable_const_cpow_of_neZero _)
          (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hd₀))).mul
      (differentiable_jutilaEuler χ _)

/-- The gamma integral on a positive line to the right of absolute convergence
represents the exponentially smoothed Jutila detector coefficients. -/
public theorem jutila_mollifier_right_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℕ}
    (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ) (s : ℂ) {Y c : ℝ} (hY : 0 < Y) (hc : 0 < c)
    (hs : 1 < s.re + c) :
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ d ∈ n.divisors ∩ Finset.Ioc 0 V, ξ d : ℚ) : ℂ)
    Analysis.inverseMellin
        (fun z ↦
          Complex.Gamma z * ((Y : ℂ) ^ z * (jutilaMollifier χ r V ξ (s + z) * χ.LFunction (s + z))))
        c 1 =
      ∑' n, LSeries.term f s n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ) := by
  intro f
  have hs' : 1 < (s + (c : ℂ)).re := by simpa only [Complex.add_re, Complex.ofReal_re] using hs
  have hf : LSeriesSummable f (s + c) := (jutila_mollifier_hasSum χ hr V ξ hs').summable
  rw [← cgl_gamma_right_line f s hY hc hf]
  unfold Analysis.inverseMellin
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let z : ℂ := (c : ℂ) + Complex.I * t
  have hz : 1 < (s + z).re := by
    simpa only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using hs
  have he : LSeries f (s + z) = jutilaMollifier χ r V ξ (s + z) * χ.LFunction (s + z) :=
    (jutila_mollifier_hasSum χ hr V ξ hz).LSeries_eq
  change (Complex.Gamma z * _) * _ = (Complex.Gamma z * _) * _
  rw [he]

/-- The analytic continuation of the mollified series vanishes at a zero of the
ordinary L-function, giving the residue cancellation at the center of the detector. -/
public theorem jutila_mollifier_at_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r V : ℕ)
    (ξ : ℕ → ℚ) {s : ℂ} (hs : χ.LFunction s = 0) :
    jutilaMollifier χ r V ξ s * χ.LFunction s = 0 := by rw [hs, mul_zero]

/-- The product defining the mollified detector extends to an entire function
for a nonprincipal character. -/
public theorem differentiable_jutila_detector {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (r V : ℕ) (ξ : ℕ → ℚ) :
    Differentiable ℂ (fun z ↦ jutilaMollifier χ r V ξ z * χ.LFunction z) := by
  exact
    (differentiable_jutilaMollifier χ r V ξ).mul (DirichletCharacter.differentiable_LFunction hne)

/-- A finite pseudocharacter Euler correction is bounded on the closed right half-plane
by the product of one plus the primes of its support, uniformly in the height. -/
public theorem norm_jutilaEuler_le {q : ℕ} (χ : DirichletCharacter ℂ q) (r : ℕ) {s : ℂ}
    (hs : 0 ≤ s.re) : ‖jutilaEuler χ r s‖ ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := by
  rw [jutilaEuler, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro p hp
  have hp₁ : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hz : 1 ≤ ‖(p : ℂ) ^ s‖ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp₁)]
    exact Real.one_le_rpow hp₁ hs
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_div, norm_mul, norm_neg, Complex.norm_natCast, add_comm (1 : ℝ)]
  exact
    add_le_add
      ((div_le_iff₀ (zero_lt_one.trans_le hz)).mpr
        (mul_le_mul_of_nonneg_left ((χ.norm_le_one _).trans hz) (Nat.cast_nonneg _)))
      le_rfl

/-- At a positive divisor, the fixed pseudocharacter factor and the Euler factor
for the reduced modulus share the original prime support without repetition. -/
private theorem norm_weight_euler_le {q : ℕ} (χ : DirichletCharacter ℂ q) {r d : ℕ}
    (hr : Squarefree r) (hd : d ≠ 0) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(jutilaWeight r d : ℂ)‖ * ‖jutilaEuler χ (r / r.gcd d) s‖ ≤
      ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := by
  let g := r.gcd d
  have hg : Squarefree g := hr.squarefree_of_dvd (Nat.gcd_dvd_left r d)
  have hW : ‖(jutilaWeight r d : ℂ)‖ ≤ ∏ p ∈ g.primeFactors, ((p : ℝ) + 1) := by
    rw [jutilaWeight_eq_moebius_totient hr, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      norm_mul, Complex.norm_intCast, Complex.norm_natCast]
    have hm : |((ArithmeticFunction.moebius g : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := g))
    refine
      (mul_le_of_le_one_left (Nat.cast_nonneg (g.totient)) hm).trans
        ((Nat.cast_le.mpr (Nat.totient_le g)).trans ?_)
    nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hg]
    rw [Nat.cast_prod]
    exact
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        (fun _ _ ↦ le_add_of_nonneg_right zero_le_one)
  have hE := norm_jutilaEuler_le χ (r / r.gcd d) hs
  rw [Nat.primeFactors_div_gcd hr hd] at hE
  have hgp : g.primeFactors = r.primeFactors ∩ d.primeFactors := Nat.primeFactors_gcd hr.ne_zero hd
  have hP : 0 ≤ ∏ p ∈ g.primeFactors, ((p : ℝ) + 1) :=
    Finset.prod_nonneg fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) zero_le_one
  refine (mul_le_mul hW hE (norm_nonneg _) hP).trans_eq ?_
  rw [hgp, mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),
    Finset.sdiff_union_inter]

/-- The finite mollifier is uniformly bounded in the closed right half-plane.
Each divisor coefficient costs its norm and the support contributes one factor
for each prime of the original squarefree modulus. -/
public theorem norm_jutilaMollifier_le {q : ℕ} (χ : DirichletCharacter ℂ q) {r : ℕ}
    (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖jutilaMollifier χ r V ξ s‖ ≤
      (∑ d ∈ Finset.Ioc 0 V, |(ξ d : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := by
  rw [jutilaMollifier, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd₀ : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hd₁ : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd₀
  have hz : 1 ≤ ‖(d : ℂ) ^ s‖ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hd₀)]
    exact Real.one_le_rpow hd₁ hs
  have hquot : ‖χ d‖ / ‖(d : ℂ) ^ s‖ ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le hz)).mpr ((χ.norm_le_one _).trans hz)
  simp only [norm_mul, norm_div, Complex.norm_ratCast]
  calc
    _ =
        (|(ξ d : ℝ)| * (‖χ d‖ / ‖(d : ℂ) ^ s‖)) *
          (|(jutilaWeight r d : ℝ)| * ‖jutilaEuler χ (r / r.gcd d) s‖) :=
      by ring
    _ ≤ _ := by
      have h := norm_weight_euler_le χ hr hd₀.ne' hs
      rw [Complex.norm_ratCast] at h
      exact
        mul_le_mul ((mul_le_mul_of_nonneg_left hquot (abs_nonneg _)).trans_eq (mul_one _)) h
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

/-- On a squarefree modulus the normalized product of the Euler bounds is at most
the modulus divided by its totient. Compare each local factor after multiplying
by the corresponding prime minus one. -/
private theorem jutila_product_ratio_le {r : ℕ} (hr : Squarefree r) :
    (∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) / r ≤ (r : ℝ) / r.totient := by
  have hφ : (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
    have h := Nat.totient_mul_prod_primeFactors r
    rw [Nat.prod_primeFactors_of_squarefree hr, Nat.mul_comm r] at h
    rw [Nat.eq_of_mul_eq_mul_right hr.ne_zero.bot_lt h, Nat.cast_prod]
    exact
      Finset.prod_congr rfl
        (fun p hp ↦ by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one])
  have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.ne_zero.bot_lt
  have hφ₀ : 0 < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr.ne_zero.bot_lt)
  apply (div_le_div_iff₀ hr₀ hφ₀).mpr
  rw [hφ, ← Finset.prod_mul_distrib, ← pow_two, ← Nat.prod_primeFactors_of_squarefree hr,
    Nat.cast_prod, ← Finset.prod_pow, Nat.primeFactors_prod_primeFactors]
  apply Finset.prod_le_prod₀
  · intro p hp
    have h : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (sub_nonneg.mpr h)
  · intro p _
    nlinarith only

/-- Averaging the finite mollifier over squarefree moduli with reciprocal weights
costs at most four times the upper modulus cutoff times the divisor-coefficient mass.
An arbitrary subset allows the extra coprimality restriction of the detector. -/
public theorem sum_norm_jutilaMollifier_le {q : ℕ} (χ : DirichletCharacter ℂ q) {R : ℕ}
    (S : Finset ℕ) (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (V : ℕ) (ξ : ℕ → ℚ) {s : ℂ}
    (hs : 0 ≤ s.re) :
    (∑ r ∈ S, ‖jutilaMollifier χ r V ξ s‖ / (r : ℝ)) ≤
      (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * (4 * R) := by
  let A := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc
    _ ≤ ∑ r ∈ S, A * ((r : ℝ) / r.totient) := by
      apply Finset.sum_le_sum
      intro r hr
      have hsq := (Finset.mem_filter.mp (hS hr)).2
      calc
        _ ≤ (A * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) / r :=
          div_le_div_of_nonneg_right (norm_jutilaMollifier_le χ hsq V ξ hs) (Nat.cast_nonneg _)
        _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (jutila_product_ratio_le hsq) hA
    _ = A * ∑ r ∈ S, (r : ℝ) / r.totient := by rw [Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hS
              (fun r _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
          (AnalyticNumberTheory.Arithmetic.sum_squarefree_totient_ratio_le_four R))
        hA

/-- At a nonprincipal zero, the smoothed Jutila detector has the same Mellin
integral on any left line with nonnegative translated real part and real part above
minus one. The bounded mollifier and the removable gamma pole justify the shift. -/
public theorem jutila_mollifier_shifted_line {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ)
    {ρ : ℂ} (hρ : χ.LFunction ρ = 0) {Y c d : ℝ} (hY : 1 ≤ Y) (hc : 0 < c) (hd : -1 < d)
    (hd₀ : d < 0) (hRight : 1 < ρ.re + c) (hLeft : 0 ≤ ρ.re + d) :
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    (∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)) =
      Analysis.inverseMellin
        (fun z ↦
          Complex.Gamma z * ((Y : ℂ) ^ z * (jutilaMollifier χ r V ξ (ρ + z) * χ.LFunction (ρ + z))))
        d 1 := by
  intro f
  rw [← jutila_mollifier_right_line χ hr V ξ ρ (zero_lt_one.trans_le hY) hc hRight]
  let P := jutilaMollifier χ r V ξ
  let M := (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
  have hP : Differentiable ℂ P := differentiable_jutilaMollifier χ r V ξ
  have hM : 0 ≤ M :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hBound (z : ℂ) (hz : z.re ∈ Set.Icc d c) : ‖P (ρ + z)‖ ≤ M := by
    apply norm_jutilaMollifier_le χ hr
    rw [Complex.add_re]
    exact hLeft.trans (add_le_add le_rfl hz.1)
  obtain ⟨B, hB, hb⟩ :=
    cgl_regular_product_strip_bound_closed hq χ hne P hP hY hρ hd hLeft hM hBound
  exact cgl_product_shift_of_bound χ hne P hP (zero_lt_one.trans_le hY) hc hd hd₀ hρ hB hb

/-- An integrable majorant bounds the inverse Mellin integral at scale one after dividing
its integral by the Mellin normalization factor `2π`. -/
private theorem norm_inverseMellin_one_le_weighted (K : ℂ → ℂ) (c : ℝ) {A : ℝ} {W : ℝ → ℝ}
    (hW : MeasureTheory.Integrable W)
    (hK :
      MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ K ((c : ℂ) + Complex.I * t))
        MeasureTheory.volume)
    (hbound : ∀ t : ℝ, ‖K ((c : ℂ) + Complex.I * t)‖ ≤ A * W t) :
    ‖Analysis.inverseMellin K c 1‖ ≤ A * (∫ t : ℝ, W t) / (2 * Real.pi) := by
  let f := fun t : ℝ ↦ K ((c : ℂ) + Complex.I * t)
  have hw := hW.const_mul A
  have hf : MeasureTheory.Integrable f := hw.mono' hK (Filter.Eventually.of_forall hbound)
  have h := MeasureTheory.integral_mono hf.norm hw hbound
  rw [MeasureTheory.integral_const_mul] at h
  have hπ : 0 ≤ 1 / (2 * Real.pi) := one_div_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)
  unfold Analysis.inverseMellin
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hπ]
  apply
    (mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm f).trans h)
        hπ).trans_eq
  ring

/-- The product of the two shifted absolute heights is nonnegative for
all real shifts. This is the common multiplier in the imaginary line estimates. -/
private theorem jutila_heights_nonneg (y t : ℝ) : 0 ≤ (1 + |y|) * (1 + |t|) := by
  exact mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (add_nonneg zero_le_one (abs_nonneg _))

/-- Apply the second Abel bound on the imaginary axis, separating the zero ordinate `y`
from the variable of integration `t` by a quadratic majorant. -/
private theorem norm_lFunction_imaginary_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (y t : ℝ) :
    ‖χ.LFunction ⟨0, y + t⟩‖ ≤ (q + 4 * (q : ℝ) ^ 2 * (1 + |y|) ^ 2) * (1 + t ^ 2) := by
  let s : ℂ := ⟨0, y + t⟩
  have h := DirichletL.norm_lFunction_le_second_abel hq hne (s := s) (le_refl 0)
  have hs : ‖s‖ ≤ |y| + |t| := by
    have hs := Complex.norm_le_abs_re_add_abs_im s
    change ‖s‖ ≤ |(0 : ℝ)| + |y + t| at hs
    rw [abs_zero, zero_add] at hs
    exact hs.trans (abs_add_le y t)
  have hs' : ‖s + 1‖ ≤ (1 + |y|) * (1 + |t|) := by
    have h := (norm_add_le s 1).trans (add_le_add hs (norm_one (α := ℂ)).le)
    exact h.trans (by nlinarith only [mul_nonneg (abs_nonneg y) (abs_nonneg t)])
  have hs₀ : ‖s‖ ≤ (1 + |y|) * (1 + |t|) :=
    hs.trans (by nlinarith only [mul_nonneg (abs_nonneg y) (abs_nonneg t)])
  have hsq : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith only [sq_nonneg (|t| - 1), sq_abs t]
  have hb := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 + |y|))
  have hp := mul_le_mul hs₀ hs' (norm_nonneg _) (jutila_heights_nonneg y t)
  rw [← sq, mul_pow] at hp
  have hh := mul_le_mul_of_nonneg_right (hp.trans hb) (mul_nonneg zero_le_two (sq_nonneg (q : ℝ)))
  have hq' : (q : ℝ) ≤ q * (1 + t ^ 2) :=
    le_mul_of_one_le_right (Nat.cast_nonneg q) (le_add_of_nonneg_right (sq_nonneg t))
  exact h.trans ((add_le_add hq' hh).trans_eq (by ring))

/-- The Cauchy denominator is strictly positive for all real heights,
so the boundary estimates can use its reciprocal even at the origin. -/
private theorem jutila_denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

/-- Away from zero, cancel the fourth power in the gamma tail against the
fourth power from the squared Cauchy denominator bound. -/
private theorem jutila_gamma_tail_cancel (G : ℝ) {t : ℝ} (h : t ^ 4 ≠ 0) :
    G / t ^ 4 * (4 * t ^ 4) = 4 * G := by
  rw [mul_comm (4 : ℝ), ← mul_assoc, div_mul_cancel₀ _ h, mul_comm]

/-- Bound the gamma factor on a line strictly between its first two poles. Two recurrences
control the bounded ordinates, and the fourth-order estimate controls the tail. -/
private theorem norm_gamma_negative_line_le {d : ℝ} (hd : -1 < d) (hd₀ : d < 0) (t : ℝ) :
    ‖Complex.Gamma ((d : ℂ) + Complex.I * t)‖ ≤
      (4 * (Real.Gamma (d + 2) / ((-d) * (d + 1)) + Real.Gamma (d + 4))) / (1 + t ^ 2) ^ 2 := by
  let z := (d : ℂ) + Complex.I * t
  have hr : z.re = d := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hi : z.im = t := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hd₁ : 0 < d + 1 := by linarith only [hd]
  have hp : 0 < (-d) * (d + 1) := mul_pos (neg_pos.mpr hd₀) hd₁
  have h₁ : 0 ≤ Real.Gamma (d + 2) / ((-d) * (d + 1)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith only [hd])).le hp.le
  have h₂ : 0 ≤ Real.Gamma (d + 4) := (Real.Gamma_pos_of_pos (by linarith only [hd])).le
  apply (le_div_iff₀ (pow_pos (jutila_denom_pos t) 2)).mpr
  by_cases ht : t ^ 2 ≤ 1
  · have hn := Complex.abs_re_le_norm z
    rw [hr, abs_of_neg hd₀] at hn
    have hn' := Complex.abs_re_le_norm (z + 1)
    rw [Complex.add_re, hr, Complex.one_re, abs_of_pos hd₁] at hn'
    have hnorm := mul_le_mul hn' hn (neg_nonneg.mpr hd₀.le) (norm_nonneg _)
    rw [mul_comm (d + 1)] at hnorm
    have hz₀ : z ≠ 0 := fun he ↦ hd₀.ne (hr.symm.trans (congrArg Complex.re he))
    have hz₁ : z + 1 ≠ 0 := fun he ↦
      hd₁.ne'
        (by
          simpa only [Complex.add_re, hr, Complex.one_re, Complex.zero_re] using
            congrArg Complex.re he)
    have hG : ‖Complex.Gamma ((z + 1) + 1)‖ ≤ Real.Gamma (d + 2) := by
      have hh : ((z + 1) + 1).re = d + 2 := by
        simp only [Complex.add_re, hr, Complex.one_re]
        ring
      rw [← hh]
      exact Analysis.norm_Gamma_le_realGamma (hh.symm ▸ (by linarith only [hd] : 0 < d + 2))
    rw [Complex.Gamma_add_one _ hz₁, Complex.Gamma_add_one _ hz₀, norm_mul, norm_mul, ←
      mul_assoc] at hG
    have hΓ₁ : ‖Complex.Gamma z‖ ≤ Real.Gamma (d + 2) / ((-d) * (d + 1)) := by
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm ‖Complex.Gamma z‖]
      exact (mul_le_mul_of_nonneg_right hnorm (norm_nonneg (Complex.Gamma z))).trans hG
    have hpow :=
      pow_le_pow_left₀ (jutila_denom_pos t).le (show 1 + t ^ 2 ≤ 2 by linarith only [ht]) 2
    have hpow' : (1 + t ^ 2) ^ 2 ≤ 4 := hpow.trans_eq (by norm_num only)
    calc
      _ ≤ (Real.Gamma (d + 2) / ((-d) * (d + 1))) * 4 := mul_le_mul hΓ₁ hpow' (sq_nonneg _) h₁
      _ = 4 * (Real.Gamma (d + 2) / ((-d) * (d + 1))) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂) (by norm_num only)
  · have ht₁ : 1 ≤ t ^ 2 := le_of_not_ge ht
    have ht₀ : t ≠ 0 := fun he ↦
      (not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one))
        (by simpa only [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht₁)
    have hG :=
      Analysis.norm_Gamma_le_im_fourth (s := z)
        (by
          rw [hr]; linarith only [hd])
        (hi.symm ▸ ht₀)
    rw [hr, hi] at hG
    have ht₄ : 0 < t ^ 4 :=
      pow_pos (abs_pos.mpr ht₀) 4 |>.trans_eq
        (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs])
    have hpow :=
      pow_le_pow_left₀ (jutila_denom_pos t).le (show 1 + t ^ 2 ≤ 2 * t ^ 2 by linarith only [ht₁]) 2
    have hpow' : (1 + t ^ 2) ^ 2 ≤ 4 * t ^ 4 := hpow.trans_eq (by ring)
    refine (mul_le_mul hG hpow' (sq_nonneg _) (div_nonneg h₂ ht₄.le)).trans ?_
    calc
      _ = 4 * Real.Gamma (d + 4) := jutila_gamma_tail_cancel _ ht₄.ne'
      _ ≤ _ := by linarith only [h₁]

/-- Convert an imaginary-axis L-value estimate and an integrable majorant for the gamma factor
into a bound for the smoothed detector. -/
private theorem norm_jutila_boundary_weighted {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ)
    {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ} (hY : 1 ≤ Y)
    (hc : 0 < c) (hRight : 1 < ρ.re + c) {L B : ℝ} {W : ℝ → ℝ} (hW : MeasureTheory.Integrable W)
    (hΓ : ∀ t : ℝ, ‖Complex.Gamma ((-ρ.re : ℝ) + Complex.I * t)‖ * (1 + t ^ 2) ≤ B * W t)
    (hL : ∀ t : ℝ, ‖χ.LFunction ⟨0, ρ.im + t⟩‖ ≤ L * (1 + t ^ 2)) :
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let M := (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
    ‖∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ≤
      B * Y ^ (-ρ.re) * M * L * (∫ t : ℝ, W t) / (2 * Real.pi) := by
  intro f M
  let P := jutilaMollifier χ r V ξ
  let d := -ρ.re
  let z := fun t : ℝ ↦ (d : ℂ) + Complex.I * t
  let K := fun w : ℂ ↦ Complex.Gamma w * ((Y : ℂ) ^ w * (P (ρ + w) * χ.LFunction (ρ + w)))
  have hd : -1 < d := neg_lt_neg hβ₁
  have hd₀ : d < 0 := neg_lt_zero.mpr hβ₀
  have hY₀ := zero_lt_one.trans_le hY
  have hz_re (t : ℝ) : (z t).re = d := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hz_im (t : ℝ) : (z t).im = t := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hz' (t : ℝ) : ρ + z t = ⟨0, ρ.im + t⟩ := by
    apply Complex.ext
    · rw [Complex.add_re, hz_re]
      exact add_neg_cancel _
    · exact congrArg (ρ.im + ·) (hz_im t)
  have hline : Continuous fun t : ℝ ↦ K (z t) := by
    have hz_c : Continuous z :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne₀ (u : ℝ) : z u ≠ 0 := fun he ↦ hd₀.ne ((hz_re u).symm.trans (congrArg Complex.re he))
    have h :=
      cgl_regular_product_differentiable χ hne P (differentiable_jutilaMollifier χ r V ξ) hY₀ ρ
        (by rwa [hz_re])
    have hcont := h.continuousAt.comp hz_c.continuousAt (x := t)
    exact
      hcont.congr (Filter.Eventually.of_forall (fun u ↦ cgl_regular_product_eq χ P Y hρ (hne₀ u)))
  have hM : 0 ≤ M :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hb (t : ℝ) : ‖K (z t)‖ ≤ (B * Y ^ d * M * L) * W t := by
    have hp : ‖P (ρ + z t)‖ ≤ M := norm_jutilaMollifier_le χ hr V ξ (by rw [hz'])
    have hl : ‖χ.LFunction (ρ + z t)‖ ≤ L * (1 + t ^ 2) := by
      rw [hz']
      exact hL t
    dsimp only [K]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY₀, hz_re]
    have hL₀ : 0 ≤ L := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one] using
        (norm_nonneg (χ.LFunction ⟨0, ρ.im + 0⟩)).trans (hL 0)
    calc
      _ ≤ ‖Complex.Gamma (z t)‖ * (Y ^ d * (M * (L * (1 + t ^ 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul hp hl (norm_nonneg _) hM)
            (Real.rpow_nonneg hY₀.le _))
          (norm_nonneg _)
      _ = Y ^ d * M * L * (‖Complex.Gamma (z t)‖ * (1 + t ^ 2)) := by ring
      _ ≤ Y ^ d * M * L * (B * W t) :=
        mul_le_mul_of_nonneg_left (hΓ t)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hY₀.le _) hM) hL₀)
      _ = _ := by ring
  have he :=
    jutila_mollifier_shifted_line hq χ hne hr V ξ hρ hY hc hd hd₀ hRight
      (show 0 ≤ ρ.re + d from (add_neg_cancel ρ.re).ge)
  change ‖∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ≤ _
  rw [show
      (∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)) =
        Analysis.inverseMellin K d 1
      from he]
  exact norm_inverseMellin_one_le_weighted K d hW hline.aestronglyMeasurable hb

/-- Convert an imaginary-axis L-value majorant into a bound for the smoothed Jutila sum.
The explicit gamma weight and the finite mollifier norm control the other factors. -/
private theorem norm_jutila_boundary_of_bound {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ)
    {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ} (hY : 1 ≤ Y)
    (hc : 0 < c) (hRight : 1 < ρ.re + c) {L : ℝ}
    (hL : ∀ t : ℝ, ‖χ.LFunction ⟨0, ρ.im + t⟩‖ ≤ L * (1 + t ^ 2)) :
    let B := 4 * (Real.Gamma (2 - ρ.re) / (ρ.re * (1 - ρ.re)) + Real.Gamma (4 - ρ.re))
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let M := (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
    ‖∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ≤
      B * Y ^ (-ρ.re) * M * L / 2 := by
  intro B f M
  have hΓ (t : ℝ) :
    ‖Complex.Gamma ((-ρ.re : ℝ) + Complex.I * t)‖ * (1 + t ^ 2) ≤ B * (1 + t ^ 2)⁻¹ := by
    have hh : ‖Complex.Gamma ((-ρ.re : ℝ) + Complex.I * t)‖ ≤ B / (1 + t ^ 2) ^ 2 := by
      simpa only [B, neg_neg, add_comm (-ρ.re), sub_eq_add_neg] using
        norm_gamma_negative_line_le (neg_lt_neg hβ₁) (neg_lt_zero.mpr hβ₀) t
    have hden := jutila_denom_pos t
    refine (mul_le_mul_of_nonneg_right hh hden.le).trans_eq ?_
    rw [sq, ← div_div, div_mul_cancel₀ _ hden.ne', div_eq_mul_inv]
  have h :=
    norm_jutila_boundary_weighted hq χ hne hr V ξ hρ hβ₀ hβ₁ hY hc hRight integrable_inv_one_add_sq
      hΓ hL
  rw [integral_univ_inv_one_add_sq] at h
  exact h.trans_eq (mul_div_mul_right _ _ Real.pi_pos.ne')

/-- At a nonprincipal zero with real part strictly between zero and one, bound the norm of the
smoothed Jutila detector after shifting to the imaginary axis of the L-function. The bound is
explicit in the modulus, zero, mollifier weights, and smoothing scale. -/
public theorem norm_jutila_mollifier_boundary_le {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ)
    {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ} (hY : 1 ≤ Y)
    (hc : 0 < c) (hRight : 1 < ρ.re + c) :
    let B := 4 * (Real.Gamma (2 - ρ.re) / (ρ.re * (1 - ρ.re)) + Real.Gamma (4 - ρ.re))
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let M := (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
    ‖∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ≤
      B * Y ^ (-ρ.re) * M * (q + 4 * (q : ℝ) ^ 2 * (1 + |ρ.im|) ^ 2) / 2 := by
  exact
    norm_jutila_boundary_of_bound hq χ hne hr V ξ hρ hβ₀ hβ₁ hY hc hRight
      (norm_lFunction_imaginary_le hq hne ρ.im)

/-- Separate the ordinate of the zero from the height variable in the primitive functional
equation bound, retaining the square-root dependence on the modulus. -/
private theorem norm_primitive_imaginary_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (y t : ℝ) :
    ‖χ.LFunction ⟨0, y + t⟩‖ ≤
      (2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |y|) *
          (3 + Real.log q + |y|)) *
        (1 + t ^ 2) := by
  let s : ℂ := ⟨0, y + t⟩
  have h := DirichletL.norm_primitive_lFunction_zero_le hq hp hne (s := s) rfl
  have hnorm : ‖s‖ ≤ |y| + |t| := by
    have he := Complex.norm_le_abs_re_add_abs_im s
    change ‖s‖ ≤ |(0 : ℝ)| + |y + t| at he
    rw [abs_zero, zero_add] at he
    exact he.trans (abs_add_le _ _)
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.le_of_lt hq))
  have ha : 1 + ‖s‖ ≤ (1 + |y|) * (1 + |t|) := by
    nlinarith only [hnorm, mul_nonneg (abs_nonneg y) (abs_nonneg t)]
  have hb : 3 + Real.log q + ‖s‖ ≤ (3 + Real.log q + |y|) * (1 + |t|) := by
    nlinarith only [hnorm, mul_nonneg (add_nonneg hlog (abs_nonneg y)) (abs_nonneg t), abs_nonneg t]
  have hc : 0 ≤ DirichletL.boundaryGammaConstant := by
    unfold DirichletL.boundaryGammaConstant
    exact
      mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        (add_nonneg
          (div_nonneg (Real.Gamma_pos_of_pos (by norm_num only)).le
            (Real.Gamma_pos_of_pos zero_lt_one).le)
          (div_nonneg (Real.Gamma_pos_of_pos zero_lt_one).le
            (Real.Gamma_pos_of_pos (by norm_num only)).le))
  have hlog₀ := add_nonneg zero_le_three hlog
  have hprod := mul_le_mul ha hb (add_nonneg hlog₀ (norm_nonneg _)) (jutila_heights_nonneg y t)
  have hsq : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith only [sq_nonneg (|t| - 1), sq_abs t]
  have hprod' :
    (1 + ‖s‖) * (3 + Real.log q + ‖s‖) ≤
      (1 + |y|) * (3 + Real.log q + |y|) * (2 * (1 + t ^ 2)) := by
    refine
      hprod.trans
        ((le_of_eq ?_).trans
          (mul_le_mul_of_nonneg_left hsq
            (mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (add_nonneg hlog₀ (abs_nonneg _)))))
    ring
  refine h.trans ?_
  rw [mul_assoc DirichletL.boundaryGammaConstant]
  exact
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod' hc)
          (Real.rpow_nonneg (Nat.cast_nonneg q) _)).trans_eq
      (by ring)

/-- At a nonprincipal zero of a primitive character, bound the smoothed Jutila sum using the
functional equation on the imaginary axis. The modulus enters as its square root times a
logarithmic factor, in addition to its use in the chosen mollifier. -/
public theorem norm_jutila_primitive_boundary_le {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r)
    (V : ℕ) (ξ : ℕ → ℚ) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ}
    (hY : 1 ≤ Y) (hc : 0 < c) (hRight : 1 < ρ.re + c) :
    let B := 4 * (Real.Gamma (2 - ρ.re) / (ρ.re * (1 - ρ.re)) + Real.Gamma (4 - ρ.re))
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let M := (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
    ‖∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ≤
      B * Y ^ (-ρ.re) * M *
          (2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
            (3 + Real.log q + |ρ.im|)) /
        2 := by
  exact
    norm_jutila_boundary_of_bound hq χ hne hr V ξ hρ hβ₀ hβ₁ hY hc hRight
      (norm_primitive_imaginary_le hq hp hne ρ.im)

/-- Separate the zero ordinate from the integration height while retaining logarithmic growth
from the dual L-function value. -/
private theorem norm_primitive_imaginary_log_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (y t : ℝ) :
    ‖χ.LFunction ⟨0, y + t⟩‖ ≤
      (2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |y|) *
          (2 + Real.log ((q : ℝ) * (3 + |y|)))) *
        (1 + t ^ 2) := by
  let s : ℂ := ⟨0, y + t⟩
  let A : ℝ := (q : ℝ) * (3 + |y|)
  let D : ℝ := (q : ℝ) * (3 + ‖s‖)
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.le_of_lt hq)
  have hq₀ := zero_lt_one.trans_le hq₁
  have hA₁ : 1 ≤ A := one_le_mul_of_one_le_of_one_le hq₁ (by linarith only [abs_nonneg y])
  have hD₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le hq₁ (by linarith only [norm_nonneg s])
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA₁
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD₁
  have ht : 0 < 1 + |t| := zero_lt_one.trans_le (le_add_of_nonneg_right (abs_nonneg t))
  have hnorm : ‖s‖ ≤ |y| + |t| := by
    have he := Complex.norm_le_abs_re_add_abs_im s
    change ‖s‖ ≤ |(0 : ℝ)| + |y + t| at he
    rw [abs_zero, zero_add] at he
    exact he.trans (abs_add_le _ _)
  have ha : 1 + ‖s‖ ≤ (1 + |y|) * (1 + |t|) := by
    nlinarith only [hnorm, mul_nonneg (abs_nonneg y) (abs_nonneg t)]
  have hDA : D ≤ A * (1 + |t|) := by
    dsimp only [D, A]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq₀.le
    nlinarith only [hnorm, mul_nonneg (abs_nonneg y) (abs_nonneg t), abs_nonneg t]
  have hlogs : Real.log D ≤ Real.log (A * (1 + |t|)) :=
    Real.log_le_log (zero_lt_one.trans_le hD₁) hDA
  rw [Real.log_mul (zero_lt_one.trans_le hA₁).ne' ht.ne'] at hlogs
  have hb : 2 + Real.log D ≤ (2 + Real.log A) * (1 + |t|) := by
    have hl := Real.log_le_sub_one_of_pos ht
    nlinarith only [hl, hlogs, mul_nonneg hlog (abs_nonneg t), abs_nonneg t]
  have hC : 0 ≤ DirichletL.boundaryGammaConstant := by
    unfold DirichletL.boundaryGammaConstant
    exact
      mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        (add_nonneg
          (div_nonneg (Real.Gamma_pos_of_pos (by norm_num only)).le
            (Real.Gamma_pos_of_pos zero_lt_one).le)
          (div_nonneg (Real.Gamma_pos_of_pos zero_lt_one).le
            (Real.Gamma_pos_of_pos (by norm_num only)).le))
  have h1 : 0 ≤ (1 + |y|) * (1 + |t|) := jutila_heights_nonneg y t
  have h2 : 0 ≤ (1 + |y|) * (2 + Real.log A) :=
    mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (add_nonneg (by norm_num only) hlog)
  have hsq : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith only [sq_nonneg (|t| - 1), sq_abs t]
  have hprod : (1 + ‖s‖) * (2 + Real.log D) ≤ (1 + |y|) * (2 + Real.log A) * (2 * (1 + t ^ 2)) := by
    calc
      _ ≤ _ := mul_le_mul ha hb (add_nonneg (by norm_num only) hlogD) h1
      _ = (1 + |y|) * (2 + Real.log A) * (1 + |t|) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq h2
  have h := DirichletL.norm_primitive_lFunction_zero_log_le hq hp hne (s := s) rfl
  change ‖χ.LFunction s‖ ≤ _
  refine h.trans ?_
  rw [mul_assoc DirichletL.boundaryGammaConstant]
  exact
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hC)
          (Real.rpow_nonneg hq₀.le _)).trans_eq
      (by
        unfold A; ring)

/-- The smoothed Jutila detector at a primitive zero has linear-logarithmic dependence on
its ordinate, using the height-dependent Abel cutoff in the dual L-value. -/
public theorem norm_jutila_primitive_boundary_log_le {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r)
    (V : ℕ) (ξ : ℕ → ℚ) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ}
    (hY : 1 ≤ Y) (hc : 0 < c) (hRight : 1 < ρ.re + c) :
    let B := 4 * (Real.Gamma (2 - ρ.re) / (ρ.re * (1 - ρ.re)) + Real.Gamma (4 - ρ.re))
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let M := (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
    ‖∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ≤
      B * Y ^ (-ρ.re) * M *
          (2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
            (2 + Real.log ((q : ℝ) * (3 + |ρ.im|)))) /
        2 := by
  exact
    norm_jutila_boundary_of_bound hq χ hne hr V ξ hρ hβ₀ hβ₁ hY hc hRight
      (norm_primitive_imaginary_log_le hq hp hne ρ.im)

/-- The Cauchy tail plus the local reciprocal-distance bound for a gamma pole at distance
`a` from the integration line. The local term is restricted to ordinates of norm at most one. -/
private noncomputable def gammaPoleWeight (a t : ℝ) : ℝ :=
  (1 + t ^ 2)⁻¹ + (Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ ↦ (a + |x|)⁻¹) t

/-- The local reciprocal-distance majorant is integrable for positive distance `a`.
Its integral contributes twice the logarithm from integrating on the positive half interval. -/
private theorem gammaPoleWeight_integral {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (gammaPoleWeight a) ∧
      (∫ t : ℝ, gammaPoleWeight a t) = Real.pi + 2 * Real.log ((a + 1) / a) := by
  let f := fun t : ℝ ↦ (a + |t|)⁻¹
  have hc : Continuous f :=
    (continuous_const.add continuous_abs).inv₀
      (fun t ↦ (add_pos_of_pos_of_nonneg ha (abs_nonneg t)).ne')
  have hi :=
    (hc.integrableOn_Icc (a := -1) (b := 1) (μ := MeasureTheory.volume)).integrable_indicator
      measurableSet_Icc
  refine ⟨integrable_inv_one_add_sq.add hi, ?_⟩
  have hhalf : (∫ t in (0 : ℝ)..1, f t) = Real.log ((a + 1) / a) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (a + t)⁻¹ := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro t ht
        exact congrArg (fun x : ℝ ↦ (a + x)⁻¹) (abs_of_nonneg ht.1.le)
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹) a, add_zero,
          integral_inv_of_pos ha (add_pos ha zero_lt_one)]
  have hleft : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    rw [←
      show (∫ t in (0 : ℝ)..1, f (-t)) = ∫ t in (-1 : ℝ)..0, f t by
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg (a := 0) (b := 1) f]
    simp only [f, abs_neg]
  change (∫ t : ℝ, (1 + t ^ 2)⁻¹ + (Set.Icc (-1 : ℝ) 1).indicator f t) = _
  rw [MeasureTheory.integral_add integrable_inv_one_add_sq hi, integral_univ_inv_one_add_sq,
    MeasureTheory.integral_indicator measurableSet_Icc, ←
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc, ←
    intervalIntegral.integral_of_le (by norm_num only : (-1 : ℝ) ≤ 1), ←
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1),
    hleft, hhalf]
  ring

/-- Multiply the gamma factor by the quadratic L-value envelope. Near ordinate zero, retain
the distance to the pole at minus one. Away from zero, use fourth-order gamma decay. -/
private theorem norm_gamma_mul_cauchy_le {d : ℝ} (hd : -1 < d) (hd₀ : d < 0) (t : ℝ) :
    ‖Complex.Gamma ((d : ℂ) + Complex.I * t)‖ * (1 + t ^ 2) ≤
      (4 * Real.Gamma (d + 2) / (-d) + 4 * Real.Gamma (d + 4)) * gammaPoleWeight (d + 1) t := by
  let z := (d : ℂ) + Complex.I * t
  let a := d + 1
  let C := 4 * Real.Gamma (d + 2) / (-d)
  let D := 4 * Real.Gamma (d + 4)
  have hC : 0 ≤ C :=
    div_nonneg (mul_nonneg (by norm_num only) (Real.Gamma_pos_of_pos (by linarith only [hd])).le)
      (neg_nonneg.mpr hd₀.le)
  have hD : 0 ≤ D :=
    mul_nonneg (by norm_num only) (Real.Gamma_pos_of_pos (by linarith only [hd])).le
  have ha : 0 < a := by
    dsimp only [a]; linarith only [hd]
  have hr : z.re = d := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hi : z.im = t := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hweight : 0 ≤ (1 + t ^ 2)⁻¹ := inv_nonneg.mpr (jutila_denom_pos t).le
  change ‖Complex.Gamma z‖ * (1 + t ^ 2) ≤ (C + D) * gammaPoleWeight a t
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · have hn : -d ≤ ‖z‖ := by simpa only [hr, abs_of_neg hd₀] using Complex.abs_re_le_norm z
    have hn₁ : a ≤ ‖z + 1‖ := by
      simpa only [Complex.add_re, Complex.one_re, hr, ← show a = d + 1 from rfl,
        abs_of_pos ha] using Complex.abs_re_le_norm (z + 1)
    have hn₂ : |t| ≤ ‖z + 1‖ := by
      simpa only [Complex.add_im, Complex.one_im, hi, add_zero] using Complex.abs_im_le_norm (z + 1)
    have hn' : (a + |t|) / 2 ≤ ‖z + 1‖ := by linarith only [hn₁, hn₂]
    have hz₀ : z ≠ 0 := fun he ↦ hd₀.ne (hr.symm.trans (congrArg Complex.re he))
    have hz₁ : z + 1 ≠ 0 := fun he ↦
      ha.ne'
        (by
          simpa only [Complex.add_re, hr, Complex.one_re, Complex.zero_re] using
            congrArg Complex.re he)
    have hG : ‖Complex.Gamma ((z + 1) + 1)‖ ≤ Real.Gamma (d + 2) := by
      have he : ((z + 1) + 1).re = d + 2 := by
        simp only [Complex.add_re, hr, Complex.one_re]
        ring
      rw [← he]
      exact Analysis.norm_Gamma_le_realGamma (he.symm ▸ (by linarith only [hd] : 0 < d + 2))
    rw [Complex.Gamma_add_one _ hz₁, Complex.Gamma_add_one _ hz₀, norm_mul, norm_mul, ←
      mul_assoc] at hG
    have hnm := mul_le_mul hn' hn (neg_nonneg.mpr hd₀.le) (norm_nonneg _)
    have hΓ := (mul_le_mul_of_nonneg_right hnm (norm_nonneg (Complex.Gamma z))).trans hG
    have hpos := add_pos_of_pos_of_nonneg ha (abs_nonneg t)
    have hβ := neg_pos.mpr hd₀
    have hΓ' : ‖Complex.Gamma z‖ ≤ (C / 2) * (a + |t|)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hpos).mpr
      dsimp only [C]
      apply (le_of_mul_le_mul_right ?_ hβ)
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hβ.ne']
      linarith only [hΓ]
    have hsq : t ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
      simpa only [sq_abs, one_pow] using h
    simp only [gammaPoleWeight, Set.indicator_of_mem ht]
    calc
      _ ≤ ((C / 2) * (a + |t|)⁻¹) * 2 :=
        mul_le_mul hΓ' (by linarith only [hsq]) (jutila_denom_pos t).le ((norm_nonneg _).trans hΓ')
      _ = C * (a + |t|)⁻¹ := by ring
      _ ≤ _ :=
        mul_le_mul (le_add_of_nonneg_right hD) (le_add_of_nonneg_left hweight)
          (inv_nonneg.mpr hpos.le) (add_nonneg hC hD)
  · have ht₁ : 1 ≤ |t| := le_of_lt (lt_of_not_ge (fun h ↦ ht (abs_le.mp h)))
    have ht₀ : t ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ht₁)
    have hG :=
      Analysis.norm_Gamma_le_im_fourth (s := z)
        (by
          rw [hr]; linarith only [hd])
        (hi.symm ▸ ht₀)
    rw [hr, hi] at hG
    have hsq : 1 ≤ t ^ 2 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one ht₁ 2
    have hpow : (1 + t ^ 2) ^ 2 ≤ 4 * t ^ 4 := by
      have hh :=
        pow_le_pow_left₀ (jutila_denom_pos t).le (show 1 + t ^ 2 ≤ 2 * t ^ 2 by linarith only [hsq])
          2
      exact hh.trans_eq (by ring)
    have hγ : ‖Complex.Gamma z‖ * (1 + t ^ 2) ^ 2 ≤ D := by
      refine
        (mul_le_mul hG hpow (sq_nonneg _)
              (div_nonneg (Real.Gamma_pos_of_pos (by linarith only [hd])).le
                (Even.pow_nonneg (by decide : Even 4) _))).trans_eq
          ?_
      dsimp only [D]
      exact jutila_gamma_tail_cancel _ (pow_ne_zero _ ht₀)
    simp only [gammaPoleWeight, Set.indicator_of_notMem ht, add_zero]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (jutila_denom_pos t)).mpr
    rw [mul_assoc, ← sq]
    exact hγ.trans (le_add_of_nonneg_left hC)

/-- At a nonprincipal zero of a primitive character, the contribution from the nearby gamma
pole is logarithmic in the inverse distance to real part one. The other factors use the
primitive functional equation and the height-dependent Abel cutoff. -/
public theorem norm_jutila_primitive_pole_le {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r)
    (V : ℕ) (ξ : ℕ → ℚ) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ}
    (hY : 1 ≤ Y) (hc : 0 < c) (hRight : 1 < ρ.re + c) :
    let B := 4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re)
    let f : ℕ → ℂ := fun n ↦
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let M := (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
    let L :=
      2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
        (2 + Real.log ((q : ℝ) * (3 + |ρ.im|)))
    ‖∑' n, LSeries.term f ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ≤
      B * Y ^ (-ρ.re) * M * L * (Real.pi + 2 * Real.log ((1 - ρ.re + 1) / (1 - ρ.re))) /
        (2 * Real.pi) := by
  intro B f M L
  obtain ⟨hW, hmass⟩ := gammaPoleWeight_integral (sub_pos.mpr hβ₁)
  have hΓ (t : ℝ) :
    ‖Complex.Gamma ((-ρ.re : ℝ) + Complex.I * t)‖ * (1 + t ^ 2) ≤
      B * gammaPoleWeight (1 - ρ.re) t := by
    simpa only [B, neg_neg, sub_eq_add_neg, add_comm (-ρ.re)] using
      norm_gamma_mul_cauchy_le (neg_lt_neg hβ₁) (neg_lt_zero.mpr hβ₀) t
  rw [← hmass]
  exact
    norm_jutila_boundary_weighted hq χ hne hr V ξ hρ hβ₀ hβ₁ hY hc hRight hW hΓ
      (norm_primitive_imaginary_log_le hq hp hne ρ.im)

/-- Average the smoothed primitive detector with reciprocal weights over squarefree moduli up to
`R`. The gamma-pole loss remains logarithmic, and the averaged mollifier mass grows at most
linearly in `R`. A subset allows the coprimality restriction on the auxiliary moduli. -/
public theorem norm_sum_jutila_primitive_pole_le {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {R : ℕ} (S : Finset ℕ)
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (V : ℕ) (ξ : ℕ → ℚ) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ} (hY : 1 ≤ Y) (hc : 0 < c)
    (hRight : 1 < ρ.re + c) :
    let B := 4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re)
    let f (r n : ℕ) : ℂ :=
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let A := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
    let L :=
      2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
        (2 + Real.log ((q : ℝ) * (3 + |ρ.im|)))
    let E := (Real.pi + 2 * Real.log ((1 - ρ.re + 1) / (1 - ρ.re))) / (2 * Real.pi)
    ‖∑ r ∈ S,
          (∑' n, LSeries.term (f r) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)) / (r : ℂ)‖ ≤
      (B * Y ^ (-ρ.re) * L * E * A) * (4 * R) := by
  intro B f A L E
  let D (r : ℕ) := ∑' n, LSeries.term (f r) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hE : 0 ≤ E := by
    have hδ : 0 < 1 - ρ.re := sub_pos.mpr hβ₁
    have hlog :=
      Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith only : 1 * (1 - ρ.re) ≤ 1 - ρ.re + 1))
    exact div_nonneg (by linarith only [Real.pi_pos, hlog]) (mul_nonneg zero_le_two Real.pi_pos.le)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact
      add_nonneg
        (div_nonneg
          (mul_nonneg (by norm_num only) (Real.Gamma_pos_of_pos (by linarith only [hβ₁])).le)
          hβ₀.le)
        (mul_nonneg (by norm_num only) (Real.Gamma_pos_of_pos (by linarith only [hβ₁])).le)
  have hL : 0 ≤ L := by
    have h :=
      (norm_nonneg (χ.LFunction ⟨0, ρ.im + 0⟩)).trans
        (norm_primitive_imaginary_log_le hq hp hne ρ.im 0)
    simpa only [L, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one] using h
  let C := B * Y ^ (-ρ.re) * L * E * A
  have hC : 0 ≤ C :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (zero_le_one.trans hY) _)) hL) hE) hA
  change ‖∑ r ∈ S, D r / (r : ℂ)‖ ≤ C * (4 * R)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ S, C * ((r : ℝ) / r.totient) := by
      apply Finset.sum_le_sum
      intro r hmem
      have hsq := (Finset.mem_filter.mp (hS hmem)).2
      have h := norm_jutila_primitive_pole_le hq χ hp hne hsq V ξ hρ hβ₀ hβ₁ hY hc hRight
      have h' : ‖D r‖ ≤ C * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := by
        change ‖D r‖ ≤ (B * Y ^ (-ρ.re) * L * E * A) * _
        calc
          _ ≤ B * Y ^ (-ρ.re) * (A * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) * L * E := by
            simpa only [D, f, A, B, L, E, div_eq_mul_inv, mul_assoc] using h
          _ = _ := by ring
      rw [norm_div, Complex.norm_natCast]
      exact
        (div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)).trans
          (by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (jutila_product_ratio_le hsq) hC)
    _ = C * ∑ r ∈ S, (r : ℝ) / r.totient := by rw [Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hS
              (fun r _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
          (AnalyticNumberTheory.Arithmetic.sum_squarefree_totient_ratio_le_four R))
        hC

/-- Absolute convergence on the line one unit to the right implies summability after
exponential weighting, since the exponential at a positive index is bounded by its reciprocal. -/
public theorem jutila_smoothed_term_summable {f : ℕ → ℂ} {s : ℂ} {Y : ℝ} (hY : 0 < Y)
    (hf : LSeriesSummable f (s + 1)) :
    Summable (fun n ↦ LSeries.term f s n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)) := by
  apply summable_norm_iff.mp
  refine ((summable_norm_iff.mpr hf).mul_left Y).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero, zero_mul, norm_zero, mul_zero, le_refl]
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hb : Real.exp (-((n : ℝ) / Y)) ≤ Y / n := by
    rw [Real.exp_neg]
    exact
      (inv_anti₀ (div_pos hn₀ hY)
            ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))).trans_eq
        (inv_div _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    max_eq_right (Nat.one_le_iff_ne_zero.mpr hn)]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  simp only [LSeries.norm_term_eq, hn, ite_false, Complex.add_re, Complex.one_re, Real.rpow_add hn₀,
    Real.rpow_one]
  rw [div_mul_div_comm, ← mul_div_assoc, mul_comm Y]

/-- Under the coefficient normalization and cancellation through `Z`, the smoothed series is
its index-one contribution plus the tail above `Z`. -/
private theorem jutila_smoothed_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r V Z : ℕ}
    (hr : Squarefree r) (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {s : ℂ}
    (hs : 0 < s.re) {Y : ℝ} (hY : 0 < Y) :
    let f (n : ℕ) : ℂ :=
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let a (n : ℕ) := LSeries.term f s n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    (∑' n, a n) = (Real.exp (-1 / Y) : ℂ) + ∑' n, if Z < n then a n else 0 := by
  intro f a
  have hs' : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith only [hs]
  have hsum : Summable a :=
    jutila_smoothed_term_summable hY (jutila_mollifier_hasSum χ hr V ξ hs').summable
  have h₁ : a 1 = (Real.exp (-1 / Y) : ℂ) := by
    have hmem : 1 ∈ Finset.Ioc 0 V := Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one, hV⟩
    simp only [a, f, LSeries.term_of_ne_zero Nat.one_ne_zero, Nat.cast_one, map_one,
      jutilaWeight_at_one, Nat.divisors_one, Finset.singleton_inter_of_mem hmem,
      Finset.sum_singleton, hξ, Rat.cast_one, Complex.one_cpow, div_one, max_self, one_mul, neg_div]
  rw [hsum.tsum_eq_add_tsum_ite 1, h₁]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : Z < n
  · rw [ite_eq_left hn, ite_eq_right (ne_of_gt (hZ.trans_lt hn))]
  · rw [ite_eq_right hn]
    by_cases hone : n = 1
    · rw [ite_eq_left hone]
    · rw [ite_eq_right hone]
      by_cases hzero : n = 0
      · simp only [hzero, a, LSeries.term_zero, zero_mul]
      · have ht : 1 < n := lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hzero) (Ne.symm hone)
        simp only [a, f, LSeries.term_of_ne_zero hzero, hsmall n ht (le_of_not_gt hn),
          Rat.cast_zero, mul_zero, zero_div, zero_mul]

/-- At a primitive zero, the norm of the averaged smoothed tail above `Z` is bounded below by
the reciprocal mass from index one minus the explicit contour bound. The coefficient conditions
remove indices two through `Z`. -/
public theorem jutila_tail_lower_at_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {R : ℕ} (S : Finset ℕ)
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ)
    (hξ : ξ 1 = 1) (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0)
    {ρ : ℂ} (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ} (hY : 1 ≤ Y)
    (hc : 0 < c) (hRight : 1 < ρ.re + c) :
    let B := 4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re)
    let f (r n : ℕ) : ℂ :=
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let A := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
    let L :=
      2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
        (2 + Real.log ((q : ℝ) * (3 + |ρ.im|)))
    let E := (Real.pi + 2 * Real.log ((1 - ρ.re + 1) / (1 - ρ.re))) / (2 * Real.pi)
    Real.exp (-1 / Y) * (∑ r ∈ S, (r : ℝ)⁻¹) - (B * Y ^ (-ρ.re) * L * E * A) * (4 * R) ≤
      ‖∑ r ∈ S,
          (∑' n,
              if Z < n then LSeries.term (f r) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
              else 0) /
            (r : ℂ)‖ := by
  intro B f A L E
  let a (r n : ℕ) := LSeries.term (f r) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
  let F := ∑ r ∈ S, (∑' n, a r n) / (r : ℂ)
  let T := ∑ r ∈ S, (∑' n, if Z < n then a r n else 0) / (r : ℂ)
  let m : ℝ := Real.exp (-1 / Y) * (∑ r ∈ S, (r : ℝ)⁻¹)
  have hm : 0 ≤ m :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
  have he : F = (m : ℂ) + T := by
    calc
      F =
          ∑ r ∈ S,
            ((Real.exp (-1 / Y) : ℂ) / (r : ℂ) + (∑' n, if Z < n then a r n else 0) / (r : ℂ)) :=
        by
        apply Finset.sum_congr rfl
        intro r hmem
        have hsq := (Finset.mem_filter.mp (hS hmem)).2
        have hsplit := jutila_smoothed_split χ hsq hV hZ ξ hξ hsmall hβ₀ (zero_lt_one.trans_le hY)
        change (∑' n, a r n) = _ at hsplit
        rw [hsplit, add_div]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [m, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv,
          Complex.ofReal_natCast, Finset.mul_sum, div_eq_mul_inv]
  have hf : ‖F‖ ≤ (B * Y ^ (-ρ.re) * L * E * A) * (4 * R) :=
    norm_sum_jutila_primitive_pole_le hq χ hp hne S hS V ξ hρ hβ₀ hβ₁ hY hc hRight
  have htri := norm_sub_le F T
  rw [he, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm] at htri
  change m - (B * Y ^ (-ρ.re) * L * E * A) * (4 * R) ≤ ‖T‖
  rw [← he] at htri
  linarith only [htri, hf]

/-- Truncating an exponentially dominated tail at `U` costs at most the geometric series
starting at index `U + 1`. -/
private theorem norm_tsum_sub_Ioc_le_exp {a : ℕ → ℂ} (ha : Summable a) {Z U : ℕ} (hZU : Z ≤ U)
    {Y M : ℝ} (hY : 0 < Y) (hb : ∀ n : ℕ, U < n → ‖a n‖ ≤ M * Real.exp (-(n : ℝ) / Y)) :
    ‖(∑' n, if Z < n then a n else 0) - ∑ n ∈ Finset.Ioc Z U, a n‖ ≤
      M * Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y)) := by
  let b := fun n ↦ if Z < n then a n else 0
  have hbs : Summable b := by
    apply summable_norm_iff.mp
    refine (summable_norm_iff.mpr ha).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    intro n
    dsimp only [b]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hfin : (∑ n ∈ Finset.range (U + 1), b n) = ∑ n ∈ Finset.Ioc Z U, a n := by
    simp only [b, ← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Ioc, and_comm]
  have hsplit := hbs.sum_add_tsum_nat_add (U + 1)
  rw [hfin] at hsplit
  have hshift (n : ℕ) : b (n + (U + 1)) = a (n + (U + 1)) := by
    have hn : U < n + (U + 1) := (Nat.lt_succ_self U).trans_le (Nat.le_add_left _ _)
    exact ite_eq_left (hZU.trans_lt hn)
  simp only [hshift] at hsplit
  change ‖(∑' n, b n) - ∑ n ∈ Finset.Ioc Z U, a n‖ ≤ _
  rw [← hsplit, add_sub_cancel_left]
  let x := Real.exp (-1 / Y)
  let C := M * Real.exp (-((U : ℝ) + 1) / Y)
  have hx₀ : 0 ≤ x := (Real.exp_pos _).le
  have hx₁ : x < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num only) hY)
  have hgeom : Summable (fun n : ℕ ↦ C * x ^ n) := (summable_geometric_of_lt_one hx₀ hx₁).mul_left C
  have hb' (n : ℕ) : ‖a (n + (U + 1))‖ ≤ C * x ^ n := by
    refine (hb _ ((Nat.lt_succ_self U).trans_le (Nat.le_add_left _ _))).trans_eq ?_
    dsimp only [C, x]
    rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    rw [Nat.cast_add, Nat.cast_succ]
    ring
  have hsn := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb'
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hb' hgeom).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx₀ hx₁]
  rfl

/-- With nonnegative real part, the norm of one Jutila series term before smoothing is at
most the divisor-coefficient mass times the auxiliary prime product. -/
private theorem norm_jutila_term_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r V : ℕ)
    (ξ : ℕ → ℚ) {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    let f (n : ℕ) : ℂ :=
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    ‖LSeries.term f s n‖ ≤
      (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := by
  intro f
  have hf : ‖f n‖ ≤ (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := by
    have hsum :
      ‖((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)‖ ≤ ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)| := by
      rw [Rat.cast_sum]
      refine (norm_sum_le _ _).trans ?_
      simp only [Complex.norm_ratCast]
      exact
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun k _ _ ↦ abs_nonneg _)
    dsimp only [f]
    rw [norm_mul, norm_mul, mul_comm (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|)]
    exact
      mul_le_mul
        ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (norm_jutilaWeight_le r n))
        hsum (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) zero_le_one)
  by_cases hn : n = 0
  · simpa only [hn, LSeries.term_zero, norm_zero] using (norm_nonneg (f n)).trans hf
  rw [LSeries.norm_term_eq, ite_eq_right hn]
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  exact (div_le_self (norm_nonneg _) (Real.one_le_rpow hn' hs)).trans hf

/-- Bound the error from replacing the averaged infinite tail above `Z` by the finite interval
`Z < n ≤ U`. The geometric remainder is multiplied by the averaged coefficient mass. -/
public theorem norm_jutila_tail_cutoff_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {R Z U : ℕ} (S : Finset ℕ) (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hZU : Z ≤ U) (V : ℕ)
    (ξ : ℕ → ℚ) {s : ℂ} (hs : 0 < s.re) {Y : ℝ} (hY : 0 < Y) :
    let f (r n : ℕ) : ℂ :=
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let a (r n : ℕ) := LSeries.term (f r) s n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
    ‖(∑ r ∈ S, (∑' n, if Z < n then a r n else 0) / (r : ℂ)) -
          ∑ r ∈ S, (∑ n ∈ Finset.Ioc Z U, a r n) / (r : ℂ)‖ ≤
      ((∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) * (4 * R)) *
        (Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y))) := by
  intro f a
  let A := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
  let E := Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y))
  have hE : 0 ≤ E :=
    div_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num only) hY.le)))
  have hs' : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith only [hs]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ S, (A * E) * ((r : ℝ) / r.totient) := by
      apply Finset.sum_le_sum
      intro r hmem
      have hsq := (Finset.mem_filter.mp (hS hmem)).2
      let P := ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
      have hsum : Summable (a r) :=
        jutila_smoothed_term_summable hY (jutila_mollifier_hasSum χ hsq V ξ hs').summable
      have hb (n : ℕ) (hn : U < n) : ‖a r n‖ ≤ (A * P) * Real.exp (-(n : ℝ) / Y) := by
        have hn' := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le U |>.trans_lt hn))
        dsimp only [a]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          max_eq_right hn', neg_div]
        exact mul_le_mul_of_nonneg_right (norm_jutila_term_le χ r V ξ hs.le n) (Real.exp_pos _).le
      have htail := norm_tsum_sub_Ioc_le_exp hsum hZU hY hb
      rw [← sub_div, norm_div, Complex.norm_natCast]
      refine (div_le_div_of_nonneg_right htail (Nat.cast_nonneg _)).trans ?_
      change ((A * P) * Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y))) / r ≤ _
      have he :
        (A * P) * Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y)) / r =
          (A * E) * (P / r) := by
        dsimp only [E]; ring
      rw [he]
      exact
        mul_le_mul_of_nonneg_left (jutila_product_ratio_le hsq)
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hE)
    _ = (A * E) * ∑ r ∈ S, (r : ℝ) / r.totient := by rw [Finset.mul_sum]
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hS
                  (fun r _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
              (AnalyticNumberTheory.Arithmetic.sum_squarefree_totient_ratio_le_four R))
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hE)).trans_eq
        (by ring)

/-- At a primitive zero, the finite smoothed detector on `Z < n ≤ U` inherits the lower bound
from the normalized first term, less the contour bound and the explicit geometric remainder. -/
public theorem jutila_finset_lower_at_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {R : ℕ} (S : Finset ℕ)
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) {V Z U : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z)
    (hZU : Z ≤ U) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (hβ₀ : 0 < ρ.re) (hβ₁ : ρ.re < 1) {Y c : ℝ} (hY : 1 ≤ Y) (hc : 0 < c)
    (hRight : 1 < ρ.re + c) :
    let B := 4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re)
    let f (r n : ℕ) : ℂ :=
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let A := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
    let L :=
      2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
        (2 + Real.log ((q : ℝ) * (3 + |ρ.im|)))
    let E := (Real.pi + 2 * Real.log ((1 - ρ.re + 1) / (1 - ρ.re))) / (2 * Real.pi)
    let G := Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y))
    Real.exp (-1 / Y) * (∑ r ∈ S, (r : ℝ)⁻¹) - (B * Y ^ (-ρ.re) * L * E * A) * (4 * R) -
        (A * (4 * R)) * G ≤
      ‖∑ r ∈ S,
          (∑ n ∈ Finset.Ioc Z U,
              LSeries.term (f r) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)) /
            (r : ℂ)‖ := by
  intro B f A L E G
  let a (r n : ℕ) := LSeries.term (f r) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)
  let T := ∑ r ∈ S, (∑' n, if Z < n then a r n else 0) / (r : ℂ)
  let F := ∑ r ∈ S, (∑ n ∈ Finset.Ioc Z U, a r n) / (r : ℂ)
  have ht :
    Real.exp (-1 / Y) * (∑ r ∈ S, (r : ℝ)⁻¹) - (B * Y ^ (-ρ.re) * L * E * A) * (4 * R) ≤ ‖T‖ :=
    jutila_tail_lower_at_zero hq χ hp hne S hS hV hZ ξ hξ hsmall hρ hβ₀ hβ₁ hY hc hRight
  have hf : ‖T - F‖ ≤ (A * (4 * R)) * G :=
    norm_jutila_tail_cutoff_le χ S hS hZU V ξ hβ₀ (zero_lt_one.trans_le hY)
  have htri := norm_add_le (T - F) F
  rw [sub_add_cancel] at htri
  change _ ≤ ‖F‖
  linarith only [ht, hf, htri]

/-- The finite detector averaged over the auxiliary moduli is a single Dirichlet polynomial
with the reciprocal-weight pseudocharacter combination as a coefficient factor. -/
public theorem jutila_finset_average_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (Z U V : ℕ) (ξ : ℕ → ℚ) (s : ℂ) (Y : ℝ) :
    let f (r n : ℕ) : ℂ :=
      χ n * (jutilaWeight r n : ℂ) * ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let g (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    (∑ r ∈ S,
        (∑ n ∈ Finset.Ioc Z U,
            LSeries.term (f r) s n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)) /
          (r : ℂ)) =
      ∑ n ∈ Finset.Ioc Z U, LSeries.term g s n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ) := by
  intro f g
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : n ≠ 0 := Nat.ne_of_gt (Nat.zero_le Z |>.trans_lt (Finset.mem_Ioc.mp hn).1)
  have hw :
    (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) =
      ∑ r ∈ S, (r : ℂ)⁻¹ * (jutilaWeight r n : ℂ) := by
    simp only [jutilaWeightSum_eq_sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast]
  simp only [LSeries.term_of_ne_zero hn₀, f, g, hw, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Choose a cutoff with a logarithmic margin to make the geometrically bounded remainder
smaller than a prescribed positive tolerance. -/
private theorem exp_cutoff_factor_le {Y C ε : ℝ} (hY : 0 < Y) (hC : 0 ≤ C) (hε : 0 < ε) {U : ℕ}
    (hU : Y * Real.log ((C * (Y + 1) + ε) / ε) ≤ U) :
    C * (Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y))) ≤ ε := by
  let P := C * (Y + 1) + ε
  have hY' : 0 < Y + 1 := add_pos hY zero_lt_one
  have hpos : 0 < P := add_pos_of_nonneg_of_pos (mul_nonneg hC hY'.le) hε
  have hrec : Real.exp (-1 / Y) ≤ Y / (Y + 1) := by
    rw [neg_div, Real.exp_neg]
    calc
      _ ≤ (1 / Y + 1)⁻¹ :=
        inv_anti₀ (add_pos (one_div_pos.mpr hY) zero_lt_one) (Real.add_one_le_exp _)
      _ = _ := by
        rw [show 1 / Y + 1 = (Y + 1) / Y by rw [add_div, div_self hY.ne', add_comm], inv_div]
  have hden : (Y + 1)⁻¹ ≤ 1 - Real.exp (-1 / Y) := by
    have he : (Y + 1)⁻¹ + Y / (Y + 1) = 1 := by
      rw [← one_div, ← add_div, add_comm, div_self hY'.ne']
    linarith only [hrec, he]
  have hden₀ : 0 < 1 - Real.exp (-1 / Y) := (inv_pos.mpr hY').trans_le hden
  have hexp : Real.exp (-((U : ℝ) + 1) / Y) ≤ ε / P := by
    have hu : Real.log (P / ε) ≤ ((U : ℝ) + 1) / Y := by
      apply (le_div_iff₀ hY).mpr
      exact
        (by simpa only [mul_comm (Real.log (P / ε)) Y] using hU : _ ≤ (U : ℝ)).trans
          (le_add_of_nonneg_right zero_le_one)
    rw [neg_div]
    calc
      _ ≤ Real.exp (-Real.log (P / ε)) := Real.exp_le_exp.mpr (neg_le_neg hu)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (div_pos hpos hε), inv_div]
  have hsmall : C * (Y + 1) * (ε / P) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    rw [mul_comm ε P]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hε.le
  have he : C * Real.exp (-((U : ℝ) + 1) / Y) ≤ ε * (Y + 1)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hY').mpr
    calc
      _ ≤ C * (ε / P) * (Y + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC) hY'.le
      _ = C * (Y + 1) * (ε / P) := by ring
      _ ≤ ε := hsmall
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hden₀).mpr (he.trans (mul_le_mul_of_nonneg_left hden hε.le))

/-- A single smoothing scale makes the contour error at most `δ` for every real part
`β ≥ α`, whenever the contour coefficient is at most `K`. -/
private theorem cutoff_scale_le {K δ α β : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hα : 0 < α) (hαβ : α ≤ β) :
    let Y := ((K + δ) / δ) ^ α⁻¹
    1 ≤ Y ∧ K * Y ^ (-β) ≤ δ := by
  intro Y
  let u := (K + δ) / δ
  have hu : 1 ≤ u :=
    (le_div_iff₀ hδ).mpr
      (by
        rw [one_mul]
        exact le_add_of_nonneg_left hK)
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hY : 1 ≤ Y := Real.one_le_rpow hu (inv_nonneg.mpr hα.le)
  have hy₀ := zero_lt_one.trans_le hY
  have hyα : Y ^ α = u := by
    change (u ^ α⁻¹) ^ α = u
    rw [← Real.rpow_mul hu₀.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  refine
    ⟨hY,
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg hαβ)) hK).trans
        ?_⟩
  rw [Real.rpow_neg hy₀.le, hyα, ← div_eq_mul_inv, div_le_iff₀ hu₀]
  have he : δ * u = K + δ := by
    dsimp only [u]
    rw [mul_comm δ, div_mul_cancel₀ _ hδ.ne']
  rw [he]
  exact le_add_of_nonneg_right hδ.le

/-- The primitive boundary bound before the smoothing and coefficient-mass factors.
It combines the gamma-pole integral and the imaginary-axis L-value estimate. -/
@[expose]
public noncomputable def jutilaBoundaryCost (q : ℕ) (ρ : ℂ) : ℝ :=
  (4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re)) *
    (2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
      (2 + Real.log ((q : ℝ) * (3 + |ρ.im|)))) *
    ((Real.pi + 2 * Real.log ((1 - ρ.re + 1) / (1 - ρ.re))) / (2 * Real.pi))

/-- Choose the exponential smoothing scale and upper summation cutoff from a common boundary
cost and coefficient mass bound. One quarter of the scale-one main term budgets each error. -/
@[expose]
public noncomputable def jutilaDetectorCutoffs (S : Finset ℕ) (R Z : ℕ) (A D α : ℝ) : ℝ × ℕ :=
  let C := A * (4 * (R : ℝ))
  let δ := (Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹)) / 4
  let Y := ((D * C + δ) / δ) ^ α⁻¹
  let U := max Z ⌈Y * Real.log ((C * (Y + 1) + δ) / δ)⌉₊
  (Y, U)

/-- Bound the detector scale and upper cutoff by a common bound on the ratio of
the trivial smoothed-sum estimate to the detection threshold. -/
public theorem jutilaDetectorCutoffs_le (S : Finset ℕ) (R Z : ℕ) {A D α K : ℝ} (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hα : 0 < α) (hδ : 0 < (Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹)) / 4)
    (hK : A * (4 * (R : ℝ)) / ((Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹)) / 4) ≤ K) :
    let X := (D * K + 1) ^ α⁻¹
    (jutilaDetectorCutoffs S R Z A D α).1 ≤ X ∧
      ((jutilaDetectorCutoffs S R Z A D α).2 : ℝ) ≤
        max (Z : ℝ) (X * Real.log (K * (X + 1) + 1) + 1) := by
  let C := A * (4 * (R : ℝ))
  let δ := (Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹)) / 4
  let B := C / δ
  let Y := ((D * C + δ) / δ) ^ α⁻¹
  let X := (D * K + 1) ^ α⁻¹
  have hC : 0 ≤ C := mul_nonneg hA (mul_nonneg (by norm_num only) (Nat.cast_nonneg R))
  have hB : 0 ≤ B := div_nonneg hC hδ.le
  have hrewrite (t : ℝ) : (t * C + δ) / δ = t * B + 1 := by
    rw [add_div, mul_div_assoc, div_self hδ.ne']
  have hbase (t : ℝ) (ht : 0 ≤ t) : 1 ≤ t * B + 1 := le_add_of_nonneg_left (mul_nonneg ht hB)
  have hY : 1 ≤ Y := by
    dsimp only [Y]
    rw [hrewrite]
    exact Real.one_le_rpow (hbase D hD) (inv_nonneg.mpr hα.le)
  have hYX : Y ≤ X := by
    dsimp only [Y, X]
    rw [hrewrite]
    exact
      Real.rpow_le_rpow (zero_le_one.trans (hbase D hD))
        (add_le_add (mul_le_mul_of_nonneg_left hK hD) le_rfl) (inv_nonneg.mpr hα.le)
  have harg : (Y + 1) * B + 1 ≤ K * (X + 1) + 1 := by
    rw [mul_comm K]
    exact
      add_le_add
        (mul_le_mul (add_le_add hYX le_rfl) hK hB
          (add_nonneg (zero_le_one.trans (hY.trans hYX)) zero_le_one))
        le_rfl
  have hn : 0 ≤ Y + 1 := add_nonneg (zero_le_one.trans hY) zero_le_one
  have hlog := Real.log_le_log (zero_lt_one.trans_le (hbase (Y + 1) hn)) harg
  have hlog₀ := Real.log_nonneg (hbase (Y + 1) hn)
  have hprod := mul_le_mul hYX hlog hlog₀ (zero_le_one.trans (hY.trans hYX))
  refine ⟨hYX, ?_⟩
  change ((max Z ⌈Y * Real.log ((C * (Y + 1) + δ) / δ)⌉₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max, mul_comm C, hrewrite]
  exact
    max_le_max_left _
      ((Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hY) hlog₀)).le.trans
        (add_le_add hprod le_rfl))

/-- Choose the detector scale and cutoff from an upper bound on the absolute cutoff mass.
The same cutoffs work for every admissible weight with that mass bound. -/
public theorem jutila_family_lower_of_mass {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (S : Finset ℕ)
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hS₀ : S.Nonempty) {V Z : ℕ} (hV : 1 ≤ V)
    (hZ : 1 ≤ Z) {A : ℝ} (hA : 0 ≤ A) (Ξ : Set ℂ) {D α : ℝ} (hD₀ : 0 ≤ D) (hα : 0 < α)
    (hD : ∀ ρ ∈ Ξ, jutilaBoundaryCost q ρ ≤ D) :
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaDetectorCutoffs S R Z A D α ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              ∀ (ξ : ℕ → ℚ),
                ξ 1 = 1 →
                  (∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) →
                    (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) ≤ A →
                      let g (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
                        χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
                          ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
                      ∀ χ : DirichletCharacter ℂ q,
                        χ.IsPrimitive →
                          χ ≠ 1 →
                          ∀ ρ ∈ Ξ,
                            χ.LFunction ρ = 0 →
                              α ≤ ρ.re →
                              ρ.re < 1 →
                              Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹) / 2 ≤
                                ‖∑ n ∈ Finset.Ioc Z U,
                                    LSeries.term (g χ) ρ n *
                                      (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  let C := A * (4 * (R : ℝ))
  let m := Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹)
  let δ := m / 4
  let Y := ((D * C + δ) / δ) ^ α⁻¹
  let U := max Z ⌈Y * Real.log ((C * (Y + 1) + δ) / δ)⌉₊
  have hR₀ := mul_nonneg zero_le_four (Nat.cast_nonneg (α := ℝ) R)
  have hC : 0 ≤ C := mul_nonneg hA hR₀
  have hm : 0 < m := by
    refine
      mul_pos (Real.exp_pos _) (Finset.sum_pos (fun r hmem ↦ inv_pos.mpr (Nat.cast_pos.mpr ?_)) hS₀)
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hmem)).1).1
  have hδ : 0 < δ := div_pos hm (by norm_num only)
  have hscale := cutoff_scale_le (mul_nonneg hD₀ hC) hδ hα (le_refl α)
  have hY : 1 ≤ Y := hscale.1
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hU : Z ≤ U := le_max_left _ _
  have hcut : Y * Real.log ((C * (Y + 1) + δ) / δ) ≤ (U : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hgeom := exp_cutoff_factor_le hY₀ hC hδ hcut
  refine ⟨Y, U, rfl, hY, hU, ?_⟩
  intro ξ hξ hsmall hmass g χ hp hne ρ hρΞ hρ hαρ hρ₁
  let A₀ := ∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|
  let C₀ := A₀ * (4 * (R : ℝ))
  have hC₀ : C₀ ≤ C := mul_le_mul_of_nonneg_right hmass hR₀
  have hgeom₀ : C₀ * (Real.exp (-((U : ℝ) + 1) / Y) / (1 - Real.exp (-1 / Y))) ≤ δ := by
    apply (mul_le_mul_of_nonneg_right hC₀ ?_).trans hgeom
    exact
      div_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one) hY₀.le)))
  have hc : 0 < (2 : ℝ) := by norm_num only
  have hRight : 1 < ρ.re + (2 : ℝ) := by linarith only [hαρ, hα]
  have hf :=
    jutila_finset_lower_at_zero hq χ hp hne S hS hV hZ hU ξ hξ hsmall hρ (hα.trans_le hαρ) hρ₁ hY hc
      hRight
  have havg := jutila_finset_average_eq χ S Z U V ξ ρ Y
  dsimp only at hf havg
  rw [havg] at hf
  have hcont : jutilaBoundaryCost q ρ * C₀ * Y ^ (-ρ.re) ≤ δ := by
    have hC₀' : 0 ≤ C₀ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hR₀
    refine
      (mul_le_mul_of_nonneg_right (mul_le_mul (hD ρ hρΞ) hC₀ hC₀' hD₀)
            (Real.rpow_nonneg hY₀.le _)).trans
        ?_
    exact (cutoff_scale_le (mul_nonneg hD₀ hC) hδ hα hαρ).2
  have hmain : m ≤ Real.exp (-1 / Y) * (∑ r ∈ S, (r : ℝ)⁻¹) := by
    apply
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (Finset.sum_nonneg fun r _ ↦ inv_nonneg.mpr (Nat.cast_nonneg r))
    exact (le_div_iff₀ hY₀).mpr (by linarith only [hY])
  have heq :
    jutilaBoundaryCost q ρ * C₀ * Y ^ (-ρ.re) =
      (4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re)) * Y ^ (-ρ.re) *
        (2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
          (2 + Real.log ((q : ℝ) * (3 + |ρ.im|)))) *
        ((Real.pi + 2 * Real.log ((1 - ρ.re + 1) / (1 - ρ.re))) / (2 * Real.pi)) *
        A₀ *
        (4 * R) := by
    dsimp only [jutilaBoundaryCost, C₀]; ring
  rw [heq] at hcont
  change m / 2 ≤ _
  dsimp only [δ] at hcont hgeom₀
  refine le_trans ?_ hf
  dsimp only [C₀, A₀] at hgeom₀ hcont
  linarith only [hmain, hcont, hgeom₀]

/-- Choose one smoothing scale and one upper cutoff for all primitive nonprincipal characters
of the same modulus. The contour bound is uniform in the character as well as the zero. -/
public theorem jutila_uniform_family_lower {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (S : Finset ℕ)
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hS₀ : S.Nonempty) {V Z : ℕ} (hV : 1 ≤ V)
    (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) (Ξ : Set ℂ)
    {D α : ℝ} (hD₀ : 0 ≤ D) (hα : 0 < α) (hD : ∀ ρ ∈ Ξ, jutilaBoundaryCost q ρ ≤ D) :
    let g (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
          ∀ χ : DirichletCharacter ℂ q,
            χ.IsPrimitive →
              χ ≠ 1 →
              ∀ ρ ∈ Ξ,
                χ.LFunction ρ = 0 →
                  α ≤ ρ.re →
                  ρ.re < 1 →
                  Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹) / 2 ≤
                    ‖∑ n ∈ Finset.Ioc Z U,
                        LSeries.term (g χ) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  intro g
  obtain ⟨Y, U, _, hY, hU, hdet⟩ :=
    jutila_family_lower_of_mass hq S hS hS₀ hV hZ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) Ξ hD₀
      hα hD
  exact ⟨Y, U, hY, hU, hdet ξ hξ hsmall le_rfl⟩

/-- On a family with a uniform primitive boundary coefficient and a positive lower real part,
choose one smoothing scale and one upper cutoff for every zero. The finite detector retains
at least half the reciprocal main-term mass at scale one. -/
public theorem jutila_uniform_finset_lower {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {R : ℕ} (S : Finset ℕ)
    (hS : S ⊆ (Finset.Icc 1 R).filter Squarefree) (hS₀ : S.Nonempty) {V Z : ℕ} (hV : 1 ≤ V)
    (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) (Ξ : Set ℂ)
    {D α : ℝ} (hD₀ : 0 ≤ D) (hα : 0 < α) (hD : ∀ ρ ∈ Ξ, jutilaBoundaryCost q ρ ≤ D) :
    let g (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
          ∀ ρ ∈ Ξ,
            χ.LFunction ρ = 0 →
              α ≤ ρ.re →
              ρ.re < 1 →
              Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹) / 2 ≤
                ‖∑ n ∈ Finset.Ioc Z U,
                    LSeries.term g ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  obtain ⟨Y, U, hY, hU, hdet⟩ :=
    jutila_uniform_family_lower hq S hS hS₀ hV hZ ξ hξ hsmall Ξ hD₀ hα hD
  exact ⟨Y, U, hY, hU, hdet χ hp hne⟩

/-- Uniform cutoff-mass bounds give common detector cutoffs for coprime auxiliary moduli. -/
public theorem jutila_coprime_lower_of_mass {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) {A : ℝ} (hA : 0 ≤ A) (Ξ : Set ℂ) {D α : ℝ} (hD₀ : 0 ≤ D)
    (hα : 0 < α) (hD : ∀ ρ ∈ Ξ, jutilaBoundaryCost q ρ ≤ D) :
    let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaDetectorCutoffs S R Z A D α ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              ∀ (ξ : ℕ → ℚ),
                ξ 1 = 1 →
                  (∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) →
                    (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) ≤ A →
                      let g (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
                        χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
                          ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
                      ∀ χ : DirichletCharacter ℂ q,
                        χ.IsPrimitive →
                          χ ≠ 1 →
                          ∀ ρ ∈ Ξ,
                            χ.LFunction ρ = 0 →
                              α ≤ ρ.re →
                              ρ.re < 1 →
                              Real.exp (-1) *
                                    ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) /
                                  2 ≤
                                ‖∑ n ∈ Finset.Ioc Z U,
                                    LSeries.term (g χ) ρ n *
                                      (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  intro S
  have hS : S ⊆ (Finset.Icc 1 R).filter Squarefree := by
    intro r hr
    obtain ⟨hupper, hpos, hsq, _⟩ := Finset.mem_filter.mp hr
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hupper)⟩, hsq⟩
  have hS₀ : S.Nonempty :=
    ⟨1,
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hR), Nat.zero_lt_one, squarefree_one,
          Nat.coprime_one_left q⟩⟩
  have hmass : (Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2) ≤ ∑ r ∈ S, (r : ℝ)⁻¹ := by
    simpa only [S, one_div] using
      Arithmetic.totient_log_le_squarefree_coprime_recip_sum R q (Nat.zero_lt_one.trans hq) hR
  obtain ⟨Y, U, hscaleEq, hY, hU, hdet⟩ :=
    jutila_family_lower_of_mass hq S hS hS₀ hV hZ hA Ξ hD₀ hα hD
  exact
    ⟨Y, U, hscaleEq, hY, hU, fun ξ hξ hsmall hξA χ hp hne ρ hρ hzero hαρ hρ₁ ↦
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le)
            (by norm_num only)).trans
        (hdet ξ hξ hsmall hξA χ hp hne ρ hρ hzero hαρ hρ₁)⟩

/-- For coprime squarefree auxiliary moduli, the common finite detector lower bound holds for
every primitive nonprincipal character of the given modulus. -/
public theorem jutila_coprime_family_lower {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) (Ξ : Set ℂ)
    {D α : ℝ} (hD₀ : 0 ≤ D) (hα : 0 < α) (hD : ∀ ρ ∈ Ξ, jutilaBoundaryCost q ρ ≤ D) :
    let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
    let g (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
          ∀ χ : DirichletCharacter ℂ q,
            χ.IsPrimitive →
              χ ≠ 1 →
              ∀ ρ ∈ Ξ,
                χ.LFunction ρ = 0 →
                  α ≤ ρ.re →
                  ρ.re < 1 →
                  Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2 ≤
                    ‖∑ n ∈ Finset.Ioc Z U,
                        LSeries.term (g χ) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  intro S g
  obtain ⟨Y, U, _, hY, hU, hdet⟩ :=
    jutila_coprime_lower_of_mass hq hR hV hZ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) Ξ hD₀ hα hD
  exact ⟨Y, U, hY, hU, hdet ξ hξ hsmall le_rfl⟩

/-- For squarefree auxiliary moduli coprime to the conductor, the reciprocal-mass estimate
turns the uniform finite detector lower bound into a totient factor times a logarithm. -/
public theorem jutila_coprime_finset_lower {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {R : ℕ} (hR : 1 ≤ R) {V Z : ℕ}
    (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) (Ξ : Set ℂ)
    {D α : ℝ} (hD₀ : 0 ≤ D) (hα : 0 < α) (hD : ∀ ρ ∈ Ξ, jutilaBoundaryCost q ρ ≤ D) :
    let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
    let g (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
          ∀ ρ ∈ Ξ,
            χ.LFunction ρ = 0 →
              α ≤ ρ.re →
              ρ.re < 1 →
              Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2 ≤
                ‖∑ n ∈ Finset.Ioc Z U,
                    LSeries.term g ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  obtain ⟨Y, U, hY, hU, hdet⟩ := jutila_coprime_family_lower hq hR hV hZ ξ hξ hsmall Ξ hD₀ hα hD
  exact ⟨Y, U, hY, hU, hdet χ hp hne⟩

/-- A uniform contour coefficient for zeros with real part at least `α`, distance at least
`δ` from real part one, and ordinate of absolute value at most `T`. -/
@[expose]
public noncomputable def jutilaBoxCost (q : ℕ) (α δ T : ℝ) : ℝ :=
  (4 / α + 24) *
    (2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + T) *
      (2 + Real.log ((q : ℝ) * (3 + T)))) *
    ((Real.pi + 2 * Real.log ((δ + 1) / δ)) / (2 * Real.pi))

/-- Replace the zero-dependent factors by the parameters of a closed box. Convexity of real
gamma bounds its two factors by endpoint values, and the pole contribution retains its logarithm. -/
public theorem jutilaBoundaryCost_le_box {q : ℕ} (hq : 1 < q) {ρ : ℂ} {α δ T : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (hρ : α ≤ ρ.re) (hgap : δ ≤ 1 - ρ.re) (hT : |ρ.im| ≤ T) :
    jutilaBoundaryCost q ρ ≤ jutilaBoxCost q α δ T := by
  have hβ : 0 < ρ.re := hα.trans_le hρ
  have hdist : 0 < 1 - ρ.re := hδ.trans_le hgap
  have h₁ : Real.Gamma (2 - ρ.re) ≤ 1 := by
    have h :=
      Real.convexOn_Gamma.le_max_of_mem_Icc
        (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr zero_lt_one)
        (show (2 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by norm_num only))
        (show 2 - ρ.re ∈ Set.Icc (1 : ℝ) 2 from ⟨by linarith only [hdist], by linarith only [hβ]⟩)
    simpa only [Real.Gamma_one, Real.Gamma_two, max_self] using h
  have h₄ : Real.Gamma (4 - ρ.re) ≤ 6 := by
    have h :=
      Real.convexOn_Gamma.le_max_of_mem_Icc
        (show (3 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by norm_num only))
        (show (4 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by norm_num only))
        (show 4 - ρ.re ∈ Set.Icc (3 : ℝ) 4 from ⟨by linarith only [hdist], by linarith only [hβ]⟩)
    have h3 : Real.Gamma 3 = 2 := by
      convert Real.Gamma_nat_eq_factorial 2 using 1 <;>
        norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat]
    have h4 : Real.Gamma 4 = 6 := by
      convert Real.Gamma_nat_eq_factorial 3 using 1 <;>
        norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat]
    rw [h3, h4, max_eq_right (by norm_num only : (2 : ℝ) ≤ 6)] at h
    exact h
  have hB : 4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re) ≤ 4 / α + 24 := by
    have hx : 4 * Real.Gamma (2 - ρ.re) / ρ.re ≤ 4 / α := by
      calc
        _ ≤ (4 * 1) / ρ.re :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num only)) hβ.le
        _ ≤ _ := by
          rw [mul_one]; exact div_le_div_of_nonneg_left (by norm_num only) hα hρ
    linarith only [hx, h₄]
  have hB₀ : 0 ≤ 4 * Real.Gamma (2 - ρ.re) / ρ.re + 4 * Real.Gamma (4 - ρ.re) :=
    add_nonneg
      (div_nonneg
        (mul_nonneg (by norm_num only) (Real.Gamma_pos_of_pos (by linarith only [hdist])).le) hβ.le)
      (mul_nonneg (by norm_num only) (Real.Gamma_pos_of_pos (by linarith only [hdist])).le)
  have hC : 0 ≤ DirichletL.boundaryGammaConstant := by
    unfold DirichletL.boundaryGammaConstant
    exact
      mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        (add_nonneg
          (div_nonneg (Real.Gamma_pos_of_pos (by norm_num only)).le
            (Real.Gamma_pos_of_pos zero_lt_one).le)
          (div_nonneg (Real.Gamma_pos_of_pos zero_lt_one).le
            (Real.Gamma_pos_of_pos (by norm_num only)).le))
  have hQ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.le_of_lt hq)
  have hQ₀ := zero_lt_one.trans_le hQ
  have hqlog : (1 : ℝ) ≤ q * (3 + |ρ.im|) :=
    one_le_mul_of_one_le_of_one_le hQ (by linarith only [abs_nonneg ρ.im])
  have hL :=
    Real.log_le_log (zero_lt_one.trans_le hqlog)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) hQ₀.le)
  have hL₀ : 0 ≤ 2 + Real.log ((q : ℝ) * (3 + |ρ.im|)) :=
    add_nonneg (by norm_num only) (Real.log_nonneg hqlog)
  have hP : 0 ≤ 2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) :=
    mul_nonneg (by norm_num only) (mul_nonneg (Real.rpow_nonneg hQ₀.le _) hC)
  have hLn :
    0 ≤
      2 * ((q : ℝ) ^ (1 / 2 : ℝ) * DirichletL.boundaryGammaConstant) * (1 + |ρ.im|) *
        (2 + Real.log ((q : ℝ) * (3 + |ρ.im|))) :=
    mul_nonneg (mul_nonneg hP (add_nonneg zero_le_one (abs_nonneg _))) hL₀
  have hL' :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) hP) (add_le_add le_rfl hL) hL₀
      (mul_nonneg hP (add_nonneg zero_le_one ((abs_nonneg _).trans hT)))
  have hE : (1 - ρ.re + 1) / (1 - ρ.re) ≤ (δ + 1) / δ := by
    rw [add_div, add_div, div_self hdist.ne', div_self hδ.ne']
    exact add_le_add le_rfl (one_div_le_one_div_of_le hδ hgap)
  have hE₁ : 1 ≤ (1 - ρ.re + 1) / (1 - ρ.re) := (le_div_iff₀ hdist).mpr (by linarith only)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hE₁) hE
  have hEn : 0 ≤ (Real.pi + 2 * Real.log ((1 - ρ.re + 1) / (1 - ρ.re))) / (2 * Real.pi) :=
    div_nonneg (by linarith only [Real.pi_pos, Real.log_nonneg hE₁])
      (mul_nonneg zero_le_two Real.pi_pos.le)
  unfold jutilaBoundaryCost jutilaBoxCost
  exact
    mul_le_mul (mul_le_mul hB hL' hLn (hB₀.trans hB))
      (div_le_div_of_nonneg_right (by linarith only [hlog]) (mul_nonneg zero_le_two Real.pi_pos.le))
      hEn (mul_nonneg (hB₀.trans hB) (hLn.trans hL'))

/-- Specialize the detector cutoffs to a height box with a common real-part lower bound
and gap from one, using the squarefree auxiliary moduli coprime to the conductor. -/
@[expose]
public noncomputable def jutilaBoxCutoffs (q R Z : ℕ) (A α δ T : ℝ) : ℝ × ℕ :=
  let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
  jutilaDetectorCutoffs S R Z A (max 0 (jutilaBoxCost q α δ T)) α

/-- Bound the two cutoffs in the zero box once the ratio of the trivial smoothed-sum
estimate to the threshold is at most `K`. -/
public theorem jutilaBoxCutoffs_le (q R Z : ℕ) {A α δ T K : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (hR : 1 ≤ R)
    (hK :
      let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
      A * (4 * (R : ℝ)) / ((Real.exp (-1) * (∑ r ∈ S, (r : ℝ)⁻¹)) / 4) ≤ K) :
    let X := (max 0 (jutilaBoxCost q α δ T) * K + 1) ^ α⁻¹
    (jutilaBoxCutoffs q R Z A α δ T).1 ≤ X ∧
      ((jutilaBoxCutoffs q R Z A α δ T).2 : ℝ) ≤
        max (Z : ℝ) (X * Real.log (K * (X + 1) + 1) + 1) := by
  let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
  have hS : 1 ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hR), Nat.zero_lt_one, squarefree_one,
        Nat.coprime_one_left q⟩
  have hmass : 0 < ∑ r ∈ S, (r : ℝ)⁻¹ :=
    Finset.sum_pos (fun r hr ↦ inv_pos.mpr (Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2.1)) ⟨1, hS⟩
  exact
    jutilaDetectorCutoffs_le S R Z hA (le_max_left _ _) hα
      (div_pos (mul_pos (Real.exp_pos _) hmass) (by norm_num only)) hK

/-- Substitute the totient-weighted logarithmic lower bound for the reciprocal mass
of the squarefree auxiliary set. Both cutoff bounds then involve only the box parameters. -/
public theorem jutilaBoxCutoffs_le_totient (q R Z : ℕ) {A α δ T : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hα : 0 < α) :
    let m := (Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)
    let K := A * (4 * (R : ℝ)) / (Real.exp (-1) * m / 4)
    let X := (max 0 (jutilaBoxCost q α δ T) * K + 1) ^ α⁻¹
    (jutilaBoxCutoffs q R Z A α δ T).1 ≤ X ∧
      ((jutilaBoxCutoffs q R Z A α δ T).2 : ℝ) ≤
        max (Z : ℝ) (X * Real.log (K * (X + 1) + 1) + 1) := by
  let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
  let m := (Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)
  have hmass : m ≤ ∑ r ∈ S, (r : ℝ)⁻¹ := by
    simpa only [S, m, one_div] using
      Arithmetic.totient_log_le_squarefree_coprime_recip_sum R q hq hR
  have hlog := Real.log_pos (Nat.one_lt_cast.mpr (Nat.lt_succ_of_le hR) : (1 : ℝ) < ↑(R + 1 : ℕ))
  have hm : 0 < m :=
    mul_pos (div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_pos.mpr hq))
      (div_pos hlog (by norm_num only))
  apply jutilaBoxCutoffs_le q R Z hA hα hR
  exact
    div_le_div_of_nonneg_left (mul_nonneg hA (mul_nonneg (by norm_num only) (Nat.cast_nonneg R)))
      (div_pos (mul_pos (Real.exp_pos _) hm) (by norm_num only))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le)
        (by norm_num only))

/-- One detector scale and cutoff work throughout the zero box for all weights with a
common absolute mass bound. -/
public theorem jutila_box_lower_of_mass {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) {A : ℝ} (hA : 0 ≤ A) {α δ T : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        (Y, U) = jutilaBoxCutoffs q R Z A α δ T ∧
          1 ≤ Y ∧
            Z ≤ U ∧
              ∀ (ξ : ℕ → ℚ),
                ξ 1 = 1 →
                  (∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) →
                    (∑ k ∈ Finset.Ioc 0 V, |(ξ k : ℝ)|) ≤ A →
                      let g (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
                        χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
                          ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
                      ∀ χ : DirichletCharacter ℂ q,
                        χ.IsPrimitive →
                          χ ≠ 1 →
                          ∀ ρ : ℂ,
                            χ.LFunction ρ = 0 →
                              α ≤ ρ.re →
                              δ ≤ 1 - ρ.re →
                              |ρ.im| ≤ T →
                              Real.exp (-1) *
                                    ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) /
                                  2 ≤
                                ‖∑ n ∈ Finset.Ioc Z U,
                                    LSeries.term (g χ) ρ n *
                                      (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  intro S
  let Ξ := {ρ : ℂ | α ≤ ρ.re ∧ δ ≤ 1 - ρ.re ∧ |ρ.im| ≤ T}
  let D := max 0 (jutilaBoxCost q α δ T)
  have hD (ρ : ℂ) (hρ : ρ ∈ Ξ) : jutilaBoundaryCost q ρ ≤ D :=
    (jutilaBoundaryCost_le_box hq hα hδ hρ.1 hρ.2.1 hρ.2.2).trans (le_max_right _ _)
  obtain ⟨Y, U, hscaleEq, hY, hU, hdet⟩ :=
    jutila_coprime_lower_of_mass hq hR hV hZ hA Ξ (le_max_left _ _) hα hD
  refine ⟨Y, U, hscaleEq, hY, hU, fun ξ hξ hsmall hξA χ hp hne ρ hz hr hg ht ↦ ?_⟩
  exact hdet ξ hξ hsmall hξA χ hp hne ρ ⟨hr, hg, ht⟩ hz hr (by linarith only [hδ, hg])

/-- The explicit box bound gives a single finite detector scale and cutoff for every primitive
nonprincipal character of one modulus and every zero in the box. -/
public theorem jutila_box_family_lower {q : ℕ} [NeZero q] (hq : 1 < q) {R : ℕ} (hR : 1 ≤ R)
    {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {α δ T : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) :
    let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
    let g (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
          ∀ χ : DirichletCharacter ℂ q,
            χ.IsPrimitive →
              χ ≠ 1 →
              ∀ ρ : ℂ,
                χ.LFunction ρ = 0 →
                  α ≤ ρ.re →
                  δ ≤ 1 - ρ.re →
                  |ρ.im| ≤ T →
                  Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2 ≤
                    ‖∑ n ∈ Finset.Ioc Z U,
                        LSeries.term (g χ) ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  intro S g
  obtain ⟨Y, U, _, hY, hU, hdet⟩ :=
    jutila_box_lower_of_mass hq hR hV hZ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hα hδ (T := T)
  exact ⟨Y, U, hY, hU, hdet ξ hξ hsmall le_rfl⟩

/-- Use one finite Jutila detector for all zeros in the specified box. The explicit gamma,
height, and gap bound supplies the common coefficient for choosing both cutoffs. -/
public theorem jutila_box_finset_lower {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {R : ℕ} (hR : 1 ≤ R) {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z)
    (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {α δ T : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) :
    let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
    let g (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
          ∀ ρ : ℂ,
            χ.LFunction ρ = 0 →
              α ≤ ρ.re →
              δ ≤ 1 - ρ.re →
              |ρ.im| ≤ T →
              Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2 ≤
                ‖∑ n ∈ Finset.Ioc Z U,
                    LSeries.term g ρ n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ := by
  obtain ⟨Y, U, hY, hU, hdet⟩ := jutila_box_family_lower hq hR hV hZ ξ hξ hsmall hα hδ
  exact ⟨Y, U, hY, hU, hdet χ hp hne⟩

/-- For any finite indexed collection of primitive-character zeros in the box, their number
times the square of the detection threshold is at most the detector's discrete second moment.
The cutoffs are independent of the finite collection. -/
public theorem jutila_box_count_le_moment {q : ℕ} [NeZero q] (hq : 1 < q) {ι : Type*} {R : ℕ}
    (hR : 1 ≤ R) {V Z : ℕ} (hV : 1 ≤ V) (hZ : 1 ≤ Z) (ξ : ℕ → ℚ) (hξ : ξ 1 = 1)
    (hsmall : ∀ n : ℕ, 1 < n → n ≤ Z → ∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k = 0) {α δ T : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) :
    let S := (Finset.range (R + 1)).filter (fun r ↦ 0 < r ∧ Squarefree r ∧ Nat.Coprime r q)
    let g (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
      χ n * (jutilaWeightSum S (fun r ↦ (r : ℚ)⁻¹) n : ℂ) *
        ((∑ k ∈ n.divisors ∩ Finset.Ioc 0 V, ξ k : ℚ) : ℂ)
    let m := Real.exp (-1) * ((Nat.totient q : ℝ) / q * (Real.log ((R + 1 : ℕ) : ℝ) / 2)) / 2
    ∃ Y : ℝ,
      ∃ U : ℕ,
        1 ≤ Y ∧
          Z ≤ U ∧
          ∀ (F : Finset ι) (χ : ι → DirichletCharacter ℂ q) (ρ : ι → ℂ),
            (∀ i ∈ F,
                (χ i).IsPrimitive ∧
                  χ i ≠ 1 ∧
                  (χ i).LFunction (ρ i) = 0 ∧ α ≤ (ρ i).re ∧ δ ≤ 1 - (ρ i).re ∧ |(ρ i).im| ≤ T) →
              (F.card : ℝ) * m ^ 2 ≤
                ∑ i ∈ F,
                  ‖∑ n ∈ Finset.Ioc Z U,
                        LSeries.term (g (χ i)) (ρ i) n *
                          (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ)‖ ^
                    2 := by
  intro S g m
  obtain ⟨Y, U, hY, hU, hdet⟩ := jutila_box_family_lower hq hR hV hZ ξ hξ hsmall hα hδ
  refine ⟨Y, U, hY, hU, ?_⟩
  intro F χ ρ hF
  have hm : 0 ≤ m := by
    dsimp only [m]
    have hlog : 0 ≤ Real.log ((R + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.le_add_left 1 R))
    exact
      div_nonneg
        (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (div_nonneg hlog (by norm_num only))))
        (by norm_num only)
  calc
    (F.card : ℝ) * m ^ 2 = ∑ i ∈ F, m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hp, hne, hz, hr, hg, ht⟩ := hF i hi
      exact pow_le_pow_left₀ hm (hdet (χ i) hp hne (ρ i) hz hr hg ht) 2

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
