/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.JutilaPseudocharacters
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PseudoPrime.Analysis.InverseMellin
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.MobiusDetection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import PseudoPrime.AnalyticNumberTheory.Arithmetic.GrahamSieveWeights

/-! # Dirichlet series and Mellin inversion for Jutila's pseudocharacters -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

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
integral on any left line with positive translated real part and real part above
minus one. The bounded mollifier and the removable gamma pole justify the shift. -/
public theorem jutila_mollifier_shifted_line {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {r : ℕ} (hr : Squarefree r) (V : ℕ) (ξ : ℕ → ℚ)
    {ρ : ℂ} (hρ : χ.LFunction ρ = 0) {Y c d : ℝ} (hY : 1 ≤ Y) (hc : 0 < c) (hd : -1 < d)
    (hd₀ : d < 0) (hRight : 1 < ρ.re + c) (hLeft : 0 < ρ.re + d) :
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
    exact hLeft.le.trans (add_le_add le_rfl hz.1)
  obtain ⟨B, hB, hb⟩ := cgl_regular_product_strip_bound hq χ hne P hP hY hρ hd hLeft hM hBound
  exact cgl_product_shift_of_bound χ hne P hP (zero_lt_one.trans_le hY) hc hd hd₀ hρ hB hb

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
