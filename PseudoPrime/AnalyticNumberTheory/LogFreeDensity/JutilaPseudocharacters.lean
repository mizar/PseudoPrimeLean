/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Intervals

/-! # Finite Jutila pseudocharacter identities -/

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- The local Jutila pseudocharacter is (1-p) on multiples of (p), and one elsewhere. -/
private def pseudoWeight (S : Finset ℕ) (n : ℕ) : ℚ :=
  ∏ p ∈ S, if p ∣ n then 1 - (p : ℚ) else 1

/-- The pseudocharacter factor when the prime divides the argument, with value one
outside its support. -/
private def localValue (S : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ S then 1 - (p : ℚ) else 1

/-- The nonconstant divisor coefficient in the product of two local pseudocharacter factors. -/
private def corrCoeff (S T : Finset ℕ) (p : ℕ) : ℚ :=
  localValue S p * localValue T p - 1

/-- Extend both prime supports to their union and multiply the corresponding local factors. -/
private theorem pseudo_mul_eq_prod (S T : Finset ℕ) (n : ℕ) :
    pseudoWeight S n * pseudoWeight T n =
      ∏ p ∈ S ∪ T, (1 + if p ∣ n then corrCoeff S T p else 0) := by
  have hprod (U : Finset ℕ) (hU : U ⊆ S ∪ T) :
    pseudoWeight U n = ∏ p ∈ S ∪ T, if p ∣ n then localValue U p else 1 := by
    unfold pseudoWeight
    rw [←
      Finset.prod_subset hU
        (by
          intro p _ hp
          simp only [localValue, ite_eq_right hp, ite_self])]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [localValue, ite_eq_left hp]
  rw [hprod S Finset.subset_union_left, hprod T Finset.subset_union_right, ←
    Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p ∣ n
  · simp only [ite_eq_left hp, corrCoeff]
    ring
  · simp only [ite_eq_right hp, mul_one, add_zero]

/-- Expand the local product over subsets, keeping the divisibility test for each prime. -/
private theorem corr_expand (S T : Finset ℕ) (n : ℕ) :
    pseudoWeight S n * pseudoWeight T n =
      ∑ U ∈ (S ∪ T).powerset, ∏ p ∈ U, if p ∣ n then corrCoeff S T p else 0 := by
  rw [pseudo_mul_eq_prod, Finset.prod_one_add]

/-- A common prime contributes the diagonal factor given by its totient. -/
private theorem corr_factor_self {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hpos : 0 < p) :
    1 + corrCoeff S S p / (p : ℚ) = p - 1 := by
  have hpn : (p : ℚ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  simp only [corrCoeff, localValue, ite_eq_left hp]
  apply mul_right_cancel₀ hpn
  rw [add_mul, div_mul_cancel₀ _ hpn]
  ring

/-- A prime belonging to only one support makes the weighted local factor vanish. -/
private theorem corr_factor_off {S T : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hp' : p ∉ T) (hpos : 0 < p) :
    1 + corrCoeff S T p / (p : ℚ) = 0 := by
  have hpn : (p : ℚ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  simp only [corrCoeff, localValue, ite_eq_left hp, ite_eq_right hp', mul_one, sub_sub_cancel_left,
    neg_div, div_self hpn, add_neg_cancel]

/-- After dividing the local coefficients by their primes, the divisor expansion is diagonal. -/
private theorem corr_weighted_sum (S T : Finset ℕ) (hpos : ∀ p ∈ S ∪ T, 0 < p) :
    (∑ U ∈ (S ∪ T).powerset, ∏ p ∈ U, corrCoeff S T p / (p : ℚ)) =
      if S = T then ∏ p ∈ S, ((p : ℚ) - 1) else 0 := by
  rw [← Finset.prod_one_add]
  by_cases he : S = T
  · subst T
    simp only [Finset.union_self] at hpos ⊢
    exact Finset.prod_congr rfl (fun p hp ↦ corr_factor_self hp (hpos p hp))
  · rw [ite_eq_right he]
    by_cases hst : S ⊆ T
    · obtain ⟨p, hp, hpn⟩ :=
        Finset.not_subset.mp (show ¬T ⊆ S from fun hts ↦ he (Finset.Subset.antisymm hst hts))
      have hmem := Finset.mem_union_right S hp
      apply Finset.prod_eq_zero hmem
      simp only [corrCoeff, mul_comm (localValue S p)] at *
      exact corr_factor_off hp hpn (hpos p hmem)
    · obtain ⟨p, hp, hpn⟩ := Finset.not_subset.mp hst
      have hmem := Finset.mem_union_left T hp
      exact Finset.prod_eq_zero hmem (corr_factor_off hp hpn (hpos p hmem))

/-- For a finite set of distinct primes, its product divides a positive integer exactly
when every prime in the set divides that integer. -/
private theorem prime_prod_dvd_iff {U : Finset ℕ} {n : ℕ} (hU : ∀ p ∈ U, p.Prime) (hn : n ≠ 0) :
    (∏ p ∈ U, p) ∣ n ↔ ∀ p ∈ U, p ∣ n := by
  have hu := Nat.primeFactors_prod hU
  have h := Nat.prod_primeFactors_dvd_iff (n := ∏ p ∈ U, p) hn
  rw [hu] at h
  refine h.trans ⟨fun hs p hp ↦ Nat.dvd_of_mem_primeFactors (hs hp), ?_⟩
  exact fun hs p hp ↦ (hU p hp).mem_primeFactors (hs p hp) hn

/-- A product of local coefficients vanishes unless the product of the distinct
primes divides the argument. -/
private theorem corr_prod_dvd (S T U : Finset ℕ) (n : ℕ) (hn : n ≠ 0) (hp : ∀ p ∈ U, p.Prime) :
    (∏ p ∈ U, if p ∣ n then corrCoeff S T p else 0) =
      if (∏ p ∈ U, p) ∣ n then ∏ p ∈ U, corrCoeff S T p else 0 := by
  simp only [prime_prod_dvd_iff hp hn]
  by_cases he : ∀ p ∈ U, p ∣ n
  · rw [ite_eq_left he]
    exact Finset.prod_congr rfl (fun p hp ↦ ite_eq_left (he p hp))
  · rw [ite_eq_right he]
    obtain ⟨p, hp, hpn⟩ :=
      (show ∃ p, p ∈ U ∧ ¬p ∣ n from by simpa only [not_forall, not_imp, ← exists_prop] using he)
    exact Finset.prod_eq_zero hp (ite_eq_right hpn)

/-- Expand the finite correlation by divisor indicators, then sum each indicator
using the exact count of positive multiples in the prefix. -/
private theorem corr_prefix_eq (S T : Finset ℕ) (hprime : ∀ p ∈ S ∪ T, p.Prime) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, pseudoWeight S n * pseudoWeight T n) =
      ∑ U ∈ (S ∪ T).powerset, ((N / ∏ p ∈ U, p : ℕ) : ℚ) * ∏ p ∈ U, corrCoeff S T p := by
  simp only [corr_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  have hp (p : ℕ) (hp : p ∈ U) : p.Prime := hprime p (Finset.mem_powerset.mp hU hp)
  have hper (n : ℕ) (hn : n ∈ Finset.Ioc 0 N) :=
    corr_prod_dvd S T U n (Finset.mem_Ioc.mp hn).1.ne' hp
  rw [Finset.sum_congr rfl hper, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

/-- The error in replacing a prefix count of positive multiples by its mean is at most one. -/
private theorem rat_count_error (N d : ℕ) (hd : 0 < d) : |((N / d : ℕ) : ℚ) - (N : ℚ) / d| ≤ 1 := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have he : ((N / d : ℕ) : ℚ) * d + (N % d : ℕ) = (N : ℚ) := by
    exact_mod_cast (by rw [Nat.mul_comm (N / d), Nat.div_add_mod] : N / d * d + N % d = N)
  have hf : ((N / d : ℕ) : ℚ) - (N : ℚ) / d = -((N % d : ℕ) : ℚ) / d := by
    apply mul_right_cancel₀ hd'.ne'
    rw [sub_mul, div_mul_cancel₀ _ hd'.ne', div_mul_cancel₀ _ hd'.ne']
    linarith only [he]
  rw [hf, neg_div, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd'.le)]
  exact (div_le_one hd').mpr (Nat.cast_le.mpr (Nat.mod_lt N hd).le)

/-- The exact mean of the prefix correlation is diagonal in the prime sets.
The error is bounded by the absolute sum of the coefficients in the divisor expansion. -/
private theorem pseudo_correlation_error (S T : Finset ℕ) (hprime : ∀ p ∈ S ∪ T, p.Prime) (N : ℕ) :
    |(∑ n ∈ Finset.Ioc 0 N, pseudoWeight S n * pseudoWeight T n) -
          N * (if S = T then ∏ p ∈ S, ((p : ℚ) - 1) else 0)| ≤
      ∑ U ∈ (S ∪ T).powerset, |∏ p ∈ U, corrCoeff S T p| := by
  rw [corr_prefix_eq S T hprime N, ← corr_weighted_sum S T (fun p hp ↦ (hprime p hp).pos),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U hU ↦ ?_)
  have hp (p : ℕ) (hp : p ∈ U) : p.Prime := hprime p (Finset.mem_powerset.mp hU hp)
  have hUpos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp' ↦ (hp p hp').pos
  rw [Finset.prod_div_distrib, ← Nat.cast_prod]
  have he :
    ((N / ∏ p ∈ U, p : ℕ) : ℚ) * (∏ p ∈ U, corrCoeff S T p) -
        (N : ℚ) * ((∏ p ∈ U, corrCoeff S T p) / ((∏ p ∈ U, p : ℕ) : ℚ)) =
      (((N / ∏ p ∈ U, p : ℕ) : ℚ) - (N : ℚ) / ((∏ p ∈ U, p : ℕ) : ℚ)) *
        (∏ p ∈ U, corrCoeff S T p) := by
    ring
  rw [he, abs_mul]
  exact (mul_le_mul_of_nonneg_right (rat_count_error N _ hUpos) (abs_nonneg _)).trans_eq (one_mul _)

/-- The absolute coefficient mass is at most the product of (p+1) for both supports.
For a shared prime the coefficient contributes at most ((p+1)^2). -/
private theorem corr_coeff_sum_le (S T : Finset ℕ) (hprime : ∀ p ∈ S ∪ T, p.Prime) :
    (∑ U ∈ (S ∪ T).powerset, |∏ p ∈ U, corrCoeff S T p|) ≤
      (∏ p ∈ S, ((p : ℚ) + 1)) * ∏ p ∈ T, ((p : ℚ) + 1) := by
  simp only [Finset.abs_prod]
  rw [← Finset.prod_one_add]
  have he (U : Finset ℕ) (hU : U ⊆ S ∪ T) :
    (∏ p ∈ U, ((p : ℚ) + 1)) = ∏ p ∈ S ∪ T, if p ∈ U then (p : ℚ) + 1 else 1 := by
    rw [← Finset.prod_subset hU (fun _ _ h ↦ ite_eq_right h)]
    exact Finset.prod_congr rfl (fun _ hp ↦ (ite_eq_left hp).symm)
  rw [he S Finset.subset_union_left, he T Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ ↦ by linarith only [abs_nonneg (corrCoeff S T p)]) ?_
  intro p hp
  have hp' : (2 : ℚ) ≤ p := Nat.cast_le.mpr (hprime p hp).two_le
  by_cases hS : p ∈ S <;> by_cases hT : p ∈ T
  · simp only [corrCoeff, localValue, ite_eq_left hS, ite_eq_left hT]
    have hval : 0 ≤ (1 - (p : ℚ)) * (1 - p) - 1 := by nlinarith only [hp', sq_nonneg ((p : ℚ) - 2)]
    rw [abs_of_nonneg hval]
    linarith only [hp']
  · simp only [corrCoeff, localValue, ite_eq_left hS, ite_eq_right hT, mul_one, sub_sub_cancel_left,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) p), add_comm, le_refl]
  · simp only [corrCoeff, localValue, ite_eq_right hS, ite_eq_left hT, one_mul, sub_sub_cancel_left,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) p), add_comm, le_refl]
  · exact ((Finset.mem_union.mp hp).elim hS hT).elim

/-- Jutila's pseudocharacter attached to the prime factors of a squarefree modulus.
Each prime dividing the argument contributes one minus that prime. -/
public def jutilaWeight (r n : ℕ) : ℚ :=
  pseudoWeight r.primeFactors n

/-- The divisor coefficient of the product of two Jutila pseudocharacters, indexed
by the subset whose prime product is the divisor. -/
public def jutilaCorrCoeff (r s : ℕ) (U : Finset ℕ) : ℚ :=
  ∏ p ∈ U, corrCoeff r.primeFactors s.primeFactors p

/-- On the prime support of the first weight, pairing it with the modulus-one
weight yields the product of the negated primes as the divisor coefficient. -/
public theorem jutilaCorrCoeff_one {r : ℕ} {U : Finset ℕ} (hU : U ⊆ r.primeFactors) :
    jutilaCorrCoeff r 1 U = ∏ p ∈ U, -(p : ℚ) := by
  unfold jutilaCorrCoeff
  apply Finset.prod_congr rfl
  intro p hp
  simp only [corrCoeff, localValue, ite_eq_left (hU hp), Nat.primeFactors_one, Finset.notMem_empty,
    ite_false, mul_one, sub_sub_cancel_left]

/-- The pseudocharacter of modulus one is the constant unit weight. -/
public theorem jutilaWeight_one (n : ℕ) : jutilaWeight 1 n = 1 := by
  simp only [jutilaWeight, pseudoWeight, Nat.primeFactors_one, Finset.prod_empty]

/-- Every Jutila pseudocharacter has coefficient one at index one, since no prime divides one. -/
public theorem jutilaWeight_at_one (r : ℕ) : jutilaWeight r 1 = 1 := by
  unfold jutilaWeight pseudoWeight
  exact Finset.prod_eq_one fun p hp ↦ ite_eq_right (Nat.prime_of_mem_primeFactors hp).not_dvd_one

/-- Every coefficient of the pseudocharacter has norm bounded by the product of `p + 1`
over primes dividing the auxiliary modulus. This is the same product used in the contour bound. -/
public theorem norm_jutilaWeight_le (r n : ℕ) :
    ‖(jutilaWeight r n : ℂ)‖ ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := by
  simp only [jutilaWeight, pseudoWeight, Rat.cast_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro p _
  split_ifs with hp
  · simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_one, Complex.norm_natCast, add_comm])
  · simpa only [Rat.cast_one, norm_one] using
      (le_add_of_nonneg_left (Nat.cast_nonneg p) : (1 : ℝ) ≤ p + 1)

/-- The product of two pseudocharacters is a divisor sum supported on products
of subsets of their combined prime factors. This is the finite expansion used
before separating the principal and nonprincipal contour terms. -/
public theorem jutila_correlation_expand (r s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    jutilaWeight r n * jutilaWeight s n =
      ∑ U ∈ (r.primeFactors ∪ s.primeFactors).powerset,
        if (∏ p ∈ U, p) ∣ n then jutilaCorrCoeff r s U else 0 := by
  rw [jutilaWeight, jutilaWeight, corr_expand]
  apply Finset.sum_congr rfl
  intro U hU
  apply corr_prod_dvd _ _ _ n hn
  intro p hp
  exact
    (Finset.mem_union.mp (Finset.mem_powerset.mp hU hp)).elim Nat.prime_of_mem_primeFactors
      Nat.prime_of_mem_primeFactors

/-- For a squarefree modulus the weight equals the Möbius function times the totient
at its gcd with the argument, as in Jutila's definition. -/
public theorem jutilaWeight_eq_moebius_totient {r : ℕ} (hr : Squarefree r) (n : ℕ) :
    jutilaWeight r n =
      (ArithmeticFunction.moebius (r.gcd n) : ℚ) * (Nat.totient (r.gcd n) : ℚ) := by
  let d := r.gcd n
  have hd : Squarefree d := hr.squarefree_of_dvd (Nat.gcd_dvd_left r n)
  have hfilter : (r.primeFactors.filter (fun p ↦ p ∣ n)) = d.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hr.ne_zero,
      Nat.mem_primeFactors_of_ne_zero hd.ne_zero, d, Nat.dvd_gcd_iff, and_assoc]
  have htot : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
    have h := Nat.totient_mul_prod_primeFactors d
    rw [Nat.prod_primeFactors_of_squarefree hd, Nat.mul_comm d] at h
    exact Nat.eq_of_mul_eq_mul_right hd.ne_zero.bot_lt h
  have hcard : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
    rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors,
      List.toFinset_card_of_nodup hd.nodup_primeFactorsList]
  unfold jutilaWeight pseudoWeight
  rw [← Finset.prod_filter, hfilter, ArithmeticFunction.moebius_apply_of_squarefree hd, hcard, htot,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_prod, ← Finset.prod_const, ←
    Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  ring

/-- On an argument multiplied by a positive divisor parameter, remove the primes
that already divide the parameter from the variable part of the pseudocharacter.
This is the local factor used before forming the mollified Dirichlet series. -/
public theorem jutilaWeight_mul_arg {r : ℕ} (hr : Squarefree r) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    jutilaWeight r (d * n) = jutilaWeight r d * jutilaWeight (r / r.gcd d) n := by
  unfold jutilaWeight pseudoWeight
  rw [Nat.primeFactors_div_gcd hr hd]
  have he :
    (∏ p ∈ r.primeFactors \ d.primeFactors, if p ∣ n then 1 - (p : ℚ) else 1) =
      ∏ p ∈ r.primeFactors, if p ∈ d.primeFactors then 1 else if p ∣ n then 1 - (p : ℚ) else 1 := by
    have hsub : r.primeFactors \ d.primeFactors ⊆ r.primeFactors := Finset.sdiff_subset
    rw [←
      Finset.prod_subset hsub
        (by
          intro p hp hpn
          have hpd : p ∈ d.primeFactors := by
            by_contra hp'
            exact hpn (Finset.mem_sdiff.mpr ⟨hp, hp'⟩)
          exact ite_eq_left hpd)]
    exact Finset.prod_congr rfl fun p hp ↦ (ite_eq_right (Finset.mem_sdiff.mp hp).2).symm
  rw [he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprim := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∈ d.primeFactors ↔ p ∣ d :=
    (Nat.mem_primeFactors_of_ne_zero hd).trans (and_iff_right hprim)
  simp only [hprim.dvd_mul]
  by_cases h : p ∣ d
  · simp only [h, ite_true, ite_eq_left (hpd.mpr h), true_or, mul_one]
  · simp only [h, ite_false, ite_eq_right (mt hpd.mp h), false_or, one_mul]

/-- The divisor coefficient of a mollifier multiplied by Jutila's weight has a factorization
into a weight at the divisor and a reduced weight at the quotient. -/
public theorem jutila_mollifier_coeff {r : ℕ} (hr : Squarefree r) (n : ℕ) (ξ : ℕ → ℚ) :
    jutilaWeight r n * (∑ d ∈ n.divisors, ξ d) =
      ∑ d ∈ n.divisors, ξ d * jutilaWeight r d * jutilaWeight (r / r.gcd d) (n / d) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
  have hd₀ : d ≠ 0 := fun h ↦ hn (Nat.zero_dvd.mp (h ▸ hdv))
  have he := jutilaWeight_mul_arg hr hd₀ (n / d)
  rw [Nat.mul_div_cancel' hdv] at he
  rw [he]
  ring

/-- The correlation up to (N) has main term (N\varphi(r)) on the diagonal
and zero off the diagonal. The error is bounded by the two products from Jutila's
Lemma 3, using the divisor expansion and the exact count of multiples. -/
public theorem jutila_correlation_bound {r s : ℕ} (hr : Squarefree r) (hs : Squarefree s) (N : ℕ) :
    |(∑ n ∈ Finset.Ioc 0 N, jutilaWeight r n * jutilaWeight s n) -
          N * (if r = s then (Nat.totient r : ℚ) else 0)| ≤
      (∏ p ∈ r.primeFactors, ((p : ℚ) + 1)) * ∏ p ∈ s.primeFactors, ((p : ℚ) + 1) := by
  have hp (p : ℕ) (h : p ∈ r.primeFactors ∪ s.primeFactors) : p.Prime :=
    (Finset.mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hm :
    (if r = s then (Nat.totient r : ℚ) else 0) =
      if r.primeFactors = s.primeFactors then ∏ p ∈ r.primeFactors, ((p : ℚ) - 1) else 0 := by
    by_cases he : r = s
    · subst s
      have h := Nat.totient_mul_prod_primeFactors r
      rw [Nat.prod_primeFactors_of_squarefree hr] at h
      rw [Nat.mul_comm r] at h
      have he := Nat.eq_of_mul_eq_mul_right hr.ne_zero.bot_lt h
      rw [he, Nat.cast_prod, ite_eq_left rfl, ite_eq_left rfl]
      apply Finset.prod_congr rfl
      intro p hp'
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp').one_lt.le, Nat.cast_one]
    · have hne : r.primeFactors ≠ s.primeFactors := by
        intro he'
        apply he
        rw [← Nat.prod_primeFactors_of_squarefree hr, he', Nat.prod_primeFactors_of_squarefree hs]
      simp only [ite_eq_right he, ite_eq_right hne]
  rw [hm]
  exact (pseudo_correlation_error _ _ hp N).trans (corr_coeff_sum_le _ _ hp)

/-- A finite linear combination of Jutila pseudocharacters, with arbitrary rational weights.
The detector uses weights reciprocal to the squarefree moduli. -/
public def jutilaWeightSum (S : Finset ℕ) (c : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ r ∈ S, c r * jutilaWeight r n

/-- Expand a weighted combination into its finite sum for rearranging detector polynomials. -/
public theorem jutilaWeightSum_eq_sum (S : Finset ℕ) (c : ℕ → ℚ) (n : ℕ) :
    jutilaWeightSum S c n = ∑ r ∈ S, c r * jutilaWeight r n := by
  unfold jutilaWeightSum
  rfl

/-- Orthogonality makes the main term of the mean square diagonal. The coefficient mass
bounds the error jointly over all pairs of squarefree moduli. -/
public theorem jutila_weight_sum_square {S : Finset ℕ} (hS : ∀ r ∈ S, Squarefree r) (c : ℕ → ℚ)
    (N : ℕ) :
    |(∑ n ∈ Finset.Ioc 0 N, (jutilaWeightSum S c n) ^ 2) -
          N * ∑ r ∈ S, (c r) ^ 2 * (Nat.totient r : ℚ)| ≤
      (∑ r ∈ S, |c r| * ∏ p ∈ r.primeFactors, ((p : ℚ) + 1)) ^ 2 := by
  let D := fun r s : ℕ ↦ if r = s then (Nat.totient r : ℚ) else 0
  let F := fun r s : ℕ ↦ ∑ n ∈ Finset.Ioc 0 N, jutilaWeight r n * jutilaWeight s n
  let b := fun r : ℕ ↦ ∏ p ∈ r.primeFactors, ((p : ℚ) + 1)
  have hleft :
    (∑ n ∈ Finset.Ioc 0 N, (jutilaWeightSum S c n) ^ 2) = ∑ r ∈ S, ∑ s ∈ S, c r * c s * F r s := by
    simp only [jutilaWeightSum, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [F]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ ↦ by ring)
  have hmain :
    (N : ℚ) * ∑ r ∈ S, (c r) ^ 2 * (Nat.totient r : ℚ) =
      ∑ r ∈ S, ∑ s ∈ S, c r * c s * (N * D r s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have he (s : ℕ) :
      c r * c s * (N * D r s) = if r = s then N * (c r ^ 2 * (Nat.totient r : ℚ)) else 0 := by
      by_cases h : r = s
      · subst s
        simp only [D, ite_eq_left rfl, ite_true]
        ring
      · simp only [D, ite_eq_right h, mul_zero]
    simp only [he, Finset.sum_ite_eq, hr, ite_eq_left]
  rw [hleft, hmain, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  have hb : |F r s - N * D r s| ≤ b r * b s := jutila_correlation_bound (hS r hr) (hS s hs) N
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

/-- Finite summation by parts writes a weighted sum in terms of prefix errors and successive
weight differences. Including the last difference leaves an endpoint at (N+1). -/
private theorem prefix_variation_identity (a e : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, a n * e n) =
      a (N + 1) * (∑ n ∈ Finset.Ioc 0 N, e n) +
        ∑ n ∈ Finset.Ioc 0 N, (a n - a (n + 1)) * (∑ m ∈ Finset.Ioc 0 n, e m) := by
  induction N with
  | zero => simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero]
  | succ N ih =>
    simp only [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih]
    ring

/-- Bound the weighted sum by a uniform prefix bound times the discrete variation
and endpoint magnitude of the complex weight. -/
private theorem prefix_variation_le (a e : ℕ → ℂ) (N : ℕ) {B : ℝ}
    (h : ∀ n ≤ N, ‖∑ m ∈ Finset.Ioc 0 n, e m‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc 0 N, a n * e n‖ ≤
      (‖a (N + 1)‖ + ∑ n ∈ Finset.Ioc 0 N, ‖a n - a (n + 1)‖) * B := by
  rw [prefix_variation_identity, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h N le_rfl) (norm_nonneg _)
  · refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h n (Finset.mem_Ioc.mp hn).2) (norm_nonneg _)

/-- Under a complex weight, the centered pseudocharacter correlation is bounded by the
same arithmetic error times the variation and endpoint norm of the weight. -/
public theorem jutila_weighted_correlation {r s : ℕ} (hr : Squarefree r) (hs : Squarefree s) (N : ℕ)
    (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc 0 N,
          a n *
            ((jutilaWeight r n * jutilaWeight s n - if r = s then (Nat.totient r : ℚ) else 0 : ℚ) :
              ℂ)‖ ≤
      (‖a (N + 1)‖ + ∑ n ∈ Finset.Ioc 0 N, ‖a n - a (n + 1)‖) *
        (((∏ p ∈ r.primeFactors, ((p : ℚ) + 1)) * ∏ p ∈ s.primeFactors, ((p : ℚ) + 1) : ℚ) :
          ℝ) := by
  apply prefix_variation_le
  intro n _
  have he (m : ℕ) :
    (∑ k ∈ Finset.Ioc 0 m, (if r = s then (Nat.totient r : ℚ) else 0)) =
      m * (if r = s then (Nat.totient r : ℚ) else 0) := by
    simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  rw [← Rat.cast_sum, Complex.norm_ratCast, ← Rat.cast_abs, Finset.sum_sub_distrib, he]
  exact_mod_cast jutila_correlation_bound hr hs n

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
