/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import PseudoPrime.NumberTheory.QuadraticTwoPower
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenProgressions
import PseudoPrime.AnalyticNumberTheory.AGP.SeedModulus

/-! # Auxiliary primes for the Larsen construction

The first input needed from the auxiliary primes is a bound on the Carmichael
exponent of their product when their predecessors have small prime factors.
-/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A maximal prime power in the LCM occurs in a predecessor from the input set. -/
private theorem pred_lcm_prime_power (P : Finset ℕ) {y z : ℝ} (hp : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y)
    (hs : ∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ z) {q : ℕ}
    (hq : q ∈ (P.lcm (fun p ↦ p - 1)).primeFactors) :
    let L := P.lcm (fun p ↦ p - 1)
    (q : ℝ) ≤ z ∧ (q : ℝ) ^ L.factorization q ≤ y := by
  intro L
  have hne (p : ℕ) (hpP : p ∈ P) : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (hp p hpP).1.one_lt).ne'
  have hpos : 0 < L.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
  have he : L.factorization q = P.sup (fun p ↦ (p - 1).factorization q) :=
    Finset.factorization_lcm hne q
  have hP : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty, Nat.bot_eq_zero] at he
    exact hpos.ne' he
  obtain ⟨p, hpP, hmax⟩ := Finset.exists_mem_eq_sup P hP (fun p ↦ (p - 1).factorization q)
  have hfac := he.trans hmax
  have hqf : q ∈ (p - 1).primeFactors := Finsupp.mem_support_iff.mpr (hfac ▸ hpos.ne')
  have hpow : q ^ L.factorization q ≤ p :=
    (hfac.symm ▸ (Nat.ordProj_le q (hne p hpP))).trans (Nat.sub_le _ _)
  have hpow' : (q : ℝ) ^ L.factorization q ≤ (p : ℝ) := by exact_mod_cast hpow
  exact ⟨hs p hpP q hqf, hpow'.trans (hp p hpP).2⟩

/-- A set of natural numbers at most a nonnegative real `z` has at most
`z + 1` elements, by inclusion in the range of its floor plus one. -/
private theorem card_le_of_le_real (S : Finset ℕ) {z : ℝ} (hz : 0 ≤ z) (hS : ∀ q ∈ S, (q : ℝ) ≤ z) :
    (S.card : ℝ) ≤ z + 1 := by
  have hf : S ⊆ Finset.range (⌊z⌋₊ + 1) := fun q hq ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hS q hq)))
  have hc := Finset.card_le_card hf
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le.mpr hc : (S.card : ℝ) ≤ ↑(⌊z⌋₊ + 1))
  rw [Nat.cast_add, Nat.cast_one] at hc'
  exact hc'.trans (add_le_add (Nat.floor_le hz) le_rfl)

/-- Factor the logarithm of a nonzero natural number as a sum over its
maximal prime powers. -/
private theorem log_nat_eq_sum_prime_powers (L : ℕ) (hL : L ≠ 0) :
    Real.log (L : ℝ) = ∑ q ∈ L.primeFactors, Real.log ((q : ℝ) ^ L.factorization q) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hL]
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow]
  · intro q hq
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)

/-- For primes bounded by `y` whose predecessors have prime factors at most `z`,
the logarithm of the Carmichael exponent of their product is at most
`(z + 1) * log y`. Each maximal prime power occurs in one predecessor. -/
theorem log_carmichael_prod_le (P : Finset ℕ) {y z : ℝ} (hy : 1 ≤ y) (hz : 0 ≤ z)
    (hp : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) (hs : ∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ z) :
    Real.log (ArithmeticFunction.carmichael (P.prod id) : ℝ) ≤ (z + 1) * Real.log y := by
  rw [carmichael_prod_eq_lcm_pred P (fun p hpP ↦ (hp p hpP).1)]
  let L := P.lcm (fun p ↦ p - 1)
  have hne (p : ℕ) (hpP : p ∈ P) : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (hp p hpP).1.one_lt).ne'
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr hne
  have hsupport (q : ℕ) (hq : q ∈ L.primeFactors) : (q : ℝ) ≤ z ∧ (q : ℝ) ^ L.factorization q ≤ y :=
    pred_lcm_prime_power P hp hs hq
  have hc := card_le_of_le_real L.primeFactors hz (fun q hq ↦ (hsupport q hq).1)
  change Real.log (L : ℝ) ≤ _
  rw [log_nat_eq_sum_prime_powers L hL]
  calc
    _ ≤ (L.primeFactors.card : ℝ) * Real.log y := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := L.primeFactors) (g := fun _ ↦ Real.log y)
          (fun q hq ↦
            Real.log_le_log (pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos) _)
              (hsupport q hq).2))
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg hy)

/-- If `0 ≤ a < 1`, primes at most `y` with `y ^ a`-smooth predecessors
have a product with Carmichael exponent at most `exp (ε * (y / log y))`,
uniformly in the finite prime set for all sufficiently large `y`. The
logarithm bound reduces this to the domination of `(log y)^2` by `y ^ (1-a)`. -/
theorem carmichael_smooth_prod_eventually {a ε : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) →
          (ArithmeticFunction.carmichael (P.prod id) : ℝ) ≤ Real.exp (ε * (y / Real.log y)) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ha₁)).bound (half_pos hε)
  filter_upwards [h, Filter.eventually_ge_atTop (2 : ℝ)] with y hlog hy
  intro P hp hs
  have hy₀ : 0 ≤ y := zero_le_two.trans hy
  have hy₁ : 1 ≤ y := one_le_two.trans hy
  have hlog₀ : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  have hpow := Real.rpow_nonneg hy₀ a
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy₀ _)] at hlog
  apply Real.le_exp_of_log_le
  refine (log_carmichael_prod_le P hy₁ hpow hp hs).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hlog₀]
  calc
    (y ^ a + 1) * Real.log y * Real.log y = (y ^ a + 1) * Real.log y ^ 2 := by ring
    _ ≤ (2 * y ^ a) * Real.log y ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.one_le_rpow hy₁ ha]) (sq_nonneg _)
    _ ≤ (2 * y ^ a) * ((ε / 2) * y ^ (1 - a)) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg zero_le_two hpow)
    _ = ε * y := by
      calc
        _ = ε * (y ^ a * y ^ (1 - a)) := by ring
        _ = ε * y := by
          rw [← Real.rpow_add (zero_lt_two.trans_le hy), add_sub_cancel, Real.rpow_one]

/-- For a fixed positive cutoff fraction `κ`, at most `16 * κ * (y / log y)`
primes lie at or below `2 * κ * y` for all sufficiently large `y`.
Chebyshev's upper bound applies after rescaling the argument. -/
private theorem larsen_small_primes_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ y : ℝ in Filter.atTop, (Nat.primeCounting ⌊2 * κ * y⌋₊ : ℝ) ≤ 16 * κ * (y / Real.log y) := by
  have hc : 0 < 2 * κ := mul_pos zero_lt_two hκ
  have hscale : Filter.Tendsto (fun y : ℝ ↦ 2 * κ * y) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos hc).mpr Filter.tendsto_id
  filter_upwards [hscale.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    hscale.eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (-(2 * Real.log (2 * κ))),
    Filter.eventually_ge_atTop (2 : ℝ)] with y H hx hylog hy
  have hy₀ := zero_lt_two.trans_le hy
  have hlog := Real.log_pos (one_lt_two.trans_le hy)
  have hx₀ := zero_lt_two.trans_le hx
  have hhalf : Real.log y / 2 ≤ Real.log (2 * κ * y) := by
    rw [Real.log_mul hc.ne' hy₀.ne']
    linarith only [hylog]
  have hconst : Real.log 4 + 1 ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)]
  calc
    _ ≤ (Real.log 4 + 1) * (2 * κ * y) / Real.log (2 * κ * y) := H
    _ ≤ 4 * (2 * κ * y) / (Real.log y / 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hx₀.le)
            ((half_pos hlog).le.trans hhalf)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) hx₀.le) (half_pos hlog) hhalf)
    _ = _ := by ring

/-- In a finite set of primes, discarding primes at most `B` and one
specified integer loses at most `primeCounting B + 1` elements.
The loss bound counts small primes and uses the cardinality bound for an erase. -/
private theorem prime_cutoff_erase_card (P : Finset ℕ) (B e : ℕ) (hp : ∀ p ∈ P, p.Prime) :
    P.card ≤ ((P.filter fun p ↦ B < p).erase e).card + Nat.primeCounting B + 1 := by
  let R := P.filter fun p ↦ B < p
  let S := P.filter fun p ↦ ¬B < p
  have hsmall : S ⊆ Nat.primesLE B := fun p hpS ↦
    let h := Finset.mem_filter.mp hpS
    Nat.mem_primesLE.mpr ⟨Nat.not_lt.mp h.2, hp p h.1⟩
  have hS : S.card ≤ Nat.primeCounting B := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card hsmall
  have hR : R.card ≤ (R.erase e).card + 1 := by
    by_cases he : e ∈ R
    · exact (Finset.card_erase_add_one he).ge
    · rw [Finset.erase_eq_of_notMem he]
      exact Nat.le_succ _
  have hcard : R.card + S.card = P.card := P.card_filter_add_card_filter_not (fun p ↦ B < p)
  calc
    P.card = R.card + S.card := hcard.symm
    _ ≤ ((R.erase e).card + 1) + Nat.primeCounting B := add_le_add hR hS
    _ = _ := by rw [add_right_comm]

/-- A supply of at least `η * (y / log y)` primes bounded by `y` with
`y ^ a`-smooth predecessors gives at least half as many after removing
primes up to `2 * κ * y` and an arbitrary exceptional integer `e`.
The retained product has Carmichael exponent at most
`exp (ε * (y / log y))` for all sufficiently large `y`. -/
theorem larsen_smooth_primes_trim_eventually {a η κ ε : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hη : 0 < η)
    (hκ : 0 < κ) (hκsmall : κ ≤ η / 64) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
          (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) →
          η * (y / Real.log y) ≤ P.card →
          ∀ e : ℕ,
            ∃ Q ⊆ P,
              e ∉ Q ∧
                (η / 2) * (y / Real.log y) ≤ Q.card ∧
                (∀ p ∈ Q, p.Prime ∧ 2 * κ * y < (p : ℝ) ∧ (p : ℝ) ≤ y) ∧
                (∀ p ∈ Q, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) ∧
                (ArithmeticFunction.carmichael (Q.prod id) : ℝ) ≤
                  Real.exp (ε * (y / Real.log y)) := by
  have hlog := Real.isLittleO_log_id_atTop.bound (div_pos hη (by norm_num only : (0 : ℝ) < 4))
  filter_upwards [larsen_small_primes_eventually hκ, carmichael_smooth_prod_eventually ha ha₁ hε,
    hlog, Filter.eventually_ge_atTop (2 : ℝ)] with y hsmall hexponent hone hy
  intro P hp hs hP e
  have hy₀ := zero_lt_two.trans_le hy
  have hlog₀ := Real.log_pos (one_lt_two.trans_le hy)
  have hz₀ := div_nonneg hy₀.le hlog₀.le
  have hκy : (Nat.primeCounting ⌊2 * κ * y⌋₊ : ℝ) ≤ (η / 4) * (y / Real.log y) :=
    hsmall.trans (mul_le_mul_of_nonneg_right (by linarith only [hκsmall]) hz₀)
  have hOne : 1 ≤ (η / 4) * (y / Real.log y) := by
    rw [id_eq, Real.norm_of_nonneg hlog₀.le, Real.norm_of_nonneg hy₀.le] at hone
    rw [← mul_div_assoc, le_div_iff₀ hlog₀, one_mul]
    exact hone
  let B := ⌊2 * κ * y⌋₊
  let Q := (P.filter fun p ↦ B < p).erase e
  have hsub : Q ⊆ P := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hQ : (P.card : ℝ) ≤ (Q.card : ℝ) + Nat.primeCounting B + 1 := by
    exact_mod_cast prime_cutoff_erase_card P B e (fun p hpP ↦ (hp p hpP).1)
  have hQs : ∀ p ∈ Q, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a := fun p hpQ ↦ hs p (hsub hpQ)
  have hQexp := hexponent Q (fun p hpQ ↦ hp p (hsub hpQ)) hQs
  refine ⟨Q, hsub, Finset.notMem_erase _ _, ?_, ?_, hQs, hQexp⟩
  · change (Nat.primeCounting B : ℝ) ≤ _ at hκy
    linarith only [hP, hQ, hκy, hOne]
  · intro p hpQ
    have h := hp p (hsub hpQ)
    exact ⟨h.1, Nat.lt_of_floor_lt (Finset.mem_filter.mp (Finset.mem_erase.mp hpQ).2).2, h.2⟩

/-- A uniform bound `u` on each local excluded fraction loses at most
`P.card * u` of the odd residue classes, by Bernoulli's inequality. -/
private theorem larsen_residue_fraction {P F C : Finset ℕ} {u : ℝ} (hu₁ : u ≤ 1)
    (hlocal : ∀ p ∈ P, ((F.card : ℝ) + 1) ≤ p * u)
    (hcount : (∏ p ∈ P, (p - (F.card + 1))) ≤ C.card) :
    (∏ p ∈ P, (p : ℝ)) * (1 - (P.card : ℝ) * u) ≤ C.card := by
  have ha (p : ℕ) (hp : p ∈ P) : F.card + 1 ≤ p := by
    have hup := mul_le_of_le_one_right (Nat.cast_nonneg p) hu₁
    exact_mod_cast (hlocal p hp).trans hup
  have hlocal' (p : ℕ) (hp : p ∈ P) : (p : ℝ) * (1 - u) ≤ ((p - (F.card + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (ha p hp), Nat.cast_add, Nat.cast_one, mul_sub, mul_one]
    exact sub_le_sub_left (hlocal p hp) _
  have hbern : 1 - (P.card : ℝ) * u ≤ (1 - u) ^ P.card := by
    have h : (-2 : ℝ) ≤ -u := by linarith only [hu₁]
    simpa only [mul_neg, ← sub_eq_add_neg] using one_add_mul_le_pow h P.card
  have hprod : (∏ p ∈ P, (p : ℝ)) * (1 - u) ^ P.card ≤ (∏ p ∈ P, ((p - (F.card + 1) : ℕ) : ℝ)) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact
      Finset.prod_le_prod₀ (fun p _ ↦ mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hu₁)) hlocal'
  have hD : 0 ≤ ∏ p ∈ P, (p : ℝ) := Finset.prod_nonneg (fun p _ ↦ Nat.cast_nonneg p)
  exact ((mul_le_mul_of_nonneg_left hbern hD).trans hprod).trans (by exact_mod_cast hcount)

/-- For primes bounded by `y`, Chebyshev's upper bound controls their
count by `4 * (y / log y)` once `y` is large. -/
private theorem larsen_prime_card_eventually :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) → (P.card : ℝ) ≤ 4 * (y / Real.log y) := by
  filter_upwards [Chebyshev.eventually_primeCounting_le zero_lt_one,
    Filter.eventually_ge_atTop (2 : ℝ)] with y hπ hy
  intro P hp
  have hsub : P ⊆ Nat.primesLE ⌊y⌋₊ := fun p hpP ↦
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp p hpP).2, (hp p hpP).1⟩
  have hc : (P.card : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting _))
  have hconst : Real.log 4 + 1 ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)]
  rw [mul_div_assoc] at hπ
  exact
    (hc.trans hπ).trans
      (mul_le_mul_of_nonneg_right hconst
        (div_nonneg (zero_lt_two.trans_le hy).le (Real.log_nonneg (one_le_two.trans hy))))

/-- For any fixed block size and positive lower cutoff fraction, at least
half the odd residue classes modulo twice the auxiliary prime product
are usable for every divisor block once `y` is sufficiently large.
The auxiliary primes lie strictly above `2 * κ * y` and at most `y`. -/
theorem larsen_residue_supply_eventually {κ : ℝ} (hκ : 0 < κ) (M : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P F : Finset ℕ) (R : ℕ),
        (∀ p ∈ P, p.Prime ∧ 2 * κ * y < (p : ℝ) ∧ (p : ℝ) ≤ y) →
          F.card ≤ M →
            let D := ∏ p ∈ P, p
            ∃ C : Finset ℕ,
              (D : ℝ) / 2 ≤ C.card ∧
                ∀ c ∈ C,
                  c < 2 * D ∧ Odd c ∧ c.Coprime D ∧ ∀ d ∈ F, (2 * R * d * c + 1).Coprime D := by
  let m : ℝ := M + 1
  have hm : 0 < m := add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) zero_lt_one
  have hκ₂ : 0 < 2 * κ := mul_pos zero_lt_two hκ
  filter_upwards [larsen_prime_card_eventually,
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * m / κ),
    Filter.eventually_ge_atTop (max 2 (max (m / (2 * κ)) (2 / (2 * κ))))] with y hY hlog hy
  intro P F R hp hF D
  have hy₂ := (le_max_left _ _).trans hy
  have hy₀ := zero_lt_two.trans_le hy₂
  have hκy : 0 < 2 * κ * y := mul_pos hκ₂ hy₀
  have hlog₀ := Real.log_pos (one_lt_two.trans_le hy₂)
  have hmY : m ≤ 2 * κ * y := by
    have ht := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
    exact mul_comm y (2 * κ) ▸ (div_le_iff₀ hκ₂).mp ht
  have h₂ : 2 ∉ P := by
    intro h
    have ht := (le_max_right _ _).trans ((le_max_right _ _).trans hy)
    have hv := (div_le_iff₀ hκ₂).mp ht
    have hh := (hp 2 h).2.1
    norm_num only [Nat.cast_ofNat] at hh
    nlinarith only [hv, hh]
  obtain ⟨C, hC, hgood⟩ := larsen_residue_count P F R (fun p hpP ↦ (hp p hpP).1) h₂
  let u : ℝ := m / (2 * κ * y)
  have hu₀ : 0 ≤ u := (div_pos hm hκy).le
  have hu₁ : u ≤ 1 := (div_le_one hκy).mpr hmY
  have hloc (p : ℕ) (hpP : p ∈ P) : (F.card : ℝ) + 1 ≤ p * u := by
    calc
      _ ≤ m := by
        have hF' : (F.card : ℝ) ≤ M := Nat.cast_le.mpr hF
        dsimp only [m]
        linarith only [hF']
      _ = (2 * κ * y) * u := by
        dsimp only [u]
        rw [mul_comm, div_mul_cancel₀ _ hκy.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp p hpP).2.1.le hu₀
  have hcut : (P.card : ℝ) * u ≤ 1 / 2 := by
    have hc := hY P (fun p hpP ↦ ⟨(hp p hpP).1, (hp p hpP).2.2⟩)
    calc
      _ ≤ (4 * (y / Real.log y)) * u := mul_le_mul_of_nonneg_right hc hu₀
      _ = (4 * m) / (Real.log y * (2 * κ)) := by
        calc
          _ = ((4 * m) * y) / ((Real.log y * (2 * κ)) * y) := by
            calc
              _ = (4 * y / Real.log y) * (m / (2 * κ * y)) := by rw [mul_div_assoc]
              _ = (4 * y * m) / (Real.log y * (2 * κ * y)) := div_mul_div_comm _ _ _ _
              _ = _ := by ring
          _ = _ := mul_div_mul_right _ _ hy₀.ne'
      _ ≤ _ := by
        refine (div_le_iff₀ (mul_pos hlog₀ hκ₂)).mpr ?_
        have h := (div_le_iff₀ hκ).mp hlog
        linarith only [h]
  refine ⟨C, ?_, hgood⟩
  have hprod := larsen_residue_fraction hu₁ hloc hC
  rw [← Nat.cast_prod] at hprod
  change (D : ℝ) * (1 - (P.card : ℝ) * u) ≤ (C.card : ℝ) at hprod
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)).trans hprod
  linarith only [hcut]

/-- For two positive divisors in a block separated by a factor of four,
the logarithm of the larger-to-smaller ratio exceeds one. -/
private theorem larsen_log_divisor_gap {d e : ℕ} (he : 0 < e) (hgap : 4 * e ≤ d) :
    1 < Real.log ((d : ℝ) / e) := by
  have hratio : (4 : ℝ) ≤ (d : ℝ) / e :=
    (le_div_iff₀ (Nat.cast_pos.mpr he)).mpr (by exact_mod_cast hgap)
  have hlog : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow, Nat.cast_ofNat]
    have h :=
      Real.log_lt_sub_one_of_pos (by norm_num only : 0 < (2 : ℝ)⁻¹)
        (by norm_num only : (2 : ℝ)⁻¹ ≠ 1)
    rw [Real.log_inv] at h
    norm_num only at h
    linarith only [h]
  exact hlog.trans_le (Real.log_le_log (by norm_num only) hratio)

/-- Reserving a fixed number of primes costs at most half the logarithmic
block count, once the available prime set has `η * (y / log y)` elements. -/
private theorem larsen_block_count_bound {N M : ℕ} {η z : ℝ} (hN : η * z ≤ N)
    (hM : (M : ℝ) ≤ (η / 2) * z) :
    M - 1 ≤ N ∧ Real.exp ((η * Real.log 2 / 2) * z) ≤ ((2 ^ (N - (M - 1)) : ℕ) : ℝ) := by
  have hreserve' : ((M - 1 : ℕ) : ℝ) ≤ (η / 2) * z := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hM
  have hscale : 0 ≤ (η / 2) * z := (Nat.cast_nonneg M).trans hM
  have hreserve : M - 1 ≤ N := Nat.cast_le.mp (hreserve'.trans (by linarith only [hN, hscale]))
  refine ⟨hreserve, ?_⟩
  have hleft : (η / 2) * z ≤ ((N - (M - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hreserve]
    linarith only [hN, hreserve']
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc
    _ ≤ Real.exp (Real.log 2 * ((N - (M - 1) : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hleft h₂.le]
    _ = _ := by
      rw [mul_comm, Real.exp_natCast_mul, Real.exp_log zero_lt_two, Nat.cast_pow, Nat.cast_ofNat]

/-- A linear-in-`y / log y` supply of auxiliary primes yields exponentially
many disjoint blocks of fixed size `M`. For each block, all divisors are
positive with logarithmic separation greater than one, and at least half of
the odd residue classes modulo twice the auxiliary product are usable. -/
theorem larsen_divisor_supply_eventually {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) (M : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (P : Finset ℕ) (R : ℕ),
        (∀ p ∈ P, p.Prime ∧ 2 * κ * y < (p : ℝ) ∧ (p : ℝ) ≤ y) →
          η * (y / Real.log y) ≤ P.card →
            let D := P.prod id
            ∃ (I : Finset (Finset ℕ)) (B C : Finset ℕ → Finset ℕ),
              Real.exp ((η * Real.log 2 / 2) * (y / Real.log y)) ≤ I.card ∧
                (↑I : Set (Finset ℕ)).PairwiseDisjoint B ∧
                ∀ i ∈ I,
                  (B i).card = M ∧
                    (∀ d ∈ B i, 0 < d ∧ d ∣ D) ∧
                    (∀ d ∈ B i, ∀ e ∈ B i, e < d → 1 < Real.log ((d : ℝ) / e)) ∧
                    (D : ℝ) / 2 ≤ (C i).card ∧
                    ∀ c ∈ C i,
                      c < 2 * D ∧
                        Odd c ∧ c.Coprime D ∧ ∀ d ∈ B i, (2 * R * d * c + 1).Coprime D := by
  classical
  have hκ₂ := mul_pos zero_lt_two hκ
  have hm : 0 < (M : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) zero_lt_one
  have hsmall := Real.isLittleO_log_id_atTop.bound (div_pos (half_pos hη) hm)
  filter_upwards [larsen_residue_supply_eventually hκ M, hsmall,
    Filter.eventually_ge_atTop (max 2 (4 / (2 * κ)))] with y hclasses hlog hy
  intro P R hp hcount D
  have hy₂ := (le_max_left _ _).trans hy
  have hy₀ := zero_lt_two.trans_le hy₂
  have hylog := Real.log_pos (one_lt_two.trans_le hy₂)
  rw [id_eq, Real.norm_of_nonneg hylog.le, Real.norm_of_nonneg hy₀.le] at hlog
  have hM : (M : ℝ) ≤ (η / 2) * (y / Real.log y) := by
    rw [← mul_div_assoc, le_div_iff₀ hylog]
    have hh : Real.log y * ((M : ℝ) + 1) ≤ (η / 2 / ((M : ℝ) + 1) * y) * (M + 1) :=
      mul_le_mul_of_nonneg_right hlog hm.le
    rw [mul_right_comm, div_mul_cancel₀ _ hm.ne'] at hh
    linarith only [hh, hylog.le]
  obtain ⟨hreserve, hIexp⟩ := larsen_block_count_bound hcount hM
  have hP₄ : ∀ p ∈ P, p.Prime ∧ 4 ≤ p := by
    intro p hpP
    refine ⟨(hp p hpP).1, ?_⟩
    have h := (div_le_iff₀ hκ₂).mp ((le_max_right _ _).trans hy)
    have h' : (4 : ℝ) ≤ p := (h.trans_eq (mul_comm _ _)).trans (hp p hpP).2.1.le
    exact_mod_cast h'
  obtain ⟨I, B, hI, hdisj, hblocks⟩ := larsen_divisor_blocks P M hP₄ hreserve
  have hchoices (i : Finset ℕ) (hi : i ∈ I) := hclasses P (B i) R hp (hblocks i hi).1.le
  let C (i : Finset ℕ) : Finset ℕ := if hi : i ∈ I then Classical.choose (hchoices i hi) else ∅
  refine ⟨I, B, C, ?_, hdisj, ?_⟩
  · rwa [hI]
  · intro i hi
    obtain ⟨hcard, hd, hgap⟩ := hblocks i hi
    refine
      ⟨hcard, hd, fun d hdB e heB hlt ↦ larsen_log_divisor_gap (hd e heB).1 (hgap d hdB e heB hlt),
        ?_⟩
    rw [show C i = Classical.choose (hchoices i hi) from dite_eq_left hi]
    exact Classical.choose_spec (hchoices i hi)

/-- Taking a subset of a finite prime set cannot increase its product,
because the smaller product divides the positive larger product. -/
private theorem prime_prod_mono {Q P : Finset ℕ} (hQ : Q ⊆ P) (hP : ∀ p ∈ P, p.Prime) :
    Q.prod id ≤ P.prod id := by
  exact
    Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ (hP p hp).pos)
      (Finset.prod_dvd_prod_of_subset Q P id hQ)

/-- A retained divisor slope is bounded by the original two prime products.
This allows the exceptional-character search height to be fixed before trimming. -/
private theorem larsen_slope_le_before_trim {P S Q U : Finset ℕ} {d : ℕ} (hQ : Q ⊆ P) (hU : U ⊆ S)
    (hP : ∀ p ∈ P, p.Prime) (hS : ∀ p ∈ S, p.Prime) (hd : d ∣ Q.prod id) :
    4 * (U.prod id) * (Q.prod id) * d ≤ 4 * (S.prod id) * (P.prod id) ^ 2 := by
  have hD := prime_prod_mono hQ hP
  have hR := prime_prod_mono hU hS
  have hdd := Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ (hP p (hQ hp)).pos) hd
  rw [pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hR) hD) (hdd.trans hD)

/-- For a primitive quadratic character of conductor greater than eight,
choose an odd prime divisor before trimming either auxiliary prime set.
Every retained slope avoids the full conductor and is bounded by the
untrimmed products. These are the avoidance and size conditions for the sieve. -/
theorem larsen_slopes_avoid_conductor {e : ℕ} {χ : DirichletCharacter ℂ e} (hχ : χ.IsQuadratic)
    (hp : χ.IsPrimitive) (he : 8 < e) {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hS : ∀ p ∈ S, p.Prime) :
    ∃ j,
      j.Prime ∧
        j ≠ 2 ∧
        j ∣ e ∧
        ∀ Q ⊆ P,
          j ∉ Q →
            ∀ d : ℕ,
              d ∣ Q.prod id →
                (¬e ∣ 4 * ((S.erase j).prod id) * (Q.prod id) * d) ∧
                  4 * ((S.erase j).prod id) * (Q.prod id) * d ≤
                    4 * (S.prod id) * (P.prod id) ^ 2 := by
  obtain ⟨j, hj, hj₂, hje⟩ := NumberTheory.quadratic_primitive_odd_prime hχ hp he
  refine
    ⟨j, hj, hj₂, hje, fun Q hQ hjQ d hd ↦
      ⟨fun h ↦ ?_, larsen_slope_le_before_trim hQ (Finset.erase_subset _ _) hP hS hd⟩⟩
  exact
    larsen_slope_avoids_prime hj hj₂ (fun p hpQ ↦ hP p (hQ hpQ))
      (fun p hpS ↦ hS p (Finset.mem_of_mem_erase hpS)) hjQ (Finset.notMem_erase _ _) hd
      (hje.trans h)

end PseudoPrime.AnalyticNumberTheory.AGP
