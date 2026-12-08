/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenPrimeSupply
import PseudoPrime.AnalyticNumberTheory.PrimeSums.Mertens
import Mathlib.NumberTheory.LSeries.PrimesInAP
import PseudoPrime.AnalyticNumberTheory.AGP.ExplicitNarrowTheta

/-! # A supply of primes with smooth predecessors under GRH -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The primes at most `y` whose predecessors are divisible by the auxiliary modulus `q`. -/
private noncomputable def shiftedPrimeFiber (y : ℝ) (q : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊y⌋₊).filter fun p ↦ q ∣ p - 1

/-- Bound the theta sum in class one by the fiber cardinality times `log y`. -/
private theorem shifted_prime_fiber_theta {y : ℝ} (hy : 1 < y) (q : ℕ) :
    thetaInProgressionReal y q 1 ≤ (shiftedPrimeFiber y q).card * Real.log y := by
  have hset :
    ((Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p % q = 1 % q)).filter Nat.Prime =
      shiftedPrimeFiber y q := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, shiftedPrimeFiber, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_, hpy⟩, hm⟩, hp⟩
      exact ⟨⟨hpy, hp⟩, (Nat.modEq_iff_dvd' hp.one_le).mp hm.symm⟩
    · rintro ⟨⟨hpy, hp⟩, hd⟩
      exact ⟨⟨⟨hp.pos, hpy⟩, ((Nat.modEq_iff_dvd' hp.one_le).mpr hd).symm⟩, hp⟩
  rw [thetaInProgressionReal, hset]
  calc
    _ ≤ ∑ _p ∈ shiftedPrimeFiber y q, Real.log y := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
      exact
        Real.log_le_log (Nat.cast_pos.mpr h.2.pos)
          (Nat.le_floor_iff (zero_le_one.trans hy.le) |>.mp h.1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Under GRH, each positive modulus `q ≤ y^(1/3)` eventually supplies at least
`y / (2*q*log y)` primes in class one, uniformly over the moduli. -/
private theorem shifted_fiber_count_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ q : ℕ,
        0 < q →
          (q : ℝ) ≤ y ^ (1 / 3 : ℝ) →
          y / (2 * Real.log y) * (q : ℝ)⁻¹ ≤ (shiftedPrimeFiber y q).card := by
  filter_upwards [eventually_theta_of_GRH hG (α := 1 / 3) (by norm_num only),
    Filter.eventually_gt_atTop (1 : ℝ)] with y h hy q hq hqy
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hlog := Real.log_pos hy
  have hy₀ := zero_lt_one.trans hy
  have hθ := h q 1 hq hqy (Nat.coprime_one_left q)
  have hmain : y / (2 * (q : ℝ)) ≤ y / (2 * (q.totient : ℝ)) :=
    div_le_div_of_nonneg_left hy₀.le (mul_pos zero_lt_two hφ)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q)) zero_le_two)
  have hh := hmain.trans (hθ.trans (shifted_prime_fiber_theta hy q))
  rw [← div_le_iff₀ hlog] at hh
  refine (le_of_eq ?_).trans hh
  rw [div_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_inv_rev, mul_inv_rev]
  ring

/-- A predecessor with a prime divisor between `y^(1/4)` and `y^(1/3)`
is `y^(3/4)`-smooth. The complementary factor is at most `y^(3/4)`. -/
private theorem shifted_smooth_of_factor {y : ℝ} (hy : 1 < y) {p q : ℕ} (hpy : (p : ℝ) ≤ y)
    (hq : q.Prime) (hd : q ∣ p - 1) (hql : y ^ (1 / 4 : ℝ) ≤ (q : ℝ))
    (hqu : (q : ℝ) ≤ y ^ (1 / 3 : ℝ)) : ∀ r ∈ (p - 1).primeFactors, (r : ℝ) ≤ y ^ (3 / 4 : ℝ) := by
  obtain ⟨m, hm⟩ := hd
  intro r hr
  have h := Nat.mem_primeFactors.mp hr
  rw [hm] at h
  rcases h.1.dvd_mul.mp h.2.1 with hrq | hrm
  · exact
      (Nat.cast_le.mpr (Nat.le_of_dvd hq.pos hrq)).trans
        (hqu.trans (Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num only)))
  · have hm₀ : 0 < m := Nat.pos_of_ne_zero fun he ↦ h.2.2 (by rw [he, mul_zero])
    have hqm : (q : ℝ) * (m : ℝ) ≤ y := by
      have he : (q * m : ℕ) ≤ p := hm.symm ▸ Nat.sub_le p 1
      exact (by exact_mod_cast he : (q : ℝ) * (m : ℝ) ≤ p).trans hpy
    have hpow : y ^ (1 / 4 : ℝ) * (m : ℝ) ≤ y ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans hy), show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num only,
        Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right hql (Nat.cast_nonneg _)).trans hqm
    exact
      (Nat.cast_le.mpr (Nat.le_of_dvd hm₀ hrm)).trans
        (le_of_mul_le_mul_left hpow (Real.rpow_pos_of_pos (zero_lt_one.trans hy) _))

/-- A prime at most `y` has at most four distinct prime divisors of its
predecessor in the band, since their product divides the predecessor. -/
private theorem shifted_smooth_fiber_card {y : ℝ} (hy : 1 < y) {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℝ) ≤ y) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ y ^ (1 / 4 : ℝ) ≤ (q : ℝ)) :
    (Q.filter fun q ↦ q ∣ p - 1).card ≤ 4 := by
  let F := Q.filter fun q ↦ q ∣ p - 1
  have hp₀ : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hsub : F ⊆ (p - 1).primeFactors := fun q hq ↦
    let h := Finset.mem_filter.mp hq
    Nat.mem_primeFactors.mpr ⟨(hQ q h.1).1, h.2, hp₀.ne'⟩
  have hprod := (Finset.prod_dvd_prod_of_subset F _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hup : (∏ q ∈ F, (q : ℝ)) ≤ y :=
    (show (∏ q ∈ F, (q : ℝ)) ≤ (p : ℝ) from by
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr ((Nat.le_of_dvd hp₀ hprod).trans (Nat.sub_le _ _))).trans
      hpy
  have hlo : (y ^ (1 / 4 : ℝ)) ^ F.card ≤ ∏ q ∈ F, (q : ℝ) := by
    rw [← Finset.prod_const]
    exact
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (zero_lt_one.trans hy).le _)
        (fun q hq ↦ (hQ q (Finset.mem_filter.mp hq).1).2)
  have h4 : (y ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hy).le]
    norm_num only [Real.rpow_one]
  exact
    (pow_le_pow_iff_right₀ (Real.one_lt_rpow hy (by norm_num only))).mp
      (hlo.trans (hup.trans_eq h4.symm))

/-- The union of the prime fibers over the auxiliary set of moduli. -/
private noncomputable def smoothShiftedSupport (y : ℝ) (Q : Finset ℕ) : Finset ℕ :=
  Q.biUnion (shiftedPrimeFiber y)

/-- Count the pairs `(q,p)` with `q ∣ p - 1` by each of their two coordinates. -/
private theorem smooth_shifted_incidence (y : ℝ) (Q : Finset ℕ) :
    (∑ q ∈ Q, (shiftedPrimeFiber y q).card) =
      ∑ p ∈ smoothShiftedSupport y Q, (Q.filter fun q ↦ q ∣ p - 1).card := by
  let P := smoothShiftedSupport y Q
  have he (q : ℕ) (hq : q ∈ Q) : shiftedPrimeFiber y q = P.filter (fun p ↦ q ∣ p - 1) := by
    ext p
    constructor
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q, hq, hp⟩, (Finset.mem_filter.mp hp).2⟩
    · intro hp
      obtain ⟨⟨r, _, hr⟩, hq'⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_biUnion.mp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hq'⟩
  calc
    _ = ∑ q ∈ Q, ∑ p ∈ P, if q ∣ p - 1 then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [he q hq, Finset.card_filter]
    _ = _ := by
      rw [Finset.sum_comm]; simp only [Finset.card_filter, P]

/-- Use GRH progression counts and the fourfold multiplicity bound to
turn the reciprocal mass of the modulus band into a supply of distinct primes. -/
private theorem larsen_smooth_supply_of_band (hG : GRH.GeneralizedRiemannHypothesis) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (Q : Finset ℕ),
        (∀ q ∈ Q, q.Prime ∧ y ^ (1 / 4 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ^ (1 / 3 : ℝ)) →
          ∃ P : Finset ℕ,
            (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) ∧
              (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ (3 / 4 : ℝ)) ∧
              (1 / 8 : ℝ) * (y / Real.log y) * (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ P.card := by
  filter_upwards [shifted_fiber_count_of_GRH hG, Filter.eventually_gt_atTop (1 : ℝ)] with y h hy Q
    hQ
  let P := smoothShiftedSupport y Q
  have hmem (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p : ℝ) ≤ y ∧ ∃ q ∈ Q, q ∣ p - 1 := by
    obtain ⟨q, hq, hF⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hy', hp'⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hF).1
    exact
      ⟨hp', (Nat.le_floor_iff (zero_le_one.trans hy.le)).mp hy', q, hq, (Finset.mem_filter.mp hF).2⟩
  refine ⟨P, fun p hp ↦ ⟨(hmem p hp).1, (hmem p hp).2.1⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, hpy, q, hq, hd⟩ := hmem p hp
    exact shifted_smooth_of_factor hy hpy (hQ q hq).1 hd (hQ q hq).2.1 (hQ q hq).2.2
  · have hlo :
      y / (2 * Real.log y) * (∑ q ∈ Q, (q : ℝ)⁻¹) ≤
        ∑ q ∈ Q, ((shiftedPrimeFiber y q).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q hq ↦ h q (hQ q hq).1.pos (hQ q hq).2.2
    have hup : (∑ q ∈ Q, (shiftedPrimeFiber y q).card) ≤ P.card * 4 := by
      rw [smooth_shifted_incidence]
      calc
        _ ≤ ∑ _p ∈ P, (4 : ℕ) :=
          Finset.sum_le_sum fun p hp ↦
            shifted_smooth_fiber_card hy (hmem p hp).1 (hmem p hp).2.1 Q
              (fun q hq ↦ ⟨(hQ q hq).1, (hQ q hq).2.1⟩)
        _ = _ := Finset.sum_const_nat (fun _ _ ↦ rfl)
    have hu : (∑ q ∈ Q, ((shiftedPrimeFiber y q).card : ℝ)) ≤ (P.card : ℝ) * 4 := by
      exact_mod_cast hup
    have hfin := hlo.trans hu
    have he :
      y / (2 * Real.log y) * (∑ q ∈ Q, (q : ℝ)⁻¹) =
        4 * ((1 / 8 : ℝ) * (y / Real.log y) * (∑ q ∈ Q, (q : ℝ)⁻¹)) := by
      ring
    rw [he, mul_comm 4] at hfin
    exact le_of_mul_le_mul_right hfin (by norm_num only)

/-- The summand of the logarithmic Mangoldt sum supported on nonprime indices. -/
private noncomputable def nonprimeLogMangoldt (n : ℕ) : ℝ :=
  (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / ((n : ℝ) * Real.log n)

/-- The restriction to nonprimes is summable by comparison with the
reciprocal-weighted Mangoldt sum at modulus one. -/
private theorem nonprime_log_mangoldt_summable : Summable nonprimeLogMangoldt := by
  let g (n : ℕ) := (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ)
  have hg : Summable g := by
    have he := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    apply he.congr
    intro n
    have h : (n : ZMod 1) = 0 := Subsingleton.elim _ _
    have hm : n ∈ {n : ℕ | (n : ZMod 1) = 0} := h
    simp only [g, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem hm]
  refine (hg.mul_left 2).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · exact
      div_nonneg (ite_nonneg le_rfl ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  · rw [nonprimeLogMangoldt]
    by_cases hn : 2 ≤ n
    · have hlog : (1 / 2 : ℝ) ≤ Real.log n :=
        (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hn))
      have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le hn)
      rw [← div_div]
      refine (div_le_iff₀ (half_pos zero_lt_one |>.trans_le hlog)).mpr ?_
      change g n ≤ 2 * g n * Real.log n
      have hg₀ : 0 ≤ g n :=
        div_nonneg (ite_nonneg le_rfl ArithmeticFunction.vonMangoldt_nonneg) hn₀.le
      nlinarith only [mul_nonneg hg₀ (sub_nonneg.mpr hlog)]
    · have hn' := Nat.le_of_lt_succ (Nat.lt_of_not_ge hn)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn' with h | h
      · subst n
        simp only [g, Nat.cast_zero, zero_mul, div_zero, mul_zero, le_refl]
      · subst n
        simp only [g, Nat.cast_one, Real.log_one, mul_zero, div_zero, Nat.not_prime_one, ite_false,
          ArithmeticFunction.vonMangoldt_apply_one, zero_div, le_refl]

/-- The nonprime corrections converge as the real cutoff tends to infinity. -/
private theorem nonprime_prefix_tendsto :
    Filter.Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, nonprimeLogMangoldt n) Filter.atTop
      (nhds (∑' n, nonprimeLogMangoldt n)) := by
  have hf := (Filter.tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ))
  refine (nonprime_log_mangoldt_summable.hasSum.tendsto_sum_nat.comp hf).congr fun x ↦ ?_
  change (∑ n ∈ Finset.range (⌊x⌋₊ + 1), nonprimeLogMangoldt n) = _
  have he : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_insert, Finset.mem_Ioc]
    exact
      ⟨fun hn ↦ (Nat.eq_zero_or_pos n).imp_right (fun hp ↦ ⟨hp, hn⟩), fun h ↦
        h.elim (fun h ↦ h.symm ▸ Nat.zero_le _) And.right⟩
  rw [he,
    Finset.sum_insert
      (by simp only [Finset.mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true])]
  simp only [nonprimeLogMangoldt, Nat.cast_zero, zero_mul, div_zero, zero_add]

/-- Split the logarithmic Mangoldt sum into prime reciprocals and nonprime corrections. -/
private theorem prime_recip_prefix_split (x : ℝ) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) + ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, nonprimeLogMangoldt n := by
  have hset : Nat.primesLE ⌊x⌋₊ = (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  rw [hset, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp only [hp, ite_true, nonprimeLogMangoldt, zero_div, add_zero,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [div_mul_eq_div_div_swap, div_self (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)).ne',
      one_div]
  · simp only [hp, ite_false, nonprimeLogMangoldt, zero_add]

/-- The prime reciprocal prefix minus `log (log x)` has a finite limit.
Subtract the convergent nonprime correction from the Mangoldt estimate. -/
private theorem prime_recip_prefix_tendsto :
    ∃ c : ℝ,
      Filter.Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x))
        Filter.atTop (nhds c) := by
  refine
    ⟨_,
      ((Arithmetic.tendsto_mangoldtLogSum_constant PrimeSums.psiSecondOrderBound_unconditional).sub
            nonprime_prefix_tendsto).congr
        ?_⟩
  intro x
  rw [prime_recip_prefix_split]
  ring

/-- Mertens' reciprocal-prime prefix gives an eventual upper bound by
`log (log H)` plus a constant, uniformly over natural cutoffs. -/
public theorem prime_recip_prefix_eventually_le :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ H : ℕ in Filter.atTop,
          (∑ p ∈ (Finset.range (H + 1)).filter Nat.Prime, (1 : ℝ) / p) ≤
            Real.log (Real.log H) + C := by
  obtain ⟨c, hc⟩ := prime_recip_prefix_tendsto
  refine ⟨|c| + 1, add_nonneg (abs_nonneg _) zero_le_one, ?_⟩
  have he := hc.eventually (eventually_lt_nhds (lt_add_of_pos_right c zero_lt_one))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually he] with H hH
  have hset : Nat.primesLE H = (Finset.range (H + 1)).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  simp only [Nat.floor_natCast, hset, ← one_div] at hH
  linarith only [hH, le_abs_self c]

/-- The difference of logarithmic main terms for these two powers is `log (4/3)`. -/
private theorem prime_recip_power_log {y : ℝ} (hy : 1 < y) :
    Real.log (Real.log (y ^ (1 / 3 : ℝ))) - Real.log (Real.log (y ^ (1 / 4 : ℝ))) =
      Real.log (4 / 3 : ℝ) := by
  have hy₀ := zero_lt_one.trans hy
  have hlog := (Real.log_pos hy).ne'
  rw [Real.log_rpow hy₀, Real.log_rpow hy₀, Real.log_mul (by norm_num only) hlog,
    Real.log_mul (by norm_num only) hlog]
  rw [show
      Real.log (1 / 3 : ℝ) + Real.log (Real.log y) -
          (Real.log (1 / 4 : ℝ) + Real.log (Real.log y)) =
        Real.log (1 / 3 : ℝ) - Real.log (1 / 4 : ℝ)
      by ring,
    ← Real.log_div (by norm_num only) (by norm_num only)]
  congr 1
  norm_num only

/-- Eventually the primes between the two powers of `y` have reciprocal
mass at least half the difference of the logarithmic main terms. -/
private theorem prime_recip_band_eventually :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∃ Q : Finset ℕ,
        (∀ q ∈ Q, q.Prime ∧ y ^ (1 / 4 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ^ (1 / 3 : ℝ)) ∧
          Real.log (4 / 3 : ℝ) / 2 ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := by
  obtain ⟨c, h⟩ := prime_recip_prefix_tendsto
  let E (x : ℝ) := (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x)
  change Filter.Tendsto E Filter.atTop (nhds c) at h
  have h₀ :
    Filter.Tendsto (fun y : ℝ ↦ E (y ^ (1 / 3 : ℝ)) - E (y ^ (1 / 4 : ℝ))) Filter.atTop
      (nhds 0) := by
    simpa only [sub_self, Function.comp_apply] using
      ((h.comp (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 1 / 3))).sub
        (h.comp (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 1 / 4))))
  have hpos := Real.log_pos (by norm_num only : (1 : ℝ) < 4 / 3)
  have hh := h₀.eventually (eventually_gt_nhds (neg_lt_zero.mpr (half_pos hpos)))
  filter_upwards [hh, Filter.eventually_gt_atTop (1 : ℝ)] with y he hy
  let u := y ^ (1 / 4 : ℝ)
  let v := y ^ (1 / 3 : ℝ)
  let Q := Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u⌋₊
  have huv : u ≤ v := Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num only)
  have hv₀ : 0 ≤ v := Real.rpow_nonneg (zero_lt_one.trans hy).le _
  have hsub : Nat.primesLE ⌊u⌋₊ ⊆ Nat.primesLE ⌊v⌋₊ := fun p hp ↦
    let h := Nat.mem_primesLE.mp hp
    Nat.mem_primesLE.mpr ⟨h.1.trans (Nat.floor_le_floor huv), h.2⟩
  refine ⟨Q, ?_, ?_⟩
  · intro q hq
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hfloor, hqprime⟩ := Nat.mem_primesLE.mp hm
    exact
      ⟨hqprime,
        (Nat.lt_of_floor_lt (Nat.lt_of_not_ge (fun h ↦ hn (Nat.mem_primesLE.mpr ⟨h, hqprime⟩)))).le,
        (Nat.le_floor_iff hv₀).mp hfloor⟩
  · have hs := Finset.sum_sdiff hsub (f := fun p : ℕ ↦ (p : ℝ)⁻¹)
    have hl := prime_recip_power_log hy
    change -(Real.log (4 / 3 : ℝ) / 2) < E v - E u at he
    dsimp only [E] at he
    change Real.log (Real.log v) - Real.log (Real.log u) = _ at hl
    change (∑ p ∈ Q, (p : ℝ)⁻¹) + _ = _ at hs
    linarith only [he, hs, hl]

/-- GRH supplies at least `log(4/3) * (y / log y) / 16` primes up to
each sufficiently large `y` whose predecessors are `y^(3/4)`-smooth.
Use the reciprocal mass of the primes between `y^(1/4)` and `y^(1/3)`
and the progression counts at these moduli. -/
public theorem larsen_smooth_primes_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∃ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) ∧
          (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ (3 / 4 : ℝ)) ∧
          (Real.log (4 / 3 : ℝ) / 16) * (y / Real.log y) ≤ P.card := by
  filter_upwards [larsen_smooth_supply_of_band hG, prime_recip_band_eventually,
    Filter.eventually_gt_atTop (1 : ℝ)] with y hf hb hy
  obtain ⟨Q, hQ, hrec⟩ := hb
  obtain ⟨P, hp, hs, hcount⟩ := hf Q hQ
  refine ⟨P, hp, hs, ?_⟩
  have hnonneg := div_nonneg (zero_lt_one.trans hy).le (Real.log_pos hy).le
  have h := mul_le_mul_of_nonneg_left hrec (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 8) hnonneg)
  exact (le_of_eq (by ring)).trans (h.trans hcount)

/-- Under GRH there are fixed positive constants `κ` and `η₀` such that
every choice of `0 < η ≤ η₀` and `ε > 0` admits, for all large `y`,
a supply of at least `η * y / log y` primes in `(2κy,y]` avoiding an
arbitrary excluded index. Their predecessors are `y^(3/4)`-smooth and
the Carmichael exponent of their product is at most `exp (ε * y / log y)`.
The trimming theorem transfers the untrimmed supply to Larsen's setup. -/
public theorem larsen_smooth_products_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) :
    ∃ κ η₀ : ℝ,
      0 < κ ∧
        0 < η₀ ∧
        ∀ η : ℝ,
          0 < η →
            η ≤ η₀ →
            ∀ ε : ℝ,
              0 < ε →
                ∀ᶠ y : ℝ in Filter.atTop,
                  ∀ e : ℕ,
                    ∃ P : Finset ℕ,
                      e ∉ P ∧
                        η * (y / Real.log y) ≤ P.card ∧
                        (∀ p ∈ P, p.Prime ∧ 2 * κ * y < (p : ℝ) ∧ (p : ℝ) ≤ y) ∧
                        (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ (3 / 4 : ℝ)) ∧
                        (ArithmeticFunction.carmichael (P.prod id) : ℝ) ≤
                          Real.exp (ε * (y / Real.log y)) := by
  let b : ℝ := Real.log (4 / 3) / 16
  have hb : 0 < b := div_pos (Real.log_pos (by norm_num only)) (by norm_num only)
  refine ⟨b / 64, b / 2, div_pos hb (by norm_num only), half_pos hb, ?_⟩
  intro η _ hη ε hε
  have ht :=
    larsen_smooth_primes_trim_eventually (a := 3 / 4) (by norm_num only) (by norm_num only) hb
      (div_pos hb (by norm_num only)) le_rfl hε
  filter_upwards [larsen_smooth_primes_of_GRH hG, ht, Filter.eventually_gt_atTop (1 : ℝ)] with y
    hsup htrim hy e
  obtain ⟨S, hS, hsm, hcard⟩ := hsup
  obtain ⟨P, _, he, hp, hr, hs, hex⟩ := htrim S hS hsm hcard e
  have hnonneg := div_nonneg (zero_lt_one.trans hy).le (Real.log_pos hy).le
  exact ⟨P, he, (mul_le_mul_of_nonneg_right hη hnonneg).trans hp, hr, hs, hex⟩

end PseudoPrime.AnalyticNumberTheory.AGP
