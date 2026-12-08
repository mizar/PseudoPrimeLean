/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveVariation
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimeSubsetReciprocal
import Mathlib.Analysis.PSeries

/-! # The global remainder of the Selberg parameter main term -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The unmarked local factor, including the number of assignments,
has leading reciprocal weight `k/p`. The excess is a square-reciprocal
weight, which can be summed without changing the harmonic exponent. -/
private theorem unmarked_factor_le {p w k : ℝ} (h1 : 1 ≤ w) (hw : w ≤ k) (hp : 2 * k < p) :
    w * (p + w - 2) / (p - w) ^ 2 ≤ k / p + 12 * k ^ 2 / p ^ 2 := by
  have hk : 0 ≤ k := zero_le_one.trans (h1.trans hw)
  have hw0 : 0 ≤ w := zero_le_one.trans h1
  have hp0 : 0 < p := (mul_nonneg (by norm_num only) hk).trans_lt hp
  have hd : 0 < p - w := by linarith only [hp, hw, hk]
  have hd2 : p ^ 2 ≤ 4 * (p - w) ^ 2 := by
    have hh : p ≤ 2 * (p - w) := by linarith only [hp, hw]
    have hh' := pow_le_pow_left₀ hp0.le hh 2
    nlinarith only [hh']
  have hwp : w * p ≤ k * p := mul_le_mul_of_nonneg_right hw hp0.le
  have h3 : p * (p + w - 2) ≤ (p - w) ^ 2 + 3 * k * p := by
    nlinarith only [hwp, sq_nonneg w, hp0.le]
  have hx : (p + w - 2) / (p - w) ^ 2 ≤ 1 / p + 12 * k / p ^ 2 := by
    have hds := pow_pos hd 2
    have hfirst : (p + w - 2) / (p - w) ^ 2 ≤ 1 / p + (3 * k) / (p - w) ^ 2 := by
      apply (div_le_iff₀ hds).mpr
      rw [add_mul, div_mul_cancel₀ _ hds.ne', div_mul_eq_mul_div, one_mul]
      calc
        _ ≤ ((p - w) ^ 2 + 3 * k * p) / p :=
          (le_div_iff₀ hp0).mpr
            (by
              rw [mul_comm _ p]; exact h3)
        _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hp0.ne']
    refine hfirst.trans (add_le_add (le_refl _) ?_)
    apply (div_le_div_iff₀ hds (pow_pos hp0 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hd2 (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hk)]
  calc
    _ = w * ((p + w - 2) / (p - w) ^ 2) := by rw [mul_div_assoc]
    _ ≤ k * ((p + w - 2) / (p - w) ^ 2) :=
      mul_le_mul_of_nonneg_right hw (div_nonneg (by linarith only [hp, hw, h1]) (sq_nonneg _))
    _ ≤ k * (1 / p + 12 * k / p ^ 2) := mul_le_mul_of_nonneg_left hx hk
    _ = _ := by ring

/-- At a marked prime, every changed assignment contributes one. After
normalization its coefficient is bounded by the summable log-square weight. -/
private theorem marked_factor_le {p w k : ℝ} (h1 : 1 ≤ w) (hw : w ≤ k) (hp : 2 * k < p) :
    w * (w - 1) * Real.log p / (p - w) ^ 2 ≤ 4 * k ^ 2 * (Real.log p / p ^ 2) := by
  have hk : 0 ≤ k := zero_le_one.trans (h1.trans hw)
  have hp1 : 1 ≤ p := by linarith only [hp, hw, h1]
  have hd : 0 < p - w := by linarith only [hp, hw, hk]
  have hlog := Real.log_nonneg hp1
  have hnum : w * (w - 1) ≤ k ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hw (by linarith only [hw]) (sub_nonneg.mpr h1) hk
  have hh : p ≤ 2 * (p - w) := by linarith only [hp, hw]
  have hd2 : p ^ 2 ≤ 4 * (p - w) ^ 2 := by
    have hh' := pow_le_pow_left₀ (zero_le_one.trans hp1) hh 2
    nlinarith only [hh']
  rw [show 4 * k ^ 2 * (Real.log p / p ^ 2) = (k ^ 2 * Real.log p) / (p ^ 2 / 4) by ring]
  exact
    div_le_div₀ (mul_nonneg (sq_nonneg _) hlog) (mul_le_mul_of_nonneg_right hnum hlog)
      (div_pos (pow_pos (zero_lt_one.trans_le hp1) _) (by norm_num only)) (by linarith only [hd2])

/-- The log-square reciprocal weight of a marked prime is summable even
when summed over all positive integers. Compare with the exponent `3/2`. -/
public theorem log_div_sq_summable : Summable fun p : ℕ ↦ Real.log p / (p : ℝ) ^ 2 := by
  apply
    Summable.of_nonneg_of_le (fun p ↦ div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg (p : ℝ))) _
      (((Real.summable_nat_rpow (p := -3 / 2)).mpr (by norm_num only)).mul_left (2 : ℝ))
  intro p
  by_cases hp : p = 0
  · rw [hp, Nat.cast_zero, Real.log_zero, zero_div, Real.zero_rpow (by norm_num only), mul_zero]
  · have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    calc
      _ ≤ ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / (p : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (Real.log_le_rpow_div hp0.le (by norm_num only)) (sq_nonneg _)
      _ = 2 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hp0]
        congr 1
        norm_num only

/-- After grouping the row errors by their total squarefree product,
the remaining sum over prime sets and a marked prime is at most a
constant times `(1 + log R)^k`. The constant is uniform in the actual
root counts, which may vary with the affine family and the prime. -/
public theorem maynard_marked_prime_sets_le (k : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (P : Finset ℕ) (ω : ℕ → ℕ) (R : ℕ),
          (∀ p ∈ P, p.Prime ∧ 1 ≤ ω p ∧ ω p ≤ k ∧ 2 * k < p) →
            1 ≤ R →
            (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R,
                ∑ p ∈ S,
                  ((ω p : ℝ) * (ω p - 1) * Real.log p / ((p : ℝ) - ω p) ^ 2) *
                    ∏ q ∈ S.erase p, ((ω q : ℝ) * ((q : ℝ) + ω q - 2) / ((q : ℝ) - ω q) ^ 2)) ≤
              C * (1 + Real.log R) ^ k := by
  let v (p : ℕ) := 4 * (k : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2)
  let c (p : ℕ) := 12 * (k : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2)
  let w (p : ℕ) := (k : ℝ) / p + c p
  have hv (p : ℕ) : 0 ≤ v p :=
    mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _))
      (div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _))
  have hc (p : ℕ) : 0 ≤ c p :=
    mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (div_nonneg zero_le_one (sq_nonneg _))
  have hw (p : ℕ) : 0 ≤ w p :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hc p)
  have hvs : Summable v := log_div_sq_summable.mul_left _
  have hcs : Summable c := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  refine
    ⟨(∑' p, v p) * Real.exp (∑' p, c p), mul_nonneg (tsum_nonneg hv) (Real.exp_nonneg _),
      fun P ω R hP hR ↦ ?_⟩
  have hl (p : ℕ) (hp : p ∈ P) : 1 ≤ (ω p : ℝ) ∧ (ω p : ℝ) ≤ k ∧ 2 * (k : ℝ) < p := by
    obtain ⟨_, h1, hk, h2⟩ := hP p hp
    exact ⟨Nat.one_le_cast.mpr h1, Nat.cast_le.mpr hk, by exact_mod_cast h2⟩
  calc
    _ ≤ ∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∑ p ∈ S, v p * ∏ q ∈ S.erase p, w q := by
      refine Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun p hp ↦ ?_
      have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      obtain ⟨h1, hk, h2⟩ := hl p (hSP hp)
      refine mul_le_mul (marked_factor_le h1 hk h2) (Finset.prod_le_prod₀ ?_ ?_) ?_ (hv p)
      · intro q hq
        obtain ⟨h1', hk', h2'⟩ := hl q (hSP (Finset.mem_erase.mp hq).2)
        exact
          div_nonneg (mul_nonneg (zero_le_one.trans h1') (by linarith only [h1', hk', h2']))
            (sq_nonneg _)
      · intro q hq
        obtain ⟨h1', hk', h2'⟩ := hl q (hSP (Finset.mem_erase.mp hq).2)
        simpa only [w, c, div_eq_mul_inv, one_mul] using unmarked_factor_le h1' hk' h2'
      · exact
          Finset.prod_nonneg fun q hq ↦ by
            obtain ⟨h1', hk', h2'⟩ := hl q (hSP (Finset.mem_erase.mp hq).2)
            exact
              div_nonneg (mul_nonneg (zero_le_one.trans h1') (by linarith only [h1', hk', h2']))
                (sq_nonneg _)
    _ ≤ (∑ p ∈ P, v p) * (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∏ q ∈ S, w q) :=
      Arithmetic.prime_subset_marked_le P (fun p hp ↦ (hP p hp).1.pos) R v w (fun p _ ↦ hv p)
        (fun p _ ↦ hw p)
    _ ≤ _ := by
      rw [mul_assoc]
      exact
        mul_le_mul (hvs.sum_le_tsum _ (fun p _ ↦ hv p))
          (Arithmetic.prime_subset_corrected_le P (fun p hp ↦ (hP p hp).1) hR k c hc hcs)
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun q _ ↦ hw q) (tsum_nonneg hv)

/-- The normalized row budget obtained after separating one marked prime.
The two root-count denominators from the coefficient transform are
distributed over the primes, including the marked one. -/
@[expose]
public noncomputable def maynardRowBudget (ω : ℕ → ℕ) (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S,
    (((ω p : ℝ) - 1) * Real.log p / ((p : ℝ) - ω p) ^ 2) *
      ∏ q ∈ S.erase p, (((q : ℝ) + ω q - 2) / ((q : ℝ) - ω q) ^ 2)

/-- Counting all assignments multiplies the row budget by one root
multiplicity per prime. Moving each multiplicity into the corresponding
factor gives the marked-prime sum used in the uniform estimate. -/
private theorem maynard_row_budget_mul_count (ω : ℕ → ℕ) (S : Finset ℕ) :
    (∏ p ∈ S, (ω p : ℝ)) * maynardRowBudget ω S =
      ∑ p ∈ S,
        ((ω p : ℝ) * (ω p - 1) * Real.log p / ((p : ℝ) - ω p) ^ 2) *
          ∏ q ∈ S.erase p, ((ω q : ℝ) * ((q : ℝ) + ω q - 2) / ((q : ℝ) - ω q) ^ 2) := by
  classical
  rw [maynardRowBudget, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mul_prod_erase S (fun q ↦ (ω q : ℝ)) hp]
  simp only [div_eq_mul_inv]
  have h :
    (∏ q ∈ S.erase p, (ω q : ℝ)) *
        ∏ q ∈ S.erase p, (((q : ℝ) + ω q - 2) * (((q : ℝ) - ω q) ^ 2)⁻¹) =
      ∏ q ∈ S.erase p, (ω q : ℝ) * ((q : ℝ) + ω q - 2) * (((q : ℝ) - ω q) ^ 2)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [← h]
  ac_rfl

/-- The actual root-count multiplicity of a fibre with a prescribed
squarefree product. The count is the product of the numbers of root
residues at its primes. -/
private theorem maynard_fibre_card {ι : Type*} [Fintype ι] (A B : ι → ℕ)
    (hAB : ∀ i, (A i).Coprime (B i)) {W R n : ℕ} (hn : Squarefree n) (hnR : n ≤ R)
    (hW : W.Coprime n) (hp : ∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) :
    (((maynardAffineInput A B W R).filter fun r ↦ (∏ i, r i) = n).card : ℝ) =
      ∏ p ∈ n.primeFactors, (affineSieveRootCount Finset.univ A B p : ℝ) := by
  classical
  let J (p : ↥n.primeFactors) := sievePrimeChoices Finset.univ A B p.val
  have h := sum_maynard_product_fibre A B hAB hn hnR hW hp (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, Nat.cast_prod] at h
  rw [h]
  have hh (p : ↥n.primeFactors) : (J p).card = affineSieveRootCount Finset.univ A B p.val :=
    sieve_prime_choices_card Finset.univ A B (Nat.mem_primeFactors.mp p.property).1
      (fun i _ ↦ hAB i)
  change (∏ p : ↥n.primeFactors, ((J p).card : ℝ)) = _
  simp only [hh]
  exact Finset.prod_coe_sort _ (fun p : ℕ ↦ (affineSieveRootCount Finset.univ A B p : ℝ))

/-- The product, cutoff and modulus restrictions inherited from an
actual input, together with positivity of its local root counts. -/
private theorem maynard_budget_input_data {ι : Type*} [Fintype ι] {A B r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) (hAB : ∀ i, (A i).Coprime (B i)) :
    let n := ∏ i, r i
    let ω := affineSieveRootCount Finset.univ A B
    Squarefree n ∧
      n ≤ R ∧
      W.Coprime n ∧
      ∀ p ∈ n.primeFactors, p.Prime ∧ 1 ≤ ω p ∧ ω p ≤ Fintype.card ι ∧ 2 * Fintype.card ι < p := by
  classical
  intro n ω
  obtain ⟨_, hn, hnR, hp, hW⟩ := Finset.mem_filter.mp hr
  refine ⟨hn, hnR, Nat.coprime_prod_right_iff.mpr (fun i _ ↦ (hW i).1), ?_⟩
  intro p hp'
  have hpp := (Nat.mem_primeFactors.mp hp').1
  obtain ⟨i, _, hi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hp')
  have hi' :=
    Nat.mem_primeFactors.mpr ⟨hpp, hi, Finset.prod_ne_zero_iff.mp hn.ne_zero i (Finset.mem_univ i)⟩
  have hc := sieve_prime_choices_card Finset.univ A B hpp (fun i _ ↦ hAB i)
  have hle := affine_sieve_root_count_le Finset.univ A B hpp (fun i _ ↦ hAB i)
  rw [Finset.card_univ] at hle
  have hpos : 0 < (sievePrimeChoices Finset.univ A B p).card :=
    Finset.card_pos.mpr ⟨i, maynard_input_prime_choice hr hi'⟩
  rw [hc] at hpos
  exact ⟨hpp, hpos, hle, hp p hp'⟩

/-- The sum of normalized row budgets over the concrete input tuples
has the harmonic exponent of the number of forms. The factoring by total
product uses the exact multiplicity of each nonempty assignment fibre. -/
public theorem maynard_row_budget_total {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (W R : ℕ),
          (∀ i, (A i).Coprime (B i)) →
            1 ≤ R →
              let ω := affineSieveRootCount Finset.univ A B
              (∑ r ∈ maynardAffineInput A B W R, maynardRowBudget ω (∏ i, r i).primeFactors) ≤
                C * (1 + Real.log R) ^ Fintype.card ι := by
  classical
  let k := Fintype.card ι
  obtain ⟨C, hC, hmain⟩ := maynard_marked_prime_sets_le k
  refine ⟨C, hC, fun A B W R hAB hR ↦ ?_⟩
  intro ω
  let P := (Finset.Icc 1 R).filter fun p ↦ p.Prime ∧ 1 ≤ ω p ∧ ω p ≤ k ∧ 2 * k < p
  let T := P.powerset.filter fun Q ↦ (∏ p ∈ Q, p) ≤ R
  let S := maynardAffineInput A B W R
  let g (r : ι → ℕ) := (∏ i, r i).primeFactors
  have hp (p : ℕ) (h : p ∈ P) := (Finset.mem_filter.mp h).2
  have hmaps (r : ι → ℕ) (hr : r ∈ S) : g r ∈ T := by
    obtain ⟨hn, hnR, _, hl⟩ := maynard_budget_input_data hr hAB
    apply Finset.mem_filter.mpr
    refine
      ⟨Finset.mem_powerset.mpr (fun p hp' ↦ ?_),
        (Nat.prod_primeFactors_of_squarefree hn).le.trans hnR⟩
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp'
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpp.pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) hd).trans hnR⟩,
          hl p hp'⟩
  have hnon (Q : Finset ℕ) (hQ : Q ⊆ P) : 0 ≤ (∏ p ∈ Q, (ω p : ℝ)) * maynardRowBudget ω Q := by
    apply mul_nonneg (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg (ω p))
    refine Finset.sum_nonneg fun p hp' ↦ mul_nonneg ?_ (Finset.prod_nonneg fun q hq ↦ ?_)
    · exact
        div_nonneg
          (mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr (hp p (hQ hp')).2.1))
            (Real.log_natCast_nonneg p))
          (sq_nonneg _)
    · have hq' := hp q (hQ (Finset.mem_erase.mp hq).2)
      have hω : (1 : ℝ) ≤ ω q := Nat.one_le_cast.mpr hq'.2.1
      have hprime : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq'.1.pos
      exact div_nonneg (by linarith only [hω, hprime]) (sq_nonneg _)
  change (∑ r ∈ S, maynardRowBudget ω (g r)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (maynardRowBudget ω)]
  calc
    _ ≤ ∑ Q ∈ T, (∏ p ∈ Q, (ω p : ℝ)) * maynardRowBudget ω Q := by
      refine Finset.sum_le_sum fun Q hQ ↦ ?_
      let U := S.filter fun r ↦ g r = Q
      change (∑ r ∈ U, maynardRowBudget ω Q) ≤ _
      by_cases he : U.Nonempty
      · obtain ⟨r, hrU⟩ := he
        obtain ⟨hr, hrQ⟩ := Finset.mem_filter.mp hrU
        obtain ⟨hn, hnR, hw, hh⟩ := maynard_budget_input_data hr hAB
        have hu : U = S.filter (fun s ↦ (∏ i, s i) = ∏ i, r i) := by
          ext s
          simp only [U, Finset.mem_filter]
          refine and_congr_right fun hs ↦ ?_
          have hn' := (maynard_budget_input_data hs hAB).1
          rw [← hrQ]
          refine ⟨fun h ↦ ?_, fun h ↦ congrArg Nat.primeFactors h⟩
          exact
            (Nat.prod_primeFactors_of_squarefree hn').symm.trans
              ((congrArg (fun Q : Finset ℕ ↦ ∏ p ∈ Q, p) h).trans
                (Nat.prod_primeFactors_of_squarefree hn))
        have hm : (U.card : ℝ) = ∏ p ∈ Q, (ω p : ℝ) := by
          rw [hu, maynard_fibre_card A B hAB hn hnR hw (fun p hp ↦ (hh p hp).2.2.2)]
          exact congrArg (fun Q : Finset ℕ ↦ ∏ p ∈ Q, (ω p : ℝ)) hrQ
        rw [Finset.sum_const, nsmul_eq_mul, hm]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
        exact hnon Q (Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1)
    _ ≤ _ := by
      simp only [maynard_row_budget_mul_count]
      exact hmain P ω R hp hR

/-- Dividing by the square of the common denominator distributes it
between the marked prime and the remaining primes in the row. -/
private theorem normalized_row_budget (ω : ℕ → ℕ) (n : ℕ) (hω : ∀ p ∈ n.primeFactors, ω p ≤ p)
    (u : ℝ) :
    (∑ p ∈ n.primeFactors,
          (u * Real.log p) *
            (((ω p : ℝ) - 1) * ∏ q ∈ n.primeFactors.erase p, ((q : ℝ) + ω q - 2))) /
        (sieveLocalDenom ω n : ℝ) ^ 2 =
      u * maynardRowBudget ω n.primeFactors := by
  classical
  rw [Finset.sum_div, maynardRowBudget, Finset.mul_sum, sieveLocalDenom, Nat.cast_prod]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hcast (q : ℕ) (hq : q ∈ n.primeFactors) : ((q - ω q : ℕ) : ℝ) = (q : ℝ) - ω q :=
    Nat.cast_sub (hω q hq)
  rw [← Finset.mul_prod_erase _ (fun q ↦ ((q - ω q : ℕ) : ℝ)) hp, mul_pow, ← Finset.prod_pow]
  have hleft :
    ((∏ q ∈ n.primeFactors.erase p, ((q : ℝ) + ω q - 2)) /
        (∏ q ∈ n.primeFactors.erase p, ((q - ω q : ℕ) : ℝ) ^ 2)) =
      ∏ q ∈ n.primeFactors.erase p, (((q : ℝ) + ω q - 2) / ((q : ℝ) - ω q) ^ 2) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hcast q (Finset.mem_erase.mp hq).2]
  rw [← hleft, hcast p hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- The normalized residue of freezing the profile in a fixed-product
row. The profile variation contributes a single reciprocal logarithm,
and the remaining weights are exactly the row budget. -/
public theorem maynard_normalized_fibre_error {ι : Type*} [Fintype ι] :
    ∃ C : NNReal,
      ∀ ⦃A B r : ι → ℕ⦄ ⦃W R : ℕ⦄,
        (∀ i, (A i).Coprime (B i)) →
          1 < R →
            r ∈ maynardAffineInput A B W R →
              let n := ∏ i, r i
              let ω := affineSieveRootCount Finset.univ A B
              |∑ s ∈ maynardAffineInput A B W R with (∏ i, s i) = n,
                      (maynardLogSample R s - maynardLogSample R r) *
                        ∏ p ∈ n.primeFactors, maynardPrimeRow r s p| /
                  (sieveLocalDenom ω n : ℝ) ^ 2 ≤
                ((C : ℝ) / Real.log R) * maynardRowBudget ω n.primeFactors := by
  obtain ⟨C, hC⟩ := maynard_sample_fibre_error (ι := ι)
  refine ⟨C, fun A B r W R hAB hR hr ↦ ?_⟩
  intro n ω
  have hω (p : ℕ) (hp : p ∈ n.primeFactors) : ω p ≤ p := by
    have h := (maynard_budget_input_data hr hAB).2.2.2 p hp
    exact h.2.2.1.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h.2.2.2.le)
  rw [← normalized_row_budget ω n hω]
  exact div_le_div_of_nonneg_right (hC hAB hR hr) (sq_nonneg _)

/-- The total all-parameter main term differs from the frozen diagonal
by a single reciprocal logarithm, with a constant depending only on the
index type. This is the finite quantitative remainder before evaluating
the diagonal sum as an integral. -/
public theorem maynard_param_main_diagonal_error {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (W v R Y : ℕ),
          (∀ i, (A i).Coprime (B i)) →
            1 < R →
              let S := maynardAffineInput A B W R
              let D := maynardDivisorTuples S R
              let coeff := maynardAffineCoeff A B W R
              let y := maynardLogSample R
              let ω := affineSieveRootCount Finset.univ A B
              |(∑ d ∈ D,
                      ∑ e ∈ D,
                        coeff d * coeff e *
                          ((tuplePairRoot Finset.univ A B d e W v).elim 0
                            (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) -
                    ∑ r ∈ S, ((Y : ℝ) / W) * (y r ^ 2 / sieveLocalDenom ω (∏ i, r i))| ≤
                ((Y : ℝ) / W) * (C * ((1 + Real.log R) ^ Fintype.card ι) / Real.log R) := by
  classical
  obtain ⟨C, hC⟩ := maynard_normalized_fibre_error (ι := ι)
  obtain ⟨K, hK, htotal⟩ := maynard_row_budget_total (ι := ι)
  refine ⟨(C : ℝ) * K, mul_nonneg C.coe_nonneg hK, fun A B W v R Y hAB hR ↦ ?_⟩
  intro S D coeff y ω
  rw [maynard_param_main_rows A B W v R Y, ← Finset.sum_sub_distrib]
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hR.le)
  have hY : 0 ≤ (Y : ℝ) / W := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let F := (Y : ℝ) / W * ((C : ℝ) / Real.log R)
  have hF : 0 ≤ F := mul_nonneg hY (div_nonneg C.coe_nonneg hlog)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ S, F * maynardRowBudget ω (∏ i, r i).primeFactors := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      let n := ∏ i, r i
      let U := S.filter fun s ↦ (∏ i, s i) = n
      let d := (sieveLocalDenom ω n : ℝ)
      let E := ∑ s ∈ U, (y s - y r) * ∏ p ∈ n.primeFactors, maynardPrimeRow r s p
      have hE : |E| / d ^ 2 ≤ (C : ℝ) / Real.log R * maynardRowBudget ω n.primeFactors :=
        hC hAB hR hr
      have hsplit : (∑ s ∈ U, y s * ∏ p ∈ n.primeFactors, maynardPrimeRow r s p) = y r * d + E :=
        maynard_input_row_split hAB hr y
      have hd : 0 < d :=
        Nat.cast_pos.mpr
          (sieve_local_denom_pos ω fun p hp ↦ by
            have h := (maynard_budget_input_data hr hAB).2.2.2 p hp
            exact
              h.2.2.1.trans_lt
                (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) h.2.2.2))
      have hy : |y r| ≤ 1 := by
        have h := (maynard_budget_input_data hr hAB).1.ne_zero
        refine maynard_profile_abs_le fun i ↦ div_nonneg (Real.log_nonneg ?_) hlog
        exact
          Nat.one_le_cast.mpr
            (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)))
      change
        |(Y : ℝ) / W * (y r / d ^ 2) *
                (∑ s ∈ U, y s * ∏ p ∈ n.primeFactors, maynardPrimeRow r s p) -
              (Y : ℝ) / W * (y r ^ 2 / d)| ≤
          _
      have hdiag : (Y : ℝ) / W * (y r / d ^ 2) * (y r * d) = (Y : ℝ) / W * (y r ^ 2 / d) := by
        have hcan : (y r / d ^ 2) * d = y r / d := by
          rw [pow_two, div_mul_eq_mul_div]
          exact mul_div_mul_right _ _ hd.ne'
        calc
          _ = (Y : ℝ) / W * (y r * ((y r / d ^ 2) * d)) := by ac_rfl
          _ = _ := by rw [hcan, ← mul_div_assoc, pow_two]
      rw [hsplit, mul_add, hdiag, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg hY, abs_div,
        abs_of_pos (pow_pos hd _)]
      calc
        _ = (Y : ℝ) / W * (|y r| * (|E| / d ^ 2)) := by
          simp only [div_eq_mul_inv]
          ac_rfl
        _ ≤ _ := by
          simp only [F, mul_assoc]
          exact
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hy (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans
                (by simpa only [one_mul] using hE))
              hY
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (htotal A B W R hAB hR.le) hF).trans
      apply le_of_eq
      simp only [F, div_eq_mul_inv]
      ac_rfl

end PseudoPrime.AnalyticNumberTheory.AGP
