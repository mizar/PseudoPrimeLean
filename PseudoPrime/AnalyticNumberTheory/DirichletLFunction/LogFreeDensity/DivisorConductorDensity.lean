/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilyExceptionalWeightedGap
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FixedLevelZeroDetection
public import PseudoPrime.NumberTheory.Heilbronn.HeightRatioPowerBounds

/-!
# Density bounds over divisor conductors

The exponent margin on the initial strip absorbs both logarithmic losses and the number
of possible primitive conductors dividing a common modulus.
-/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- Summing fixed-conductor estimates over the divisors of a level costs at most
a power of exponent 1/2000, uniformly in the level and in the nonnegative exponent. -/
theorem divisor_sum_density_loss :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) (a C : ℝ) (F : ℕ → ℝ), 0 ≤ a → 0 ≤ C →
      (∀ d ∈ q.divisors, F d ≤ C * (d : ℝ) ^ a) →
      ∑ d ∈ q.divisors, F d ≤ D * C * (q : ℝ) ^ (a + 1 / 2000) := by
  obtain ⟨D, hD, hτ⟩ := NumberTheory.Heilbronn.exists_uniform_maxDivisorCount_rpow_bound
    (by norm_num only : (0 : ℝ) < 1 / 2000)
  refine ⟨D, hD, ?_⟩
  intro q a C F ha hC hF
  have hcard : (q.divisors.card : ℝ) ≤ D * (q : ℝ) ^ (1 / 2000 : ℝ) :=
    (Nat.cast_le.mpr (NumberTheory.Heilbronn.divisors_card_le_maxDivisorCount
      (le_refl q))).trans (hτ q)
  calc
    _ ≤ ∑ _d ∈ q.divisors, C * (q : ℝ) ^ a := by
      apply Finset.sum_le_sum
      intro d hd
      have hdq := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.mem_divisors.mp hd).1
      exact (hF d hd).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hdq) ha) hC)
    _ = (q.divisors.card : ℝ) * (C * (q : ℝ) ^ a) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D * (q : ℝ) ^ (1 / 2000 : ℝ)) * (C * (q : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
    _ = _ := by
      by_cases hq : q = 0
      · subst q
        rw [Nat.cast_zero, Real.zero_rpow (by norm_num only : (1 / 2000 : ℝ) ≠ 0),
          Real.zero_rpow (by linarith only [ha] : a + 1 / 2000 ≠ 0)]
        ring
      · rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hq)]
        ring

/-- Uniform initial-strip detector bounds at each divisor conductor imply the
level exponent 2.401 after summation, even with a fixed logarithmic loss in the level. -/
theorem initial_divisor_log_absorption (b : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ (σ C : ℝ) (F : ℕ → ℝ),
      σ ≤ 59 / 100 → 0 ≤ 1 - 2 * (σ - 1 / 2) ^ 2 → 0 ≤ C →
      (∀ d ∈ q.divisors, F d ≤ C * Real.log q ^ b * (d : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) →
      ∑ d ∈ q.divisors, F d ≤ D * C * (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨D, hD, hsum⟩ := divisor_sum_density_loss
  refine ⟨D, hD, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (mixed_initial_conductor_saving b), Filter.eventually_ge_atTop (1 : ℕ)] with q hs hq
  intro σ C F hh ha hc hf
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hq : 1 ≤ (q : ℝ))
  have h := hsum q _ _ F ha (mul_nonneg hc (Real.rpow_nonneg hl b)) hf
  apply h.trans
  rw [Real.rpow_add hq']
  calc
    _ = D * C * ((Real.log q ^ b * (q : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) *
        (q : ℝ) ^ (1 / 2000 : ℝ)) := by ring
    _ ≤ D * C * ((q : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) *
        (q : ℝ) ^ (1 / 2000 : ℝ)) := by gcongr; exact hs σ hh
    _ = _ := by rw [← Real.rpow_add hq', sub_add_cancel]

/-- At any fixed common height, summing all primitive rectangle counts at conductors
dividing a positive level preserves the initial-strip density exponent, uniformly in the level. -/
theorem primitive_divisor_height_bound (H : ℝ) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) (σ t : ℝ), 73 / 125 ≤ σ → σ ≤ 59 / 100 → 0 ≤ t → t ≤ H →
      (∑ d ∈ q.divisors, (if h : 0 < d then
        primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.ne'⟩ σ t else 0)) ≤
        K * (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨C, hc, hcount⟩ := primitive_height_bound_saving H hH
  obtain ⟨D, hd, hsum⟩ := divisor_sum_density_loss
  refine ⟨D * C, mul_pos hd (zero_lt_one.trans_le hc), ?_⟩
  intro q σ t hlo hhi ht htH
  let a := 2401 / 1000 * (1 - σ) - 1 / 2000
  have ha : 0 ≤ a := by dsimp only [a]; linarith only [hhi]
  have he : a + 1 / 2000 = 2401 / 1000 * (1 - σ) := sub_add_cancel _ _
  rw [← he]
  apply hsum q a C _ ha (zero_le_one.trans hc)
  intro d hd'
  have hp := Nat.pos_of_mem_divisors hd'
  rw [dite_eq_left hp]
  let j : Fin d := ⟨d - 1, Nat.pred_lt hp.ne'⟩
  have hs : σ ≤ 1 := by linarith only [hhi]
  have hb := (modulus_height_mono d j σ hs ht htH).trans (hcount d j σ hlo hhi)
  simpa only [j, Nat.sub_add_cancel hp] using hb

/-- Filtering the occurrence ledger by divisibility of its conductor sums exactly the
primitive rectangle counts at the selected indices, including all multiplicities. -/
theorem divisor_ledger_card (R n : ℕ) (σ : ℝ) (T : ℕ) :
    (((occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 ∣ n)).card : ℝ) =
      ∑ j : Fin R, if j.val + 1 ∣ n then primitiveHeightZeros R j σ T else 0 := by
  classical
  rw [occurrenceLedger, Finset.filter_sigma, Finset.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hd : j.val + 1 ∣ n
  · simp only [hd, ite_true, Finset.filter_true, Finset.card_sigma, Nat.cast_sum,
      primitiveHeightZeros]
    apply Finset.sum_congr rfl
    intro χ _
    split_ifs with hχ hp
    · exact (completedMultiplicityCount_eq_card χ hχ _ _).symm
    all_goals simp only [Finset.card_empty, Nat.cast_zero]
  · simp only [hd, ite_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]

/-- A divisor-filtered ledger with any conductor cutoff is bounded by the full sum
over divisors of the positive level. Each conductor index maps injectively to its modulus. -/
theorem divisor_ledger_le_sum (R n : ℕ) (hn : 0 < n) (σ : ℝ) (T : ℕ) :
    (((occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 ∣ n)).card : ℝ) ≤
      ∑ d ∈ n.divisors, (if h : 0 < d then
        primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.ne'⟩ σ T else 0) := by
  classical
  let S := Finset.univ.filter (fun j : Fin R ↦ j.val + 1 ∣ n)
  let f (d : ℕ) := if h : 0 < d then
    primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.ne'⟩ σ T else 0
  have hi : Set.InjOn (fun j : Fin R ↦ j.val + 1) S := fun x _ y _ h ↦
    Fin.ext (Nat.add_right_cancel h)
  have hsub : S.image (fun j ↦ j.val + 1) ⊆ n.divisors := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hj).2, hn.ne'⟩
  rw [divisor_ledger_card, ← Finset.sum_filter]
  calc
    _ = ∑ j ∈ S, f (j.val + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, dite_eq_left (Nat.succ_pos j.val)]
      rfl
    _ = ∑ d ∈ S.image (fun j ↦ j.val + 1), f d := (Finset.sum_image hi).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      have hp := Nat.pos_of_mem_divisors hd
      simp only [f, dite_eq_left hp, primitiveHeightZeros]
      apply Finset.sum_nonneg
      intro χ _
      split_ifs with hχ hp'
      · exact completedZeroCount_nonneg χ hχ _ _
      all_goals exact le_rfl

/-- On the initial strip and at bounded natural heights, the selected occurrence count
at a positive level satisfies the density bound whenever every conductor divides the level.
The original ledger may have arbitrary height and conductor cutoff. -/
theorem initial_divisor_occurrence_bound (H : ℝ) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R n L T : ℕ} {σ₀ σ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      73 / 125 ≤ σ → σ ≤ 59 / 100 → (T : ℝ) ≤ H →
      (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
        (fun o ↦ |(occurrenceValue o).im| ≤ T)).card : ℝ) ≤
        K * (n : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨K, hk, hcount⟩ := primitive_divisor_height_bound H hH
  refine ⟨K, hk, ?_⟩
  intro R n L T σ₀ σ S hn hS hd hlo hhi hT
  have hsub := ledger_filter_subset (σ := σ) (n := T) S hS
  apply le_trans _ ((divisor_ledger_le_sum R n hn σ T).trans
    (hcount n σ T hlo hhi (Nat.cast_nonneg _) hT))
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro o ho
  obtain ⟨ho', ht⟩ := Finset.mem_filter.mp ho
  obtain ⟨hs, hr⟩ := Finset.mem_filter.mp ho'
  exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mpr ⟨hs, hr, ht⟩), hd o hs⟩

/-- At bounded height, divisor-conductor packets in the initial strip satisfy the
AGP weighted zero-sum estimate at level exponent 83/200. The density input is supplied
by the primitive rectangle counts, uniformly in the original ledger and the positive level. -/
theorem initial_divisor_weighted_sum (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R n L : ℕ} {σ₀ y b : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      1 < y → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) → 0 ≤ b →
      (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
      (∀ o ∈ S, (occurrenceValue o).re ≤ 59 / 100) →
      (∀ o ∈ S, (occurrenceValue o).re ≤ 1 - b / Real.log y) →
      (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
        (6 * C / (1 - (2 : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - 73 / 125)) * (1 / 2))) *
        (Real.exp 1 / (1 - Real.exp (-(3 / 1000)))) * y * Real.exp (-(3 / 1000) * b) := by
  obtain ⟨C, hc, hcount⟩ := initial_divisor_occurrence_bound H (Nat.cast_nonneg _)
  refine ⟨C, hc, ?_⟩
  intro R n L σ₀ y b S hn hS hd hy hmod hb hlo hstrip hhi him
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  apply level_middle_zero_sum_231 S hy hn₁ hmod hc.le hb hlo hhi
  intro σ hs hs' j
  let B := (S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
    (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))
  change (B.card : ℝ) ≤ _
  by_cases hh : σ ≤ 59 / 100
  · have hsub : B ⊆ (S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
        (fun o ↦ |(occurrenceValue o).im| ≤ H) := by
      intro o ho
      have h := (Finset.mem_filter.mp ho).1
      exact Finset.mem_filter.mpr ⟨h, him o (Finset.mem_filter.mp h).1⟩
    have h := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (hcount S hn hS hd hs hh (le_refl (H : ℝ)))
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn₁)] at h
    have he : Real.log n * (2401 / 1000 * (1 - σ)) = 2401 / 1000 * Real.log n * (1 - σ) := by ring
    rw [he] at h
    apply h.trans (le_mul_of_one_le_right (mul_nonneg hc.le (Real.exp_pos _).le) ?_)
    exact Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.pow_pos (by decide : 0 < 2)))
      (mul_nonneg (by norm_num only) (sub_nonneg.mpr hs'))
  · have hem : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun o ho ↦ by
      obtain ⟨h, _⟩ := Finset.mem_filter.mp ho
      obtain ⟨hoS, hσ⟩ := Finset.mem_filter.mp h
      exact hh (hσ.trans (hstrip o hoS))
    rw [hem, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Initial-strip packets at bounded height contribute at most a constant times
y to the power 99877/100000. Taking the upper edge 59/100 as the zero gap removes
the free gap parameter from the weighted sum. -/
theorem initial_divisor_power_sum (H : ℕ) :
    ∃ K : ℝ, ∀ {R n L : ℕ} {σ₀ y : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      1 < y → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
      (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
      (∀ o ∈ S, (occurrenceValue o).re ≤ 59 / 100) →
      (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ K * y ^ (99877 / 100000 : ℝ) := by
  obtain ⟨C, _, h⟩ := initial_divisor_weighted_sum H
  let K := (6 * C / (1 - (2 : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - 73 / 125)) * (1 / 2))) *
    (Real.exp 1 / (1 - Real.exp (-(3 / 1000))))
  refine ⟨K, ?_⟩
  intro R n L σ₀ y S hn hS hd hy hmod hlo hhi him
  let b := 41 / 100 * Real.log y
  have hl := Real.log_pos hy
  have he : 1 - b / Real.log y = 59 / 100 := by
    dsimp only [b]
    rw [mul_div_cancel_right₀ _ hl.ne']
    norm_num only
  have hb : 0 ≤ b := mul_nonneg (by norm_num only) hl.le
  apply (h S hn hS hd hy hmod hb hlo hhi (fun o ho ↦ he ▸ hhi o ho) him).trans_eq
  change K * y * Real.exp (-(3 / 1000) * b) = _
  have hp := zero_lt_one.trans hy
  have hex : -(3 / 1000) * b = Real.log y * (-(123 / 100000)) := by dsimp only [b]; ring
  rw [hex, ← Real.rpow_def_of_pos hp, mul_assoc, show (99877 / 100000 : ℝ) = 1 + -(123 / 100000) by
    norm_num only, Real.rpow_add hp, Real.rpow_one]

/-- For a bounded-height packet above 0.59, the density estimate at its left edge
controls the weighted sum up to any upper edge β. The modulus contributes exponent
0.40853015 at level 83/200, so an upper edge below 0.59146985 gives a power saving. -/
theorem divisor_edge_weighted_bound (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R n L : ℕ} {σ₀ y β : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      1 ≤ y → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
      (∀ o ∈ S, 59 / 100 ≤ (occurrenceValue o).re) →
      (∀ o ∈ S, (occurrenceValue o).re ≤ β) → (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
        C * y ^ (β + 8170603 / 20000000) := by
  classical
  obtain ⟨K, hk, hcount⟩ := initial_divisor_occurrence_bound H (Nat.cast_nonneg _)
  refine ⟨2 * K, by positivity, ?_⟩
  intro R n L σ₀ y β S hn hS hd hy hmod hlo hhi him
  have hc := hcount S hn hS hd (by norm_num only : (73 / 125 : ℝ) ≤ 59 / 100) le_rfl
    (le_refl (H : ℝ))
  rw [Finset.filter_true_of_mem hlo, Finset.filter_true_of_mem him] at hc
  let a : ℝ := 2401 / 1000 * (1 - 59 / 100)
  have hn' := Real.rpow_le_rpow (Nat.cast_nonneg n) hmod (show 0 ≤ a by norm_num only [a])
  have hp := zero_lt_one.trans_le hy
  rw [← Real.rpow_mul hp.le] at hn'
  have hterm (o) (ho : o ∈ S) : y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      2 * y ^ β := by
    have hnorm := (hlo o ho).trans (Complex.re_le_norm (occurrenceValue o))
    have hpos : 0 < ‖occurrenceValue o‖ := lt_of_lt_of_le (by norm_num only) hnorm
    apply (div_le_iff₀ hpos).mpr
    apply (Real.rpow_le_rpow_of_exponent_le hy (hhi o ho)).trans
    nlinarith only [mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hp.le β),
      Real.rpow_nonneg hp.le β]
  calc
    _ ≤ ∑ _o ∈ S, 2 * y ^ β := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (2 * y ^ β) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * y ^ ((83 / 200) * a)) * (2 * y ^ β) := by
      exact mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hn' hk.le))
        (mul_nonneg (by norm_num only) (Real.rpow_nonneg hp.le β))
    _ = _ := by
      rw [Real.rpow_add hp]
      have he : 83 / 200 * a = 8170603 / 20000000 := by norm_num only [a]
      rw [he]
      ring

/-- For any upper edge β the bounded-height packet has exponent given by the larger
of the initial-strip exponent and the endpoint-count exponent. The constant is uniform in β. -/
theorem divisor_variable_edge_power_sum (H : ℕ) :
    ∃ K : ℝ, ∀ {R n L : ℕ} {σ₀ y β : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      1 < y → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
      (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
      (∀ o ∈ S, (occurrenceValue o).re ≤ β) →
      (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
        K * y ^ max (99877 / 100000 : ℝ) (β + 8170603 / 20000000) := by
  classical
  obtain ⟨A, hA⟩ := initial_divisor_power_sum H
  obtain ⟨B, hB₀, hB⟩ := divisor_edge_weighted_bound H
  refine ⟨max A 0 + B, ?_⟩
  intro R n L σ₀ y β S hn hS hd hy hmod hlo hhi him
  let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ 59 / 100
  have ha := Finset.filter_subset p S
  have hb := Finset.filter_subset (fun o ↦ ¬p o) S
  have h₁ := hA (S.filter p) hn (ha.trans hS) (fun o ho ↦ hd o (ha ho)) hy hmod
    (fun o ho ↦ hlo o (ha ho)) (fun _ ho ↦ (Finset.mem_filter.mp ho).2) (fun o ho ↦ him o (ha ho))
  have h₂ := hB (S.filter (fun o ↦ ¬p o)) hn (hb.trans hS) (fun o ho ↦ hd o (hb ho)) hy.le hmod
    (fun _ ho ↦ (lt_of_not_ge (Finset.mem_filter.mp ho).2).le) (fun o ho ↦ hhi o (hb ho))
    (fun o ho ↦ him o (hb ho))
  rw [← Finset.sum_filter_add_sum_filter_not S p, add_mul]
  apply add_le_add (h₁.trans ?_) (h₂.trans ?_)
  · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hy.le (le_max_left _ _))
      (Real.rpow_nonneg (zero_lt_one.trans hy).le _) (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy.le (le_max_right _ _))
      hB₀.le

/-- Across the initial strip extended through 0.591, the bounded-height weighted sum
has exponent 0.99953015. Split the packet at 0.59 and use the endpoint count on the right. -/
theorem divisor_extended_power_sum (H : ℕ) :
    ∃ K : ℝ, ∀ {R n L : ℕ} {σ₀ y : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      1 < y → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
      (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
      (∀ o ∈ S, (occurrenceValue o).re ≤ 591 / 1000) →
      (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
        K * y ^ (19990603 / 20000000 : ℝ) := by
  obtain ⟨K, h⟩ := divisor_variable_edge_power_sum H
  refine ⟨K, ?_⟩
  intro R n L σ₀ y S hn hS hd hy hmod hlo hhi him
  have he : max (99877 / 100000 : ℝ) (591 / 1000 + 8170603 / 20000000) =
      19990603 / 20000000 := by rw [max_eq_right (by norm_num only)]; norm_num only
  rw [← he]
  exact h S hn hS hd hy hmod hlo hhi him

/-- At every fixed upper edge strictly below 0.59146985, the bounded-height
contribution is eventually at most ε times the main scale, uniformly over divisor packets. -/
theorem divisor_variable_edge_remainder (H : ℕ) {β ε : ℝ}
    (hβ : β < 11829397 / 20000000) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ {R n L : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      (n : ℝ) ≤ y ^ (83 / 200 : ℝ) → (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y +
        ∑ o ∈ S.filter (fun o ↦ β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|),
          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  obtain ⟨K, hK⟩ := divisor_variable_edge_power_sum H
  let a := max (99877 / 100000 : ℝ) (β + 8170603 / 20000000)
  have ha : a < 1 := max_lt (by norm_num only) (by linarith only [hβ])
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop (K / ε)
  filter_upwards [ht, Filter.eventually_gt_atTop (1 : ℝ)] with y hy hy₁
  intro R n L σ₀ S hn hS hd hmod hlo
  let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ β ∧
    |(occurrenceValue o).im| ≤ H
  have hs := Finset.filter_subset p S
  have h := hK (S.filter p) hn (hs.trans hS) (fun o ho ↦ hd o (hs ho)) hy₁ hmod
    (fun o ho ↦ hlo o (hs ho)) (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1)
    (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2)
  have hp := zero_lt_one.trans hy₁
  have hk := (div_le_iff₀ hε).mp hy
  have he : K * y ^ a ≤ ε * y := by
    calc
      _ ≤ (y ^ (1 - a) * ε) * y ^ a :=
        mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hp.le _)
      _ = ε * (y ^ (1 - a) * y ^ a) := by ring
      _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have hsplit := Finset.sum_filter_add_sum_filter_not S p
    (fun o ↦ y ^ (occurrenceValue o).re / ‖occurrenceValue o‖)
  rw [← hsplit]
  have hrest : S.filter (fun o ↦ ¬p o) =
      S.filter (fun o ↦ β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|) := by
    ext o
    simp only [Finset.mem_filter, p, not_and_or, not_le]
  rw [hrest]
  exact add_le_add_left (h.trans he) _

/-- At level exponent 83/200, removing the strip through 0.591 up to any fixed height costs
at most ε times the main scale for sufficiently large y. The remaining packet retains
every occurrence above the strip or above the height, with its multiplicity index. -/
theorem divisor_packet_extended_remainder (H : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ {R n L : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      (n : ℝ) ≤ y ^ (83 / 200 : ℝ) → (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y +
        ∑ o ∈ S.filter (fun o ↦ 591 / 1000 < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|),
          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact divisor_variable_edge_remainder H (by norm_num only) hε

/-- At level exponent 83/200, removing the initial strip up to any fixed height costs
at most ε times the main scale for sufficiently large y. The remaining packet retains
every occurrence above the strip or above the height, with its multiplicity index. -/
theorem divisor_packet_initial_remainder (H : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ {R n L : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
      0 < n → S ⊆ occurrenceLedger R σ₀ L → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      (n : ℝ) ≤ y ^ (83 / 200 : ℝ) → (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y +
        ∑ o ∈ S.filter (fun o ↦ 59 / 100 < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|),
          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  filter_upwards [divisor_packet_extended_remainder H hε,
    Filter.eventually_ge_atTop (0 : ℝ)] with y h hy
  intro R n L σ₀ S hn hS hd hmod hlo
  apply (h S hn hS hd hmod hlo).trans (add_le_add_right ?_ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨hs, h.imp_left (fun hr ↦ lt_trans (by norm_num only) hr)⟩
  · intro o _ _
    exact div_nonneg (Real.rpow_nonneg hy _) (norm_nonneg _)

/-- Off the exceptional conductors, the upper-zero packet is reduced to its middle
strip and the high-ordinate part of its strip through β. Each discarded part costs at
most half the prescribed error, uniformly for polynomial ledger heights. -/
theorem divisor_variable_middle_remainder {β b k ε : ℝ} (hβ : β < 11829397 / 20000000)
    (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ ∃ Y : ℝ, ∀ᶠ R : ℕ in Filter.atTop, ∀ y : ℝ, Y ≤ y →
      ∀ {n T : ℕ} (S : Finset (FamilyZeroOccurrence R)), 0 < n → 2 ≤ T →
      (T : ℝ) ≤ (R : ℝ) ^ k → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
      (∀ e ∈ exceptionalConductorsAtHeight R H (1 - b / Real.log R), ¬e ∣ n) →
      S ⊆ occurrenceLedger R (73 / 125) T → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y +
        ∑ o ∈ S.filter (fun o ↦ (occurrenceValue o).re < 1 - b / Real.log R ∧
          (β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|)),
          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  obtain ⟨H, hH, hu⟩ := eventually_near_one_off_small (k := k) hb (half_pos hε)
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp
    (divisor_variable_edge_remainder H hβ (half_pos hε))
  refine ⟨H, hH, max Y 1, ?_⟩
  filter_upwards [hu] with R hR
  intro y hy' n T S hn hT hTk hmod hav hS hd
  have hy := (le_max_right Y 1).trans hy'
  let p (o : FamilyZeroOccurrence R) := 1 - b / Real.log R ≤ (occurrenceValue o).re
  let A := S.filter p
  let B := S.filter (fun o ↦ ¬p o)
  let w (o : FamilyZeroOccurrence R) := y ^ (occurrenceValue o).re / ‖occurrenceValue o‖
  have ha : A ⊆ occurrenceLedger R (1 - b / Real.log R) T := by
    intro o ho
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp ho
    exact ledger_filter_subset S hS (Finset.mem_filter.mpr ⟨hs, hp, occurrence_height_le (hS hs)⟩)
  have h₁ := hR T hT hTk y hy n hav A ha (fun o ho ↦ hd o (Finset.mem_filter.mp ho).1)
  have hs := Finset.filter_subset (fun o ↦ ¬p o) S
  have h₂ := hY y ((le_max_left Y 1).trans hy') B hn (hs.trans hS) (fun o ho ↦ hd o (hs ho)) hmod
    (fun _ ho ↦ occurrence_re_ge (by norm_num only) (hS (hs ho)))
  have hsplit := Finset.sum_filter_add_sum_filter_not S p w
  change ∑ o ∈ S, w o ≤ _
  rw [← hsplit]
  change (∑ o ∈ A, w o) + (∑ o ∈ B, w o) ≤ _
  apply (add_le_add h₁ h₂).trans_eq
  simp only [B, Finset.filter_filter, p, not_le]
  ring

/-- Off the exceptional conductors, the upper-zero packet is reduced to its middle
strip and the high-ordinate part of its strip through 0.591. Each discarded part costs at
most half the prescribed error, uniformly for polynomial ledger heights. -/
theorem divisor_middle_remainder_591 {b k ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ ∃ Y : ℝ, ∀ᶠ R : ℕ in Filter.atTop, ∀ y : ℝ, Y ≤ y →
      ∀ {n T : ℕ} (S : Finset (FamilyZeroOccurrence R)), 0 < n → 2 ≤ T →
      (T : ℝ) ≤ (R : ℝ) ^ k → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
      (∀ e ∈ exceptionalConductorsAtHeight R H (1 - b / Real.log R), ¬e ∣ n) →
      S ⊆ occurrenceLedger R (73 / 125) T → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y +
        ∑ o ∈ S.filter (fun o ↦ (occurrenceValue o).re < 1 - b / Real.log R ∧
          (591 / 1000 < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|)),
          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact divisor_variable_middle_remainder (by norm_num only) hb hε

/-- Off the exceptional conductors, the upper-zero packet is reduced to its middle
strip and the high-ordinate part of its initial strip. Each discarded part costs at
most half the prescribed error, uniformly for polynomial ledger heights. -/
theorem divisor_middle_remainder {b k ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ ∃ Y : ℝ, ∀ᶠ R : ℕ in Filter.atTop, ∀ y : ℝ, Y ≤ y →
      ∀ {n T : ℕ} (S : Finset (FamilyZeroOccurrence R)), 0 < n → 2 ≤ T →
      (T : ℝ) ≤ (R : ℝ) ^ k → (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
      (∀ e ∈ exceptionalConductorsAtHeight R H (1 - b / Real.log R), ¬e ∣ n) →
      S ⊆ occurrenceLedger R (73 / 125) T → (∀ o ∈ S, o.1.val + 1 ∣ n) →
      ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * y +
        ∑ o ∈ S.filter (fun o ↦ (occurrenceValue o).re < 1 - b / Real.log R ∧
          (59 / 100 < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|)),
          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  obtain ⟨H, hH, Y, h⟩ := divisor_middle_remainder_591 (k := k) hb hε
  refine ⟨H, hH, max Y 0, ?_⟩
  filter_upwards [h] with R hR
  intro y hy' n T S hn hT hTk hmod hav hS hd
  have hy := (le_max_right Y 0).trans hy'
  apply (hR y ((le_max_left Y 0).trans hy') S hn hT hTk hmod hav hS hd).trans
    (add_le_add_right ?_ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨hs, h.1, h.2.imp_left (fun hr ↦ lt_trans (by norm_num only) hr)⟩
  · intro o _ _
    exact div_nonneg (Real.rpow_nonneg hy _) (norm_nonneg _)

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
