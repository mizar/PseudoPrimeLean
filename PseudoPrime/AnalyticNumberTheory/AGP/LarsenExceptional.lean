/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenPrimeSupply
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilySingleException
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Selecting the exceptional prime in the Larsen progression family -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At sufficiently large conductor cutoff `T`, suppose the primitive nonprincipal
zero ledger at height `H` and threshold `1 - c / log T` has at most one occurrence.
Choose the prime two when the ledger is empty, or an odd prime dividing the
exceptional conductor otherwise. Once that prime is removed from both auxiliary
sets, no exceptional conductor divides any divisor of a retained Larsen slope.
This gives both branches of the exceptional-conductor condition for the sieve. -/
public theorem larsen_exception_selection_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∀ H : ℕ,
        let σ := 1 - c / Real.log T
        let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T H σ
        (DirichletLFunction.LogFreeDensity.occurrenceLedger T σ H).card ≤ 1 →
          ∀ P S : Finset ℕ,
            (∀ p ∈ P, p.Prime) →
              (∀ p ∈ S, p.Prime) →
              ∃ j,
                j.Prime ∧
                  (E = ∅ → j = 2) ∧
                  (∀ e ∈ E, j ≠ 2 ∧ j ∣ e) ∧
                  ∀ Q ⊆ P,
                    j ∉ Q →
                      ∀ d : ℕ,
                        d ∣ Q.prod id →
                          ∀ m : ℕ,
                            m ∣ 4 * (S.erase j).prod id * Q.prod id * d → ∀ e ∈ E, ¬e ∣ m := by
  refine
    ((DirichletLFunction.LogFreeDensity.eventually_exceptional_gt hc 0 8).and
          (Filter.eventually_ge_atTop (1 : ℕ))).mono
      ?_
  intro T ⟨hlarge, hT⟩ H σ E hledger P S hP hS
  have hcard : E.card ≤ 1 := Finset.card_image_le.trans hledger
  by_cases hE : E.Nonempty
  · obtain ⟨e, he⟩ := hE
    have hσ : σ ≤ 1 := sub_le_self _ (div_nonneg hc.le (Real.log_nonneg (Nat.one_le_cast.mpr hT)))
    obtain ⟨q, χ, ρ, hqe, hn, hp, hz, hre, hh⟩ :=
      DirichletLFunction.LogFreeDensity.exceptional_at_height_zero hσ he
    have ⟨hquad, hreal⟩ :=
      DirichletLFunction.LogFreeDensity.single_occurrence_is_quadratic hn hp hz hre hh hledger
    have hm : q.val + 1 ∈ DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T 0 σ :=
      DirichletLFunction.LogFreeDensity.mem_exceptional_at_height hp hn hz hre
        (by rw [hreal, abs_zero, Nat.cast_zero])
    obtain ⟨j, hj, hj₂, hjq, hslope⟩ := larsen_slopes_avoid_conductor hquad hp (hlarge _ hm) hP hS
    have hje : j ∣ e := hqe ▸ hjq
    have havoid (Q : Finset ℕ) (hQ : Q ⊆ P) (hjQ : j ∉ Q) (d : ℕ) (hd : d ∣ Q.prod id) :
      ¬e ∣ 4 * (S.erase j).prod id * Q.prod id * d := hqe ▸ (hslope Q hQ hjQ d hd).1
    have heq (f : ℕ) (hf : f ∈ E) : f = e := (Finset.card_le_one.mp hcard) f hf e he
    refine ⟨j, hj, ?_, fun f hf ↦ heq f hf ▸ ⟨hj₂, hje⟩, ?_⟩
    · intro hempty
      exact (Finset.notMem_empty e (hempty ▸ he)).elim
    · intro Q hQ hjQ d hd m hm f hf hfm
      exact havoid Q hQ hjQ d hd (((heq f hf) ▸ hfm).trans hm)
  · exact
      ⟨2, Nat.prime_two, fun _ ↦ rfl, fun e he ↦ (hE ⟨e, he⟩).elim, fun _ _ _ _ _ _ _ e he ↦
        (hE ⟨e, he⟩).elim⟩

/-- At height zero and threshold `1 - 1 / (256 log T)`, sufficiently large
`T` needs no separate zero-count hypothesis for the Larsen prime selection.
The real zero ledger has at most one occurrence, so the selected prime
removes the exceptional conductor from every divisor of a retained slope. -/
public theorem larsen_real_exception_eventually :
    ∀ᶠ T : ℕ in Filter.atTop,
      let σ := 1 - (1 / 256 : ℝ) / Real.log T
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T 0 σ
      ∀ P S : Finset ℕ,
        (∀ p ∈ P, p.Prime) →
          (∀ p ∈ S, p.Prime) →
          ∃ j,
            j.Prime ∧
              (E = ∅ → j = 2) ∧
              (∀ e ∈ E, j ≠ 2 ∧ j ∣ e) ∧
              ∀ Q ⊆ P,
                j ∉ Q →
                  ∀ d : ℕ,
                    d ∣ Q.prod id →
                      ∀ m : ℕ, m ∣ 4 * (S.erase j).prod id * Q.prod id * d → ∀ e ∈ E, ¬e ∣ m := by
  exact
    ((larsen_exception_selection_eventually (c := 1 / 256) (by norm_num only)).and
          DirichletLFunction.LogFreeDensity.real_ledger_le_one).mono
      fun _ h ↦ h.1 0 h.2

/-- In the box of width and half-height `1 / (256 log T)` at one,
the same prime selection as at height zero excludes the exceptional
conductors from all divisors of retained slopes. The filtered ledger
equals the real ledger for sufficiently large cutoff `T`. -/
public theorem larsen_near_exception_eventually :
    ∀ᶠ T : ℕ in Filter.atTop,
      let σ := 1 - (1 / 256 : ℝ) / Real.log T
      let δ := (1 / 256 : ℝ) / Real.log T
      let E :=
        ((DirichletLFunction.LogFreeDensity.occurrenceLedger T σ 1).filter
              (fun o ↦ |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ δ)).image
          (fun o ↦ o.1.val + 1)
      ∀ P S : Finset ℕ,
        (∀ p ∈ P, p.Prime) →
          (∀ p ∈ S, p.Prime) →
          ∃ j,
            j.Prime ∧
              (E = ∅ → j = 2) ∧
              (∀ e ∈ E, j ≠ 2 ∧ j ∣ e) ∧
              ∀ Q ⊆ P,
                j ∉ Q →
                  ∀ d : ℕ,
                    d ∣ Q.prod id →
                      ∀ m : ℕ, m ∣ 4 * (S.erase j).prod id * Q.prod id * d → ∀ e ∈ E, ¬e ∣ m := by
  refine
    (larsen_real_exception_eventually.and
          DirichletLFunction.LogFreeDensity.near_ledger_eq_real).mono
      ?_
  intro T ⟨hreal, hnear⟩
  dsimp only at hnear ⊢
  rw [hnear]
  exact hreal

/-- At the common conductor and height cutoff `T), the proved Landau–Page
count supplies the Larsen selection at threshold `1 - 1 / (65536 log T)`.
The chosen prime excludes every exceptional conductor from all divisors
of the retained slopes. -/
public theorem larsen_page_exception_eventually :
    ∀ᶠ T : ℕ in Filter.atTop,
      let σ := 1 - (1 / 65536 : ℝ) / Real.log T
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T σ
      ∀ P S : Finset ℕ,
        (∀ p ∈ P, p.Prime) →
          (∀ p ∈ S, p.Prime) →
          ∃ j,
            j.Prime ∧
              (E = ∅ → j = 2) ∧
              (∀ e ∈ E, j ≠ 2 ∧ j ∣ e) ∧
              ∀ Q ⊆ P,
                j ∉ Q →
                  ∀ d : ℕ,
                    d ∣ Q.prod id →
                      ∀ m : ℕ, m ∣ 4 * (S.erase j).prod id * Q.prod id * d → ∀ e ∈ E, ¬e ∣ m := by
  exact
    ((larsen_exception_selection_eventually (c := 1 / 65536) (by norm_num only)).and
          DirichletLFunction.LogFreeDensity.page_ledger_le_one).mono
      fun T h ↦ h.1 T h.2

/-- Fix the Larsen conductor and height cutoff `2 U dmax` using the two
untrimmed prime products and sieve length `U`. For sufficiently large
`U`, the cutoff is large enough for the Landau–Page selection uniformly
over both prime sets, before either is changed by the selected prime. -/
public theorem larsen_page_at_sieve_cutoff :
    ∃ U₀ : ℕ,
      ∀ U ≥ U₀,
        ∀ P S : Finset ℕ,
          (∀ p ∈ P, p.Prime) →
            (∀ p ∈ S, p.Prime) →
              let dmax := 4 * (S.prod id) * (P.prod id) ^ 2
              let T := 2 * U * dmax
              let σ := 1 - (1 / 65536 : ℝ) / Real.log T
              let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T σ
              ∃ j,
                j.Prime ∧
                  (E = ∅ → j = 2) ∧
                  (∀ e ∈ E, j ≠ 2 ∧ j ∣ e) ∧
                  ∀ Q ⊆ P,
                    j ∉ Q →
                      ∀ d : ℕ,
                        d ∣ Q.prod id →
                          ∀ m : ℕ,
                            m ∣ 4 * (S.erase j).prod id * Q.prod id * d → ∀ e ∈ E, ¬e ∣ m := by
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp larsen_page_exception_eventually
  refine ⟨U₀, fun U hU P S hP hS ↦ ?_⟩
  let dmax := 4 * (S.prod id) * (P.prod id) ^ 2
  let T := 2 * U * dmax
  have hP₀ : 0 < P.prod id := Finset.prod_pos fun p hp ↦ (hP p hp).pos
  have hS₀ : 0 < S.prod id := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hd : 1 ≤ dmax :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) hS₀) (pow_pos hP₀ _))
  have hUT : U ≤ T := by
    calc
      U = 1 * U * 1 := by rw [one_mul, mul_one]
      _ ≤ T := Nat.mul_le_mul (Nat.mul_le_mul_right U (by decide : 1 ≤ 2)) hd
  exact hU₀ T (hU.trans hUT) P S hP hS

end PseudoPrime.AnalyticNumberTheory.AGP
