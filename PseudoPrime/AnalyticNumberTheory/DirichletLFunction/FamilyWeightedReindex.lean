/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterFamilyCardinality
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.PrimitiveZeroTransfer

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.DivisorConductorDensity
import all PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.DivisorConductorDensity
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.BoundedPrimitiveLabels
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalHalfScaleBudget

/-! # Weighted character families and their multiplicity occurrence ledgers -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For a nonprincipal character and a closed rectangle, summing any real weight
over multiplicity occurrences equals the divisor-weighted sum over distinct zeros.
Expand the finite sigma and identify divisor and analytic order. This preserves
multiplicity in weighted analytic family estimates. -/
theorem sum_zeroOccurrences_eq_divisor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (z w : ℂ) (f : ℂ → ℝ) :
    ∑ o ∈ completedZeroMultiplicityOccurrences χ hne z w, f o.1 =
      ∑ ρ ∈ completedZerosInRectangle χ hne z w,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * f ρ := by
  rw [completedZeroMultiplicityOccurrences, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [completed_divisor_eq_orderNat hne, Int.cast_natCast]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

namespace LogFreeDensity

/-- Retain a successor-indexed conductor and its complex character at a bounded
scale. This is the character part of a family zero occurrence and matches the
bounded primitive labels used for arithmetic error transfer. -/
abbrev FamilyCharacterLabel (Q : ℕ) :=
  Σ q : Fin Q, DirichletCharacter ℂ (q.val + 1)

/-- Project a family zero occurrence to its conductor-character label, retaining
both labels while dropping only the zero and multiplicity index. This selects
exactly the characters contributing to a finite arithmetic family. -/
def occurrenceLabel {Q : ℕ} (o : FamilyZeroOccurrence Q) : FamilyCharacterLabel Q :=
  ⟨o.1, o.2.1⟩

open Classical in
/-- For a finite set of conductor-character labels, the weighted sum of the
corresponding ledger occurrences equals the sum of actual divisor-weighted zero
sums over those labels. Nonprimitive and principal labels contribute zero.
Expand the finite sigma sums and use the individual occurrence identity. This
connects global weighted density to finite character families without a family factor. -/
theorem occurrence_labels_sum (Q H : ℕ) (σ : ℝ) (S : Finset (FamilyCharacterLabel Q)) (f : ℂ → ℝ) :
    ∑ o ∈ (occurrenceLedger Q σ H).filter (fun o ↦ occurrenceLabel o ∈ S), f (occurrenceValue o) =
      ∑ p ∈ S,
        if hne : p.2 ≠ 1 then
          if _hp : p.2.IsPrimitive then
            ∑
              ρ ∈
                completedZerosInRectangle p.2 hne ((σ : ℂ) - (H : ℝ) * Complex.I)
                  ((1 : ℂ) + (H : ℝ) * Complex.I),
              (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) * f ρ
          else 0
        else 0 := by
  let F : FamilyCharacterLabel Q → ℝ := fun p ↦
    if hne : p.2 ≠ 1 then
      if _hp : p.2.IsPrimitive then
        ∑
          ρ ∈
            completedZerosInRectangle p.2 hne ((σ : ℂ) - (H : ℝ) * Complex.I)
              ((1 : ℂ) + (H : ℝ) * Complex.I),
          (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) * f ρ
      else 0
    else 0
  change _ = ∑ p ∈ S, F p
  have hs : (∑ p ∈ S, F p) = ∑ p : FamilyCharacterLabel Q, if p ∈ S then F p else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hs, Fintype.sum_sigma, Finset.sum_filter, occurrenceLedger, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro χ _
  dsimp only [F, occurrenceLabel, occurrenceValue]
  by_cases hn : χ ≠ 1
  · rw [dite_eq_left hn, dite_eq_left hn]
    by_cases hp : χ.IsPrimitive
    · rw [dite_eq_left hp, dite_eq_left hp]
      by_cases hm : (⟨q, χ⟩ : FamilyCharacterLabel Q) ∈ S
      · simp only [hm, ite_true]
        exact sum_zeroOccurrences_eq_divisor χ hn _ _ f
      · simp only [hm, ite_false, Finset.sum_const_zero]
    · simp only [dite_eq_right hp, Finset.sum_empty, ite_self]
  · simp only [dite_eq_right hn, Finset.sum_empty, ite_self]

/-- The finite set of primitive-family labels represented by a packet. -/
noncomputable def representedLabels {q : ℕ} (S : Finset (FamilyZeroOccurrence q)) :
    Finset (FamilyCharacterLabel q) := by classical exact S.image occurrenceLabel

/-- At one conductor, the represented labels form a subset of the primitive
nonprincipal character family. Embed that family at the fixed conductor and
extract primitivity and nonprincipality from each represented occurrence. -/
theorem representedLabels_card_le_primitive {q J : ℕ} {σ : ℝ} (j : Fin q)
    (S : Finset (FamilyZeroOccurrence q)) (hS : S ⊆ occurrenceLedger q σ J)
    (hj : ∀ o ∈ S, o.1 = j) :
    (representedLabels S).card ≤ primitiveHeightCharacterCount (j.val + 1) := by
  classical
  let A := Finset.univ.filter (fun χ : DirichletCharacter ℂ (j.val + 1) ↦ χ ≠ 1 ∧ χ.IsPrimitive)
  have hsub : representedLabels S ⊆ A.map (Function.Embedding.sigmaMk j) := by
    intro p hp
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hp
    have he := hj o ho
    obtain ⟨d, χ, ρ, i, hne, rfl, hprim, _⟩ := ledger_mem_extract (hS ho)
    change d = j at he
    subst j
    exact Finset.mem_map.mpr ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hprim⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_map _)

/-- A packet costs only the labels represented in it. Compare with the
complete rectangles of those characters and keep the per-label bound. -/
theorem packet_card_le_label_bound {q J : ℕ} {σ : ℝ} (S : Finset (FamilyZeroOccurrence q))
    (hS : S ⊆ occurrenceLedger q σ J) (B : FamilyCharacterLabel q → ℝ) :
    (∀ p ∈ representedLabels S, 0 ≤ B p) →
      (∀ p ∈ representedLabels S,
        ∀ hne : p.2 ≠ 1, p.2.IsPrimitive → completedZeroCount p.2 hne σ J ≤ B p) →
      (S.card : ℝ) ≤ ∑ p ∈ representedLabels S, B p := by
  classical
  intro hB hc
  let A := representedLabels S
  have hsub : S ⊆ (occurrenceLedger q σ J).filter (fun o ↦ occurrenceLabel o ∈ A) := fun o ho ↦
    Finset.mem_filter.mpr
      ⟨hS ho, by
        unfold A representedLabels; exact Finset.mem_image_of_mem _ ho⟩
  apply (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
  have hsum := occurrence_labels_sum q J σ A (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [hsum]
  apply Finset.sum_le_sum
  intro p hp
  split
  · rename_i hne
    split
    · rename_i hprim
      have he :=
        sum_zeroOccurrences_eq_divisor p.2 hne ((σ : ℂ) - (J : ℝ) * Complex.I)
          ((1 : ℂ) + (J : ℝ) * Complex.I) (fun _ ↦ 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
      rw [← he, ← completedMultiplicityCount_eq_card]
      exact hc p hp hne hprim
    · exact hB p hp
  · exact hB p hp

/-- Bound a packet by summing the strip-dependent Jensen
estimate over its represented conductor-character labels. Each label pays
the logarithmic cost at its own conductor and the common height. -/
theorem packet_height_by_labels {q J : ℕ} {σ : ℝ} (S : Finset (FamilyZeroOccurrence q))
    (hS : S ⊆ occurrenceLedger q σ J) (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J) :
    (S.card : ℝ) ≤
      ∑ p ∈ representedLabels S,
        jensenHeightFactor σ * (J : ℝ) *
          (Real.log (max 2 ((↑(p.1.val + 1) : ℝ) * (4 * J + 15))) / Real.log (30 / 29)) := by
  apply packet_card_le_label_bound S hS
  · intro p _
    exact
      mul_nonneg (mul_nonneg (jensenHeightFactor_mem σ).1 (Nat.cast_nonneg J))
        (div_nonneg (Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 2).trans (le_max_left _ _)))
          (Real.log_nonneg (by norm_num only)))
  · intro p _ hne _
    have hd : 1 < p.1.val + 1 := by
      by_contra! h
      have he : p.1.val + 1 = 1 := Nat.le_antisymm h (Nat.succ_pos _)
      have hs : Subsingleton (DirichletCharacter ℂ (p.1.val + 1)) :=
        Eq.mp (congrArg (fun d ↦ Subsingleton (DirichletCharacter ℂ d)) he.symm) inferInstance
      exact hne (Subsingleton.elim _ _)
    exact rectangle_height_by_strip hd hne hlo hhi hJ

open Classical in
/-- Count a packet at the local height and real threshold of each
occupied conductor. Partition the packet by conductor and sum the Jensen
costs only over the character labels represented in each fiber. -/
theorem packet_local_height_by_labels {R L : ℕ} {σ₀ : ℝ} (τ : Fin R → ℝ) (T : Fin R → ℕ)
    (S : Finset (FamilyZeroOccurrence R)) (hS : S ⊆ occurrenceLedger R σ₀ L)
    (hr : ∀ o ∈ S, τ o.1 ≤ (occurrenceValue o).re) (ht : ∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1)
    (hτ : ∀ j ∈ S.image Sigma.fst, 17 / 30 ≤ τ j ∧ τ j ≤ 1)
    (hT : ∀ j ∈ S.image Sigma.fst, 0 < T j) :
    (S.card : ℝ) ≤
      ∑ j ∈ S.image Sigma.fst,
        ((representedLabels (S.filter (fun o ↦ o.1 = j))).card : ℝ) *
          (jensenHeightFactor (τ j) * (T j : ℝ) *
            (Real.log (max 2 ((↑(j.val + 1) : ℝ) * (4 * T j + 15))) / Real.log (30 / 29))) := by
  have hm : ∀ o ∈ S, o.1 ∈ S.image Sigma.fst := fun o ho ↦ Finset.mem_image_of_mem _ ho
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj
  let U := S.filter (fun o ↦ o.1 = j)
  have hU : U ⊆ occurrenceLedger R (τ j) (T j) := by
    intro o ho
    obtain ⟨hoS, he⟩ := Finset.mem_filter.mp ho
    exact ledger_filter_subset S hS (Finset.mem_filter.mpr ⟨hoS, he ▸ hr o hoS, he ▸ ht o hoS⟩)
  refine (packet_height_by_labels U hU (hτ j hj).1 (hτ j hj).2 (hT j hj)).trans_eq ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hp
  have he := (Finset.mem_filter.mp ho).2
  change o.1 = j at he
  rw [show (occurrenceLabel o).1 = j from he]

open Classical in
/-- Charge the local rectangles using the label counts of prescribed
packets. Each prescribed packet contains the selected fiber, so the
budget can use these counts without depending on the final selection. -/
theorem packet_height_of_ambient_cost {R L : ℕ} {σ₀ : ℝ} (τ : Fin R → ℝ) (T : Fin R → ℕ)
    (S : Finset (FamilyZeroOccurrence R)) (A : Fin R → Finset (FamilyZeroOccurrence R))
    (hSA : ∀ j ∈ S.image Sigma.fst, S.filter (fun o ↦ o.1 = j) ⊆ A j)
    (hS : S ⊆ occurrenceLedger R σ₀ L) (hr : ∀ o ∈ S, τ o.1 ≤ (occurrenceValue o).re)
    (ht : ∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1)
    (hτ : ∀ j ∈ S.image Sigma.fst, 17 / 30 ≤ τ j ∧ τ j ≤ 1) (hT : ∀ j ∈ S.image Sigma.fst, 0 < T j)
    (cost : Fin R → ℝ)
    (hc :
      ∀ j ∈ S.image Sigma.fst,
        ((representedLabels (A j)).card : ℝ) *
            (jensenHeightFactor (τ j) * (T j : ℝ) *
              (Real.log (max 2 ((↑(j.val + 1) : ℝ) * (4 * T j + 15))) / Real.log (30 / 29))) ≤
          cost j) :
    (S.card : ℝ) ≤ ∑ j ∈ S.image Sigma.fst, cost j := by
  apply (packet_local_height_by_labels τ T S hS hr ht hτ hT).trans
  apply Finset.sum_le_sum
  intro j hj
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) ?_).trans (hc j hj)
  · apply Finset.card_le_card
    exact Finset.image_subset_image (hSA j hj)
  · exact
      mul_nonneg (mul_nonneg (jensenHeightFactor_mem (τ j)).1 (Nat.cast_nonneg (T j)))
        (div_nonneg (Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 2).trans (le_max_left _ _)))
          (Real.log_nonneg (by norm_num only)))

/-- An occurrence in a family ledger with threshold at most one has real part
between that threshold and one. Extract the actual zero and its rectangle
coordinates. These bounds permit changing the lower threshold of a family packet. -/
theorem occurrence_re_bounds {Q H : ℕ} {σ : ℝ} (hσ : σ ≤ 1) {o : FamilyZeroOccurrence Q}
    (ho : o ∈ occurrenceLedger Q σ H) :
    σ ≤ (occurrenceValue o).re ∧ (occurrenceValue o).re ≤ 1 := by
  obtain ⟨q, χ, ρ, i, hne, rfl, hp, hρ⟩ := ledger_mem_extract ho
  have hb := (mem_completedZerosInRectangle_iff.mp hρ).1
  rw [completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hb
  have hre := hb.1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, sub_zero, Complex.add_re, add_zero, Complex.one_re] at hre
  rw [Set.uIcc_of_le hσ] at hre
  exact hre

/-- Lowering a ledger's real-part threshold preserves every occurrence, provided
the original threshold is at most one. Reconstruct membership from the actual
zero coordinates while retaining its multiplicity index. This embeds near-one
packets in the half-strip ledger used by the proved density estimate. -/
theorem ledger_antitone_re {Q H : ℕ} {σ τ : ℝ} (hστ : σ ≤ τ) (hτ : τ ≤ 1) :
    occurrenceLedger Q τ H ⊆ occurrenceLedger Q σ H := by
  intro o ho
  have hre := occurrence_re_bounds hτ ho
  have hh := occurrence_height_le ho
  obtain ⟨q, χ, ρ, i, hne, rfl, hp, hρ⟩ := ledger_mem_extract ho
  exact
    ledger_mem_of_coords i hne hp (mem_completedZerosInRectangle_iff.mp hρ).2 (hστ.trans hre.1)
      hre.2 hh

/-- A ledger at a lower real-part threshold can be cut at a higher threshold
without changing the labels or multiplicity indices of the retained zeros. -/
theorem filter_ledger_re {Q T : ℕ} {σ τ : ℝ} (hστ : σ ≤ τ) (hτ : τ ≤ 1) :
    (occurrenceLedger Q σ T).filter (fun o ↦ τ ≤ (occurrenceValue o).re) =
      occurrenceLedger Q τ T := by
  apply Finset.Subset.antisymm
  · intro o ho
    obtain ⟨ho, hre⟩ := Finset.mem_filter.mp ho
    have hhi := (occurrence_re_bounds (hστ.trans hτ) ho).2
    have hh := occurrence_height_le ho
    obtain ⟨q, χ, ρ, i, hne, rfl, hp, hρ⟩ := ledger_mem_extract ho
    exact ledger_mem_of_coords i hne hp (mem_completedZerosInRectangle_iff.mp hρ).2 hre hhi hh
  · intro o ho
    exact Finset.mem_filter.mpr ⟨ledger_antitone_re hστ hτ ho, (occurrence_re_bounds hτ ho).1⟩

open Classical in
/-- Restricting the ambient conductor cutoff to the progression level
does not lose any occurrences whose conductors divide that level. The
comparison preserves the character, zero, and multiplicity index while
raising the real-part threshold and lowering the height to the queried bound. -/
theorem card_level_ledger_le {R T n J : ℕ} (hn : 0 < n) (hnR : n ≤ R) {σ₀ σ : ℝ} :
    ((((occurrenceLedger R σ₀ T).filter (fun o ↦ o.1.val + 1 ∣ n)).filter
              (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
          (fun o ↦ |(occurrenceValue o).im| ≤ J)).card ≤
      ((occurrenceLedger n σ J).filter (fun o ↦ o.1.val + 1 ∣ n)).card := by
  let S :=
    (((occurrenceLedger R σ₀ T).filter (fun o ↦ o.1.val + 1 ∣ n)).filter
          (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
      (fun o ↦ |(occurrenceValue o).im| ≤ J)
  let A := (occurrenceLedger n σ J).filter (fun o ↦ o.1.val + 1 ∣ n)
  let e : FamilyZeroOccurrence n ↪ FamilyZeroOccurrence R :=
    (Fin.castLEEmb hnR).sigmaMap (fun _ ↦ Function.Embedding.refl _)
  have hsub : S ⊆ A.map e := by
    intro o ho
    obtain ⟨ho, him⟩ := Finset.mem_filter.mp ho
    obtain ⟨ho, hre⟩ := Finset.mem_filter.mp ho
    obtain ⟨ho, hdvd⟩ := Finset.mem_filter.mp ho
    obtain ⟨q, χ, ρ, j, hne, rfl, hp, hz⟩ := ledger_mem_extract ho
    let q' : Fin n := ⟨q.val, Nat.lt_of_succ_le (Nat.le_of_dvd hn hdvd)⟩
    let o' : FamilyZeroOccurrence n := ⟨q', χ, ρ, j⟩
    have hz' := (mem_completedZerosInRectangle_iff.mp hz).2
    have hhi := (completedLFunction_zero_re_lt_one hne hz').le
    have hm : o' ∈ A :=
      Finset.mem_filter.mpr ⟨ledger_mem_of_coords (q := q') j hne hp hz' hre hhi him, hdvd⟩
    have he : e o' = (⟨q, χ, ρ, j⟩ : FamilyZeroOccurrence R) := by
      have hq : Fin.castLE hnR q' = q := Fin.ext rfl
      exact
        Sigma.ext hq
          (by
            cases q; rfl)
    exact Finset.mem_map.mpr ⟨o', hm, he⟩
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_map e)

/-- For a split τ below one, the divisor-filtered ledger has weighted mass at most εy
under the dyadic density bound at exponent A, away from the exceptional conductors. -/
theorem eventually_upper_ledger_small {k ε κ C A θ τ d : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hd : 0 < d) (hsave : A * θ ≤ 1 - d) (hhalf : 1 / 2 ≤ τ) (ht : τ < 1)
    (hs : A * (1 - τ) < 1) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H : ℕ,
          0 < H ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              let σR := 1 - b / Real.log R
              ∀ (T : ℕ),
                2 ≤ T →
                  (T : ℝ) ≤ (R : ℝ) ^ k →
                    ∀ (y : ℝ),
                      1 < y →
                        Real.log R ≤ κ * Real.log y →
                          ∀ (n : ℕ),
                            0 < n →
                              (n : ℝ) ≤ y ^ θ →
                                (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                                  let S := (occurrenceLedger R τ T).filter (fun o ↦ o.1.val + 1 ∣ n)
                                  (∀ σ : ℝ,
                                      τ ≤ σ →
                                        σ ≤ 1 →
                                        ∀ j : ℕ,
                                          (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                                  (fun o ↦
                                                    |(occurrenceValue o).im| ≤
                                                      (2 ^ (j + 1) : ℕ))).card :
                                              ℝ) ≤
                                            C * Real.exp (A * Real.log n * (1 - σ)) *
                                              ((2 ^ (j + 1) : ℕ) : ℝ) ^ (A * (1 - σ))) →
                                    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                                      ε * y := by
  obtain ⟨b, hb, H, hH, hupper⟩ :=
    eventually_upper_zeros_small (k := k) hε hκ hC hA hd hsave hhalf ht.le hs
  refine ⟨b, hb, H, hH, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hupper, hlog.eventually_ge_atTop (b / (1 - τ))] with R hupper hR
  dsimp only
  intro T hT hTk y hy hκR n hn hmod hav hcount
  change b / (1 - τ) ≤ Real.log R at hR
  have hgap := sub_pos.mpr ht
  have hR₀ := (div_pos hb hgap).trans_le hR
  have hcut := (div_le_iff₀ hgap).mp hR
  have hσ : τ ≤ 1 - b / Real.log R := by
    have h := (div_le_iff₀ hR₀).mpr ((mul_comm (Real.log R) (1 - τ)) ▸ hcut)
    linarith only [h]
  have hσ₁ : 1 - b / Real.log R ≤ 1 := sub_le_self _ (div_nonneg hb.le hR₀.le)
  refine hupper T hT hTk y hy hκR n hn hmod hav _ ?_ ?_ hcount
  · intro o ho
    obtain ⟨ho, hdvd⟩ := Finset.mem_filter.mp ho
    exact ⟨(occurrence_re_bounds ht.le ho).1, hdvd⟩
  · intro o ho
    rw [← filter_ledger_re hσ hσ₁]
    obtain ⟨ho, hre⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ho).1, hre⟩

/-- For the actual ledger of a progression level, the upper-strip zero sum is
eventually at most `ε * y` away from the chosen exceptional conductors. The
density hypothesis is imposed on the primitive occurrences with conductor
dividing the level, including their multiplicities. -/
theorem eventually_upper_ledger_231_small {k ε κ C : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H : ℕ,
          0 < H ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              let σR := 1 - b / Real.log R
              ∀ (T : ℕ),
                2 ≤ T →
                  (T : ℝ) ≤ (R : ℝ) ^ k →
                    ∀ (y : ℝ),
                      1 < y →
                        Real.log R ≤ κ * Real.log y →
                          ∀ (n : ℕ),
                            0 < n →
                              (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                                (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                                  let S :=
                                    (occurrenceLedger R (73 / 125) T).filter
                                      (fun o ↦ o.1.val + 1 ∣ n)
                                  (∀ σ : ℝ,
                                      73 / 125 ≤ σ →
                                        σ ≤ 1 →
                                        ∀ j : ℕ,
                                          (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                                  (fun o ↦
                                                    |(occurrenceValue o).im| ≤
                                                      (2 ^ (j + 1) : ℕ))).card :
                                              ℝ) ≤
                                            C * Real.exp ((2401 / 1000) * Real.log n * (1 - σ)) *
                                              ((2 ^ (j + 1) : ℕ) : ℝ) ^
                                                ((2401 / 1000 : ℝ) * (1 - σ))) →
                                    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                                      ε * y := by
  exact
    eventually_upper_ledger_small (k := k) (d := 3 / 1000) hε hκ hC (by norm_num only)
      (by norm_num only) (by norm_num only) level_strip_split_231.1 (by norm_num only)
      level_strip_split_231.2.2

open Classical in
/-- Reindex the divisor-weighted rectangle sum for all primitive nonprincipal
characters whose conductors divide the progression level. This is the
character-sum form of the level ledger used in the density bound. -/
theorem level_ledger_sum (R T n : ℕ) (σ : ℝ) (f : ℂ → ℝ) :
    ∑ o ∈ (occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 ∣ n), f (occurrenceValue o) =
      ∑ p ∈ (Finset.univ : Finset (FamilyCharacterLabel R)).filter (fun p ↦ p.1.val + 1 ∣ n),
        if hne : p.2 ≠ 1 then
          if _hp : p.2.IsPrimitive then
            ∑
              ρ ∈
                completedZerosInRectangle p.2 hne ((σ : ℂ) - (T : ℝ) * Complex.I)
                  ((1 : ℂ) + (T : ℝ) * Complex.I),
              (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) * f ρ
          else 0
        else 0 := by
  have he (o : FamilyZeroOccurrence R) :
    (occurrenceLabel o ∈
        (Finset.univ : Finset (FamilyCharacterLabel R)).filter (fun p ↦ p.1.val + 1 ∣ n)) ↔
      o.1.val + 1 ∣ n := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, occurrenceLabel]
  rw [Finset.filter_congr (fun o _ ↦ (he o).symm)]
  exact occurrence_labels_sum R T σ _ f

open Classical in
/-- For the complete nonprincipal family modulo n, reindexing the primitive zero sums
at any bounded level R ≥ n gives equality for every real weight, including signed ones. -/
theorem level_character_zero_sum_eq {R T n : ℕ} [NeZero n] (hn : n ≤ R) (σ : ℝ) (f : ℂ → ℝ) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
        let p := Arithmetic.boundedPrimitiveCharacterLabel hn χ
        if hne : p.2 ≠ 1 then
          ∑
            ρ ∈
              completedZerosInRectangle p.2 hne ((σ : ℂ) - (T : ℝ) * Complex.I)
                ((1 : ℂ) + (T : ℝ) * Complex.I),
            (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) * f ρ
        else 0) =
      ∑ o ∈ (occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 ∣ n), f (occurrenceValue o) := by
  let P := (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1
  let S := P.image (Arithmetic.boundedPrimitiveCharacterLabel hn)
  have htest (o : FamilyZeroOccurrence R) (ho : o ∈ occurrenceLedger R σ T) :
    occurrenceLabel o ∈ S ↔ o.1.val + 1 ∣ n := by
    obtain ⟨q, χ, ρ, i, hne, rfl, hp, _⟩ := ledger_mem_extract ho
    simp only [S, P, Arithmetic.nonprincipal_label_image hn, Finset.mem_filter, Finset.mem_univ,
      true_and, occurrenceLabel, hp]
    exact ⟨And.left, fun hd => ⟨hd, hne⟩⟩
  rw [← Finset.filter_congr htest, occurrence_labels_sum,
    Finset.sum_image (fun _ _ _ _ h => Arithmetic.boundedPrimitiveCharacterLabel_injective hn h)]
  apply Finset.sum_congr rfl
  intro χ hχ
  obtain ⟨_, hp, hne⟩ :=
    Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ (Finset.mem_erase.mp hχ).1
  simp only [dite_eq_left hne, dite_eq_left hp]

open Classical in
/-- Transfer an actual nonprincipal family at level `n ≤ R` to the full
primitive ledger for that level. The bounded primitive labels are injective,
their conductors divide `n`, and nonnegative weights allow enlarging the ledger. -/
theorem level_character_zero_sum_le {R T n : ℕ} [NeZero n] (hn : n ≤ R)
    (P : Finset (DirichletCharacter ℂ n)) (hP : ∀ χ ∈ P, χ ≠ 1) (σ : ℝ) (f : ℂ → ℝ)
    (hf : ∀ ρ, 0 ≤ f ρ) :
    (∑ χ ∈ P,
        let p := Arithmetic.boundedPrimitiveCharacterLabel hn χ
        if hne : p.2 ≠ 1 then
          ∑
            ρ ∈
              completedZerosInRectangle p.2 hne ((σ : ℂ) - (T : ℝ) * Complex.I)
                ((1 : ℂ) + (T : ℝ) * Complex.I),
            (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) * f ρ
        else 0) ≤
      ∑ o ∈ (occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 ∣ n), f (occurrenceValue o) := by
  let L := Arithmetic.boundedPrimitiveCharacterLabel hn
  let S := P.image L
  have hlabel (p : FamilyCharacterLabel R) (hp : p ∈ S) : p.1.val + 1 ∣ n := by
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hp
    rw [(Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ (hP χ hχ)).1]
    exact χ.conductor_dvd_level
  have hsum := occurrence_labels_sum R T σ S f
  rw [Finset.sum_image
      (fun χ _ ψ _ h ↦ Arithmetic.boundedPrimitiveCharacterLabel_injective hn h)] at hsum
  have he :
    (∑ χ ∈ P,
        let p := L χ
        if hne : p.2 ≠ 1 then
          ∑
            ρ ∈
              completedZerosInRectangle p.2 hne ((σ : ℂ) - (T : ℝ) * Complex.I)
                ((1 : ℂ) + (T : ℝ) * Complex.I),
            (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) * f ρ
        else 0) =
      ∑ o ∈ (occurrenceLedger R σ T).filter (fun o ↦ occurrenceLabel o ∈ S),
        f (occurrenceValue o) := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro χ hχ
    obtain ⟨_, hp, hne⟩ := Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ (hP χ hχ)
    simp only [L, dite_eq_left hne, dite_eq_left hp]
  rw [he]
  exact
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun o ho ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ho).1, hlabel _ (Finset.mem_filter.mp ho).2⟩)
      (fun o _ _ ↦ hf (occurrenceValue o))

open Classical in
/-- At levels up to y^θ, transfer the upper ledger bound to any nonprincipal character
family by reindexing primitive zeros, with their analytic multiplicities. -/
theorem eventually_upper_character_zeros {k ε κ C A θ τ d : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hd : 0 < d) (hsave : A * θ ≤ 1 - d) (hhalf : 1 / 2 ≤ τ) (ht : τ < 1)
    (hs : A * (1 - τ) < 1) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H : ℕ,
          0 < H ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              let σR := 1 - b / Real.log R
              ∀ (T : ℕ),
                2 ≤ T →
                  (T : ℝ) ≤ (R : ℝ) ^ k →
                    ∀ (y : ℝ),
                      1 < y →
                        Real.log R ≤ κ * Real.log y →
                          ∀ (n : ℕ) [NeZero n] (hn : n ≤ R),
                            (n : ℝ) ≤ y ^ θ →
                              (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                                let S := (occurrenceLedger R τ T).filter (fun o ↦ o.1.val + 1 ∣ n)
                                (∀ σ : ℝ,
                                    τ ≤ σ →
                                      σ ≤ 1 →
                                      ∀ j : ℕ,
                                        (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                                (fun o ↦
                                                  |(occurrenceValue o).im| ≤
                                                    (2 ^ (j + 1) : ℕ))).card :
                                            ℝ) ≤
                                          C * Real.exp (A * Real.log n * (1 - σ)) *
                                            ((2 ^ (j + 1) : ℕ) : ℝ) ^ (A * (1 - σ))) →
                                  ∀ (P : Finset (DirichletCharacter ℂ n)),
                                    (∀ χ ∈ P, χ ≠ 1) →
                                      (∑ χ ∈ P,
                                          let p := Arithmetic.boundedPrimitiveCharacterLabel hn χ
                                          if hne : p.2 ≠ 1 then
                                            ∑
                                              ρ ∈
                                                completedZerosInRectangle p.2 hne
                                                  ((τ : ℂ) - (T : ℝ) * Complex.I)
                                                  ((1 : ℂ) + (T : ℝ) * Complex.I),
                                              (MeromorphicOn.divisor p.2.completedLFunction Set.univ
                                                    ρ :
                                                  ℝ) *
                                                (y ^ ρ.re / ‖ρ‖)
                                          else 0) ≤
                                        ε * y := by
  obtain ⟨b, hb, H, hH, hupper⟩ :=
    eventually_upper_ledger_small (k := k) hε hκ hC hA hd hsave hhalf ht hs
  refine ⟨b, hb, H, hH, ?_⟩
  filter_upwards [hupper] with R hupper
  dsimp only
  intro T hT hTk y hy hscale n _ hn hmod hav hdensity P hP
  exact
    (level_character_zero_sum_le (T := T) hn P hP τ (fun ρ ↦ y ^ ρ.re / ‖ρ‖)
          (fun ρ ↦ div_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.le) _) (norm_nonneg ρ))).trans
      (hupper T hT hTk y hy hscale n (NeZero.pos n) hmod hav hdensity)

open Classical in
/-- With the level density bound of exponent `2401/1000` and exceptional
conductors avoided, the upper-strip primitive-zero sum of any nonprincipal
family at the given progression level is eventually at most `ε * y`. -/
theorem eventually_upper_character_zeros_231 {k ε κ C : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H : ℕ,
          0 < H ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              let σR := 1 - b / Real.log R
              ∀ (T : ℕ),
                2 ≤ T →
                  (T : ℝ) ≤ (R : ℝ) ^ k →
                    ∀ (y : ℝ),
                      1 < y →
                        Real.log R ≤ κ * Real.log y →
                          ∀ (n : ℕ) [NeZero n] (hn : n ≤ R),
                            (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                              (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                                let S :=
                                  (occurrenceLedger R (73 / 125) T).filter (fun o ↦ o.1.val + 1 ∣ n)
                                (∀ σ : ℝ,
                                    73 / 125 ≤ σ →
                                      σ ≤ 1 →
                                      ∀ j : ℕ,
                                        (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                                (fun o ↦
                                                  |(occurrenceValue o).im| ≤
                                                    (2 ^ (j + 1) : ℕ))).card :
                                            ℝ) ≤
                                          C * Real.exp ((2401 / 1000) * Real.log n * (1 - σ)) *
                                            ((2 ^ (j + 1) : ℕ) : ℝ) ^
                                              ((2401 / 1000 : ℝ) * (1 - σ))) →
                                  ∀ (P : Finset (DirichletCharacter ℂ n)),
                                    (∀ χ ∈ P, χ ≠ 1) →
                                      (∑ χ ∈ P,
                                          let p := Arithmetic.boundedPrimitiveCharacterLabel hn χ
                                          if hne : p.2 ≠ 1 then
                                            ∑
                                              ρ ∈
                                                completedZerosInRectangle p.2 hne
                                                  (((73 / 125 : ℝ) : ℂ) - (T : ℝ) * Complex.I)
                                                  ((1 : ℂ) + (T : ℝ) * Complex.I),
                                              (MeromorphicOn.divisor p.2.completedLFunction Set.univ
                                                    ρ :
                                                  ℝ) *
                                                (y ^ ρ.re / ‖ρ‖)
                                          else 0) ≤
                                        ε * y := by
  exact
    eventually_upper_character_zeros (k := k) (d := 3 / 1000) hε hκ hC (by norm_num only)
      (by norm_num only) (by norm_num only) level_strip_split_231.1 (by norm_num only)
      level_strip_split_231.2.2

private local instance conductorNeZero {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

/-- The finite sum of inverse-norm power weights in the middle strip of a
character, for the given height cutoff and real-part split. The rectangular
zero set carries analytic multiplicity through the divisor. -/
noncomputable def middleStripZeroSum {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (hne : χ ≠ 1)
    (x σ : ℝ) (T : ℕ) : ℝ :=
  ∑
    ρ ∈
      (completedZerosInRectangle χ hne (((1 / 2 : ℝ) : ℂ) - (T : ℝ) * Complex.I)
            ((1 : ℂ) + (T : ℝ) * Complex.I)).filter
        (fun ρ ↦ ρ.re < σ),
    (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)

/-- A bounded primitive label preserves the middle-strip zero sum.
Forget the bound to identify both the conductor and the induced character. -/
theorem middleStripZeroSum_bounded {n R : ℕ} [NeZero n] (hn : n ≤ R) (χ : DirichletCharacter ℂ n)
    (hne : χ ≠ 1) (x σ : ℝ) (T : ℕ) :
    middleStripZeroSum (Arithmetic.boundedPrimitiveCharacterLabel hn χ).2
        (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ hne).2.2 x σ T =
      @middleStripZeroSum χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter
        (Arithmetic.primitiveCharacter_ne_one_of_ne_one hne) x σ T := by
  classical
  let F (p : Σ q : ℕ, DirichletCharacter ℂ q) : ℝ :=
    if hq : p.1 = 0 then 0
    else
      letI : NeZero p.1 := ⟨hq⟩
      if h : p.2 ≠ 1 then middleStripZeroSum p.2 h x σ T else 0
  have h := congrArg F (Arithmetic.forget_boundedPrimitiveCharacterLabel hn χ)
  simpa only [F, Arithmetic.forgetBoundedCharacterLabel, Arithmetic.primitiveCharacterLabel,
    dite_eq_right (Nat.succ_ne_zero _), dite_eq_right χ.conductor_ne_zero,
    dite_eq_left (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ hne).2.2,
    dite_eq_left (Arithmetic.primitiveCharacter_ne_one_of_ne_one hne)] using h

/-- For levels at most x^α and polynomial heights, the middle-strip sum is eventually
at most εx whenever α + τ < 1. Apply the left-strip estimate to the primitive labels. -/
theorem eventually_middle_character_zeros {α τ η ε : ℝ} (hα : 0 ≤ α) (hs : α + τ < 1) (hη : 0 ≤ η)
    (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (n : ℕ) [NeZero n] (R : ℕ) (hn : n ≤ R),
        (n : ℝ) ≤ x ^ α →
          ∀ (T : ℕ),
            (T : ℝ) ≤ x ^ η →
              ∀ (P : Finset (DirichletCharacter ℂ n)) (hP : ∀ χ ∈ P, χ ≠ 1),
                ∑ χ ∈ P.attach,
                    middleStripZeroSum (Arithmetic.boundedPrimitiveCharacterLabel hn χ.val).2
                      (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ.val
                          (hP χ.val χ.property)).2.2
                      x τ T ≤
                  ε * x := by
  filter_upwards [eventually_left_zeros_polynomial_height hα hs hη hε] with x hx
  intro n _ R hn hmod T hT P hP
  classical
  let S (χ : DirichletCharacter ℂ n) : Finset ℂ :=
    if h : χ ≠ 1 then
      (completedZerosInRectangle χ.primitiveCharacter
            (Arithmetic.primitiveCharacter_ne_one_of_ne_one h)
            (((1 / 2 : ℝ) : ℂ) - (T : ℝ) * Complex.I) ((1 : ℂ) + (T : ℝ) * Complex.I)).filter
        (fun ρ ↦ ρ.re < τ)
    else ∅
  have hb :=
    hx n hmod P S hP
      (fun χ hχ ρ hρ ↦ by
        rw [show S χ = _ from dite_eq_left (hP χ hχ)] at hρ
        obtain ⟨hr, hle⟩ := Finset.mem_filter.mp hρ
        have hne := Arithmetic.primitiveCharacter_ne_one_of_ne_one (hP χ hχ)
        exact
          ⟨(rectangleZero_halfStrip_re_bounds hne (by norm_num only) T hr).1, hle.le,
            (completedZerosInRectangle_height_le hne (1 / 2) T hr).trans hT⟩)
  refine le_trans ?_ hb
  rw [← Finset.sum_attach P]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro χ _
  rw [middleStripZeroSum_bounded hn χ.val (hP χ.val χ.property)]
  simp only [middleStripZeroSum, S, dite_eq_left (hP χ.val χ.property)]

/-- At level exponent 83/200, the middle-strip sum over bounded primitive labels
is eventually at most ε times the main scale for every fixed upper edge below 117/200,
uniformly over polynomial heights and all sets of nonprincipal characters. -/
theorem eventually_middle_character_zeros_edge {τ η ε : ℝ} (hτ : τ < 117 / 200) (hη : 0 ≤ η)
    (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (n : ℕ) [NeZero n] (R : ℕ) (hn : n ≤ R),
        (n : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          ∀ (T : ℕ),
            (T : ℝ) ≤ x ^ η →
              ∀ (P : Finset (DirichletCharacter ℂ n)) (hP : ∀ χ ∈ P, χ ≠ 1),
                ∑ χ ∈ P.attach,
                    middleStripZeroSum (Arithmetic.boundedPrimitiveCharacterLabel hn χ.val).2
                      (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ.val
                          (hP χ.val χ.property)).2.2
                      x τ T ≤
                  ε * x := by
  exact eventually_middle_character_zeros (by norm_num only) (by linarith only [hτ]) hη hε

/-- At the level exponent and real-part split for coefficient `2.31`, the
middle-strip sum over bounded primitive labels is at most `ε * x`, uniformly
for polynomially bounded heights. Use the left-strip power saving after
transporting each label back to its primitive inducing character. -/
theorem eventually_middle_character_zeros_231 {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (n : ℕ) [NeZero n] (R : ℕ) (hn : n ≤ R),
        (n : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          ∀ (T : ℕ),
            (T : ℝ) ≤ x ^ η →
              ∀ (P : Finset (DirichletCharacter ℂ n)) (hP : ∀ χ ∈ P, χ ≠ 1),
                ∑ χ ∈ P.attach,
                    middleStripZeroSum (Arithmetic.boundedPrimitiveCharacterLabel hn χ.val).2
                      (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ.val
                          (hP χ.val χ.property)).2.2
                      x (73 / 125) T ≤
                  ε * x := by
  exact eventually_middle_character_zeros_edge (by norm_num only) hη hε

/-- Split the character contribution at any real part τ between 73/125 and 117/200.
For polynomial heights the middle-character term and the removable upper occurrences
together cost at most εy. The remaining ledger starts at τ even at high ordinates. -/
theorem character_packet_remainder {τ β b k η ε : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ < 117 / 200)
    (hβ : β < 11829397 / 20000000) (hb : 0 < b) (hη : 0 ≤ η) (hε : 0 < ε) :
    ∃ H : ℕ,
      0 < H ∧
        ∃ Y : ℝ,
          ∀ᶠ R : ℕ in Filter.atTop,
            ∀ y : ℝ,
              Y ≤ y →
                ∀ (n T : ℕ) [NeZero n] (hn : n ≤ R) (P : Finset (DirichletCharacter ℂ n))
                  (hP : ∀ χ ∈ P, χ ≠ 1) (S : Finset (FamilyZeroOccurrence R)),
                  2 ≤ T →
                    (T : ℝ) ≤ (R : ℝ) ^ k →
                    (T : ℝ) ≤ y ^ η →
                    (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                    (∀ e ∈ exceptionalConductorsAtHeight R H (1 - b / Real.log R), ¬e ∣ n) →
                    S ⊆ occurrenceLedger R τ T →
                    (∀ o ∈ S, o.1.val + 1 ∣ n) →
                    (∑ χ ∈ P.attach,
                          middleStripZeroSum (Arithmetic.boundedPrimitiveCharacterLabel hn χ.val).2
                            (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ.val
                                (hP χ.val χ.property)).2.2
                            y τ T) +
                        (∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖) ≤
                      ε * y +
                        ∑
                          o ∈
                            S.filter
                              (fun o ↦
                                (occurrenceValue o).re < 1 - b / Real.log R ∧
                                  (β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|)),
                          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  obtain ⟨H, hH, Y, hu⟩ := divisor_variable_middle_remainder (k := k) hβ hb (half_pos hε)
  obtain ⟨X, hx⟩ :=
    Filter.eventually_atTop.mp (eventually_middle_character_zeros_edge hτ hη (half_pos hε))
  refine ⟨H, hH, max X Y, ?_⟩
  filter_upwards [hu] with R hR
  intro y hy n T _ hn P hP S hT hr ht hm hav hS hd
  have h₁ := hx y ((le_max_left X Y).trans hy) n R hn hm T ht P hP
  have h₂ :=
    hR y ((le_max_right X Y).trans hy) S (NeZero.pos n) hT hr hm hav
      (hS.trans (ledger_antitone_re hlo (by linarith only [hτ]))) hd
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- A fixed-level density estimate for nJ ≥ N extends to all positive levels and
heights by increasing its constant. Sum the finite rectangle counts at the lowest
real part for the omitted levels and heights, retaining uniformity in σ. -/
theorem rectangle_density_of_large_product {A τ K : ℝ} (hA : 0 ≤ A) (N : ℕ)
    (h :
      ∀ n J : ℕ,
        0 < n →
          2 ≤ J →
          N ≤ n * J →
          ∀ σ : ℝ,
            τ ≤ σ →
              σ < 1 →
              (((occurrenceLedger n σ J).filter (fun o ↦ o.1.val + 1 ∣ n)).card : ℝ) ≤
                K * ((n : ℝ) * J) ^ (A * (1 - σ))) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ n J : ℕ,
          0 < n →
            2 ≤ J →
            ∀ σ : ℝ,
              τ ≤ σ →
                σ < 1 →
                (((occurrenceLedger n σ J).filter (fun o ↦ o.1.val + 1 ∣ n)).card : ℝ) ≤
                  C * ((n : ℝ) * J) ^ (A * (1 - σ)) := by
  let F (n J : ℕ) := (occurrenceLedger n τ J).card
  let M := ∑ n ∈ Finset.range N, ∑ J ∈ Finset.range N, F n J
  refine ⟨max K (M : ℝ), (Nat.cast_nonneg M).trans (le_max_right _ _), ?_⟩
  intro n J hn hJ σ hlo hhi
  have hbase : (1 : ℝ) ≤ (n : ℝ) * J :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hn)
      (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  have hp := Real.one_le_rpow hbase (mul_nonneg hA (sub_nonneg.mpr hhi.le))
  by_cases hl : N ≤ n * J
  · exact
      (h n J hn hJ hl σ hlo hhi).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hp))
  have hnN :=
    (Nat.le_mul_of_pos_right n ((by decide : 0 < 2).trans_le hJ)).trans_lt (lt_of_not_ge hl)
  have hJN := (Nat.le_mul_of_pos_left J hn).trans_lt (lt_of_not_ge hl)
  have hF : F n J ≤ M :=
    (Finset.single_le_sum (f := F n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hJN)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range N, F i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hnN))
  have hsub : occurrenceLedger n σ J ⊆ occurrenceLedger n τ J := by
    rw [← filter_ledger_re hlo hhi.le]
    exact Finset.filter_subset _ _
  have hb :=
    (Finset.card_le_card
          ((Finset.filter_subset (fun o : FamilyZeroOccurrence n ↦ o.1.val + 1 ∣ n) _).trans
            hsub)).trans
      hF
  exact
    (Nat.cast_le.mpr hb).trans
      ((le_max_right K (M : ℝ)).trans
        (le_mul_of_one_le_right ((Nat.cast_nonneg M).trans (le_max_right _ _)) hp))

open Classical in
/-- In a positive strip the divisor-filtered ledger counts exactly the completed zeros
of the nonprincipal characters at the original modulus, with their multiplicities. -/
theorem ledger_card_eq_level_count {R J n : ℕ} [NeZero n] (hn : n ≤ R) {σ : ℝ} (hσ : 0 < σ)
    (hhi : σ ≤ 1) :
    (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ n)).card : ℝ) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
        if hχ : χ ≠ 1 then completedZeroCount χ hχ σ J else 0 := by
  classical
  have he := level_character_zero_sum_eq (T := J) hn σ (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro χ hm
  have hχ := (Finset.mem_erase.mp hm).1
  have hprim := Arithmetic.primitiveCharacter_ne_one_of_ne_one hχ
  let F (p : Σ d : ℕ, DirichletCharacter ℂ d) : ℝ :=
    if h : p.1 = 0 then 0
    else
      letI : NeZero p.1 := ⟨h⟩
      if hne : p.2 ≠ 1 then completedZeroCount p.2 hne σ J else 0
  have hf := congrArg F (Arithmetic.forget_boundedPrimitiveCharacterLabel hn χ)
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [dite_eq_left hχ, completedCount_eq_primitive_of_pos hχ hprim hσ hhi (Nat.cast_nonneg J)]
  have hb := (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ hχ).2.2
  simpa only [F, Arithmetic.forgetBoundedCharacterLabel, Arithmetic.primitiveCharacterLabel,
    dite_eq_right (Nat.succ_ne_zero _), dite_eq_right χ.conductor_ne_zero, dite_eq_left hprim,
    dite_eq_left hb, completedZeroCount, completedMultiplicityCount,
    completed_divisor_eq_orderNat hb, Int.cast_natCast] using hf

end LogFreeDensity

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
