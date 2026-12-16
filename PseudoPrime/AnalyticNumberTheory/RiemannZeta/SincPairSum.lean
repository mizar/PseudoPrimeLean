/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPairPhase

/-! # Sum the savings from disjoint ordinate pairs -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a list of pairs from a finite index type, add any lower bounds on
their combined nonnegative weights. Distinct endpoints let the sum extend
to the full index set without counting an endpoint twice. -/
private theorem disjoint_pair_sum {α : Type} {n : ℕ} (ps : List α) (i j : α → Fin n) (c : α → ℝ)
    (f : Fin n → ℝ) (hd : (ps.flatMap fun p => [i p, j p]).Nodup) (hf : ∀ k, 0 ≤ f k)
    (hc : ∀ p ∈ ps, c p ≤ f (i p) + f (j p)) : (ps.map c).sum ≤ ∑ k, f k := by
  let ks := ps.flatMap fun p => [i p, j p]
  apply
    le_trans _
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ks.toFinset) (fun k _ _ => hf k))
  rw [List.sum_toFinset f hd]
  clear hd ks
  induction ps with
  | nil => exact le_rfl
  | cons p ps
    ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [← add_assoc]
    exact add_le_add (hc p List.mem_cons_self) (ih (fun q h => hc q (List.mem_cons_of_mem _ h)))

/-- For either sign of the real phase sum, the unused part of each
reciprocal bound is nonnegative. On disjoint pairs these unused parts
pay for the certified savings. -/
private theorem signed_pair_sum {α : Type} {n : ℕ} (ps : List α) (i j : α → Fin n) (c : α → ℝ)
    (g : Fin n → ℝ) (v s : ℝ) (hs : |s| = 1) (hg : ∀ k, 0 < g k)
    (hd : (ps.flatMap fun p => [i p, j p]).Nodup)
    (hc :
      ∀ p ∈ ps,
        |ordinateTerm v (g (i p)) + ordinateTerm v (g (j p))| ≤ 2 / g (i p) + 2 / g (j p) - c p) :
    (ps.map c).sum ≤ (∑ k, 2 / g k) - s * zeroHeadPhase g v := by
  have h (u : ℝ) : s * u ≤ |u| := by simpa only [abs_mul, hs, one_mul] using le_abs_self (s * u)
  rw [zeroHeadPhase_eq_sum_terms, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply disjoint_pair_sum ps i j c _ hd
  · exact fun k => sub_nonneg.mpr ((h _).trans (abs_ordinateTerm_le (hg k)))
  · intro p hp
    have hu := (h _).trans (hc p hp)
    linarith only [hu]

/-- For positive ordinates and real v, absolute pair bounds on disjoint
indices save their total credit from the reciprocal majorant of the head.
Apply the same list of pairs to both signs. -/
theorem zeroHeadPhase_le_of_pairs {α : Type} {n : ℕ} (ps : List α) (i j : α → Fin n) (c : α → ℝ)
    (g : Fin n → ℝ) (v : ℝ) (hg : ∀ k, 0 < g k) (hd : (ps.flatMap fun p => [i p, j p]).Nodup)
    (hc :
      ∀ p ∈ ps,
        |ordinateTerm v (g (i p)) + ordinateTerm v (g (j p))| ≤ 2 / g (i p) + 2 / g (j p) - c p) :
    |zeroHeadPhase g v| ≤ (∑ k, 2 / g k) - (ps.map c).sum := by
  have h := signed_pair_sum ps i j c g v
  exact
    abs_le.mpr
      ⟨by linarith only [h (-1) (by norm_num only [abs_neg, abs_one]) hg hd hc], by
        linarith only [h 1 abs_one hg hd hc]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
