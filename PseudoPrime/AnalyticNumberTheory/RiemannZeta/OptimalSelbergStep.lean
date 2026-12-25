/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWeightedBlock

/-! # Dyadic increments of the Selberg normalizer -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Rewrite the Selberg normalizer as a sum of the squarefree
envelope divided by the index. The finite primorial divisor condition
is equivalent to squarefreeness through the cutoff. -/
theorem window_selberg_sum (n : ℕ) :
    windowSelberg n = ∑ m ∈ Finset.Ico 1 (n + 1), sieveBeta m * (1 / (m : ℝ)) := by
  unfold windowSelberg AGP.selbergTruncatedTotientSum
  rw [← Finset.sum_filter]
  let t := (windowPrimorial n).divisors.filter (fun m ↦ m ≤ n)
  have he : ∀ m : ℕ, m ∈ t ↔ Squarefree m ∧ m ≤ n := by
    intro m
    unfold t
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact
      ⟨fun h ↦ ⟨(window_primorial_squarefree n).squarefree_of_dvd h.1.1, h.2⟩, fun h ↦
        ⟨⟨NumberTheory.PrimeProducts.primeProductLECoprime_dvd_of_squarefree_le h.1 h.2
              (Nat.coprime_one_right _),
            (window_primorial_squarefree n).ne_zero⟩,
          h.2⟩⟩
  have hs : t ⊆ Finset.Ico 1 (n + 1) := fun m h ↦
    Finset.mem_Ico.mpr
      ⟨Nat.pos_of_ne_zero ((he m).mp h).1.ne_zero, Nat.lt_succ_of_le ((he m).mp h).2⟩
  refine Eq.trans (Finset.sum_congr (s₂ := t) rfl ?_) (Finset.sum_subset hs ?_)
  · intro m h
    have hm := ((he m).mp h).1
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.ne_zero)
    rw [sieveBeta, ite_eq_left hm, div_mul_div_comm, mul_comm (m.totient : ℝ),
      mul_div_mul_left _ _ hp.ne']
  · intro m h hn
    have hf : ¬Squarefree m := fun hm ↦
      hn ((he m).mpr ⟨hm, Nat.le_of_lt_succ (Finset.mem_Ico.mp h).2⟩)
    rw [sieveBeta, ite_eq_right_iff.mpr (fun h' ↦ (hf h').elim), zero_mul]

/-- The lower endpoint of the dyadic set at 2n-1 is n.
Thus (E4) applies to exactly the new terms of J(2n-1). -/
private theorem selberg_dyadic_eq {n : ℕ} (hn : 1 ≤ n) :
    sieveDyadic (↑(2 * n - 1 : ℕ) : ℝ) = Finset.Ico n (2 * n) := by
  ext m
  have hp : 0 < 2 * n := Nat.mul_pos (by decide) hn
  have ht : (0 : ℝ) < ↑(2 * n - 1 : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.le_mul_of_pos_right 2 hn))
  rw [sieve_dyadic_mem ht, Set.mem_Ioc, Finset.mem_Ico, Nat.cast_pred hp, Nat.cast_mul,
    Nat.cast_ofNat]
  have h : (n : ℝ) ≤ m ↔ n ≤ m := Nat.cast_le
  have he : m < 2 * n ↔ (m : ℝ) + 1 ≤ 2 * n := by
    rw [← Nat.succ_le_iff, ← Nat.cast_le (α := ℝ), Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat]
  rw [he]
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨Nat.le_of_not_lt (fun hf ↦ ?_), by linarith only [hu]⟩
    have hx := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt hf)
    rw [Nat.cast_succ] at hx
    linarith only [hx, hl]
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith only [h.mpr hl], by linarith only [hu]⟩

/-- Telescope the reciprocal squares against 1/(m-1) - 1/m
before applying Cauchy–Schwarz to the new terms. -/
private theorem selberg_sq_sum {n : ℕ} (hn : 15 ≤ n) :
    (∑ m ∈ Finset.Ico n (2 * n), (1 / (m : ℝ)) ^ 2) ≤
      1 / ((n : ℝ) - 1) - 1 / (2 * (n : ℝ) - 1) := by
  let f := fun m : ℕ ↦ -(1 / ((m : ℝ) - 1))
  have he := Finset.sum_Ico_sub f (Nat.le_mul_of_pos_left n (by decide : 0 < 2))
  apply le_trans (b := ∑ m ∈ Finset.Ico n (2 * n), (f (m + 1) - f m))
  · refine Finset.sum_le_sum fun m hm ↦ ?_
    have hp : (1 : ℝ) < m :=
      Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide : 1 < 15) (hn.trans (Finset.mem_Ico.mp hm).1))
    have ht := sub_pos.mpr hp
    have hu := zero_lt_one.trans hp
    unfold f
    rw [Nat.cast_succ, add_sub_cancel_right, neg_sub_neg, div_sub_div _ _ ht.ne' hu.ne', one_mul,
      mul_one, sub_sub_cancel, div_pow, one_pow, sq]
    exact
      div_le_div_of_nonneg_left zero_le_one (mul_pos ht hu)
        (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hu.le)
  rw [he]
  unfold f
  rw [neg_sub_neg, Nat.cast_mul, Nat.cast_ofNat]

/-- For n at least fifteen, Cauchy–Schwarz and (E4) bound the
square of the increment by 2.1n/(n-1), at most 1.5². -/
private theorem selberg_sq_budget {x : ℝ} (hx : 15 ≤ x) :
    2.1 * (2 * x - 1) * (1 / (x - 1) - 1 / (2 * x - 1)) ≤ 1.5 ^ 2 := by
  have hp : 0 < 2 * x - 1 := by linarith only [hx]
  have ht : 0 < x - 1 := by linarith only [hx]
  rw [div_sub_div _ _ ht.ne' hp.ne', mul_assoc 2.1, ← mul_div_assoc, mul_comm (x - 1) (2 * x - 1),
    mul_div_mul_left _ _ hp.ne', ← mul_div_assoc, div_le_iff₀ ht]
  linarith only [hx]

/-- From n ≥ 15, doubling a cutoff of the form n-1 adds at most
1.5 to J. This bounds all later terms in the four geometric sums. -/
theorem window_selberg_double {n : ℕ} (hn : 15 ≤ n) :
    windowSelberg (2 * n - 1) ≤ windowSelberg (n - 1) + 1.5 := by
  have hp : 1 ≤ n := le_trans (by decide) hn
  have ht : 1 ≤ 2 * n := Nat.mul_pos (by decide) hp
  have hb :=
    sieve_beta_mean (↑(2 * n - 1 : ℕ) : ℝ)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.le_mul_of_pos_right 2 hp)))
  rw [selberg_dyadic_eq hp, Nat.cast_pred ht, Nat.cast_mul, Nat.cast_ofNat] at hb
  rw [window_selberg_sum, window_selberg_sum, Nat.sub_add_cancel ht, Nat.sub_add_cancel hp, ←
    Finset.sum_Ico_consecutive _ hp (Nat.le_mul_of_pos_left n (by decide : 0 < 2))]
  apply add_le_add_right
  apply le_of_sq_le_sq _ (by norm_num only)
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ sieveBeta (fun m ↦ 1 / (m : ℝ))).trans
  have he : (15 : ℝ) ≤ n := by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hn
  exact
    (mul_le_mul hb (selberg_sq_sum hn) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by linarith only [he])).trans
      (selberg_sq_budget he)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
