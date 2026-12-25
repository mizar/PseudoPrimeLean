/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCellRow

/-! # Quadratic form bound for a frequency cell -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The correlation of two columns of a finite complex phase matrix.
Its norm is the nonnegative symmetric kernel used in the row test. -/
@[expose]
noncomputable def cellGram {ι : Type} (s : Finset ℕ) (E : ℕ → ι → ℂ) (i j : ι) : ℂ :=
  ∑ m ∈ s, E m i * starRingEnd ℂ (E m j)

/-- Conjugation swaps the two columns, hence their correlation
has symmetric norm. This lets a row bound control both indices. -/
private theorem cell_gram_symm {ι : Type} (s : Finset ℕ) (E : ℕ → ι → ℂ) (i j : ι) :
    ‖cellGram s E i j‖ = ‖cellGram s E j i‖ := by
  rw [← Complex.norm_conj, cellGram, cellGram, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, starRingEnd_self_apply, mul_comm]

/-- Expand the squared norm and move the sum over m inside the
two column sums to expose cancellation in each correlation. -/
private theorem cell_energy_eq {ι : Type} (s : Finset ℕ) (t : Finset ι) (B : ι → ℂ)
    (E : ℕ → ι → ℂ) :
    ((∑ m ∈ s, ‖∑ i ∈ t, B i * E m i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ t, ∑ j ∈ t, B i * starRingEnd ℂ (B j) * cellGram s E i j := by
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cellGram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul]
  ring

/-- A row bound controls the sum weighted by squared coefficients
on one index. The symmetric other half has the same bound. -/
private theorem cell_half_bound {ι : Type} (s : Finset ℕ) (t : Finset ι) (B : ι → ℂ) (E : ℕ → ι → ℂ)
    {C : ℝ} (hr : ∀ i ∈ t, (∑ j ∈ t, ‖cellGram s E i j‖) ≤ C) :
    (∑ i ∈ t, ∑ j ∈ t, ‖B i‖ ^ 2 * ‖cellGram s E i j‖) ≤ (∑ i ∈ t, ‖B i‖ ^ 2) * C := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)

/-- The squared norm of a finite matrix applied to B is bounded
by the maximal absolute Gram row sum times the squared norm of B.
Pair the two orientations before using the row test. -/
theorem cell_energy_bound {ι : Type} (s : Finset ℕ) (t : Finset ι) (B : ι → ℂ) (E : ℕ → ι → ℂ)
    {C : ℝ} (hr : ∀ i ∈ t, (∑ j ∈ t, ‖cellGram s E i j‖) ≤ C) :
    (∑ m ∈ s, ‖∑ i ∈ t, B i * E m i‖ ^ 2) ≤ (∑ i ∈ t, ‖B i‖ ^ 2) * C := by
  let f := fun i j ↦ ‖B i‖ ^ 2 * ‖cellGram s E i j‖
  have hh := cell_half_bound s t B E hr
  have hp : 0 ≤ ∑ m ∈ s, ‖∑ i ∈ t, B i * E m i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Complex.norm_of_nonneg hp, cell_energy_eq]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ i ∈ t, ∑ j ∈ t, (f i j + f j i) / 2)
  · refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    unfold f
    rw [norm_mul, norm_mul, Complex.norm_conj, cell_gram_symm s E j i]
    linarith only [mul_nonneg (sq_nonneg (‖B i‖ - ‖B j‖)) (norm_nonneg (cellGram s E i j))]
  · simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ f j i)]
    change (∑ i ∈ t, ∑ j ∈ t, f i j) ≤ _ at hh
    linarith only [hh]

/-- For a cell of frequencies with fixed gcd and balanced width,
a bound on each distinct column correlation suffices for (E3)'s
local energy estimate. Unit norm of the phases controls the diagonal. -/
theorem sieve_cell_energy {s : Finset ℕ} {t : Finset (ℕ × ℕ)} {D V U F W a b w : ℝ} {l : ℕ}
    (hd : 0 < D) (hv : 0 < V) (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p)
    (hc : ∀ p ∈ t, sieveRatio D V p ∈ Set.Icc a b) (hw : b - a ≤ w) (hu : 0 < U) (hf : 0 < F)
    (he : 3 * (D * V / (l : ℝ) ^ 2) * w = W) (hb : W ^ 3 * F = U ^ 2 * (D * V / (l : ℝ) ^ 2))
    (B : ℕ × ℕ → ℂ) (E : ℕ → ℕ × ℕ → ℂ) (hs : (s.card : ℝ) ≤ U) (hn : ∀ m ∈ s, ∀ p ∈ t, ‖E m p‖ = 1)
    (hoff :
      ∀ q ∈ t,
        ∀ p ∈ t,
          p ≠ q →
            let d := |sieveRatio D V p - sieveRatio D V q|
            ‖cellGram s E q p‖ ≤ 7 * Real.sqrt (F * d) + 5 * U / Real.sqrt (F * d)) :
    (∑ m ∈ s, ‖∑ p ∈ t, B p * E m p‖ ^ 2) ≤ (∑ p ∈ t, ‖B p‖ ^ 2) * (2.35 * U + 8.17 * W ^ 2) := by
  refine cell_energy_bound s t B E fun q hq ↦ ?_
  refine sieve_cell_row hd hv hl hp hc hw hu hf he hb hq _ ?_ (hoff q hq)
  unfold cellGram
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans ?_
  · intro m hm
    rw [norm_mul, Complex.norm_conj, hn m hm q hq, one_mul]
  · rw [nsmul_eq_mul, mul_one]
    exact hs

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
