/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialMeanSquareSchur

/-! # Auxiliary positive weights in finite Schur estimates -/

public section

namespace PseudoPrime.Analysis.FiniteSymmetricKernel

/-- A positive auxiliary weight `h` changes the row budget to
`Σⱼ mⱼ Kᵢⱼ hⱼ / hᵢ`. Rescale both the kernel and the multiplicity
weights in the symmetric Schur inequality, then cancel the auxiliary
factors in the quadratic form and its diagonal norm. -/
theorem quadratic_le_of_aux_rows {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ) (m b h : ι → ℝ) {R : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hh : ∀ i ∈ s, 0 < h i) (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hKs : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) (hR : ∀ i ∈ s, (∑ j ∈ s, m j * K i j * h j) / h i ≤ R) :
    ∑ i ∈ s, ∑ j ∈ s, m i * m j * b i * b j * K i j ≤ R * ∑ i ∈ s, m i * (b i) ^ 2 := by
  let K' := fun i j ↦ K i j / (h i * h j)
  let m' := fun i ↦ m i * (h i) ^ 2
  let b' := fun i ↦ b i / h i
  have hrow (i : ι) (hi : i ∈ s) : ∑ j ∈ s, m' j * K' i j ≤ R := by
    refine le_trans ?_ (hR i hi)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    dsimp only [K', m']
    exact
      le_of_eq
        (by
          field_simp (discharger :=
            first
            | exact (hh i hi).ne'
            | exact (hh j hj).ne'))
  have hq :=
    quadratic_le_of_rows s K' m' b' (fun i hi ↦ mul_nonneg (hm i hi) (sq_nonneg _))
      (fun i hi j hj ↦ div_nonneg (hK i hi j hj) (mul_nonneg (hh i hi).le (hh j hj).le))
      (fun i hi j hj ↦ by
        dsimp only [K']; rw [hKs i hi j hj, mul_comm (h i) (h j)])
      hrow
  have hquad :
    (∑ i ∈ s, ∑ j ∈ s, m' i * m' j * b' i * b' j * K' i j) =
      ∑ i ∈ s, ∑ j ∈ s, m i * m j * b i * b j * K i j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [K', m', b']
    field_simp (discharger :=
      first
      | exact (hh i hi).ne'
      | exact (hh j hj).ne')
  have hdiag : (∑ i ∈ s, m' i * (b' i) ^ 2) = ∑ i ∈ s, m i * (b i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [m', b']
    field_simp (discharger := exact (hh i hi).ne')
  rwa [hquad, hdiag] at hq

end PseudoPrime.Analysis.FiniteSymmetricKernel

namespace PseudoPrime.Analysis.ExponentialMeanSquare

/-- For the finite exponential energy, a positive auxiliary weight
can replace the unscaled row cap by any valid scaled cap. The actual
energy and multiplicity-weighted coefficient norm keep their original weights. -/
theorem energy_le_of_aux_rows {ι : Type*} (s : Finset ι) (γ m h : ι → ℝ) (a : ι → ℂ) {R : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hh : ∀ i ∈ s, 0 < h i)
    (hR : ∀ i ∈ s, (∑ j ∈ s, m j * gramKernel (γ i - γ j) * h j) / h i ≤ R) :
    energy (exponentialSum s γ (fun i ↦ (m i : ℂ) * a i)) ≤ R * ∑ i ∈ s, m i * ‖a i‖ ^ 2 := by
  have he := energy_le_norm_gram s γ (fun i ↦ (m i : ℂ) * a i)
  have hs :=
    FiniteSymmetricKernel.quadratic_le_of_aux_rows s (fun i j ↦ gramKernel (γ i - γ j)) m
      (fun i ↦ ‖a i‖) h hm hh (fun i _ j _ ↦ gramKernel_nonneg _)
      (fun i _ j _ ↦ gramKernel_sub_comm _ _) hR
  refine he.trans (le_trans ?_ hs)
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hm i hi), Complex.norm_of_nonneg (hm j hj)]
  exact le_of_eq (by ring)

end PseudoPrime.Analysis.ExponentialMeanSquare
