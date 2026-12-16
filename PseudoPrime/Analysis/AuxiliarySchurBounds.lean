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
    apply le_of_eq
    rw [← div_div, sq, mul_assoc (m j), mul_assoc (h j), mul_div_cancel₀ _ (hh j hj).ne']
    ring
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
    have hi' := mul_inv_cancel₀ (hh i hi).ne'
    have hj' := mul_inv_cancel₀ (hh j hj).ne'
    simp only [div_eq_mul_inv, mul_inv_rev]
    have he :=
      congrArg (fun u : ℝ => m i * m j * b i * b j * K i j * u ^ 2)
        (show h i * (h i)⁻¹ * (h j * (h j)⁻¹) = 1 by rw [hi', hj', one_mul])
    convert he using 1 <;> ring
  have hdiag : (∑ i ∈ s, m' i * (b' i) ^ 2) = ∑ i ∈ s, m i * (b i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [m', b']
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (hh i hi).ne']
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

/-- For frequencies -1, 0, 1 and middle weight h, the scaled Gram row
equals 1+8/(5h) in the middle and 3/2+4h/5 at either endpoint when h is positive. -/
theorem three_frequency_row (h : ℝ) (hh : 0 < h) (i : Fin 3) :
    (∑ j : Fin 3, gramKernel ((i.val : ℝ) - j.val) * (if j = 1 then h else 1)) /
        (if i = 1 then h else 1) =
      if i = 1 then 1 + 8 / (5 * h) else 3 / 2 + 4 * h / 5 := by
  have htwo : (2 : Fin 3).val = 2 := rfl
  fin_cases i <;> rw [Fin.sum_univ_three] <;>
    norm_num only [gramKernel, htwo, Fin.isValue, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
      Fin.reduceEq, ite_true, ite_false, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · ring
  · rw [← div_div, one_add_div hh.ne']
    ring
  · ring

/-- For an ordered sequence with gaps at least one, each Gram kernel is
bounded by its value on equally spaced indices. -/
theorem gramKernel_le_of_unit_gaps {N : ℕ} (γ : Fin (N + 1) → ℝ)
    (hg : ∀ k : Fin N, 1 ≤ γ k.succ - γ k.castSucc) (i j : Fin (N + 1)) :
    gramKernel (γ i - γ j) ≤ gramKernel ((i.val : ℝ) - j.val) := by
  have hm : Monotone (fun k : Fin (N + 1) ↦ γ k - (k.val : ℝ)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith only [hg k]
  have ordered (a b : Fin (N + 1)) (hab : a ≤ b) :
    gramKernel (γ b - γ a) ≤ gramKernel ((b.val : ℝ) - a.val) := by
    have h₀ : (0 : ℝ) ≤ b.val - (a.val : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hab)
    have hd : (b.val : ℝ) - a.val ≤ γ b - γ a := by linarith only [hm hab]
    exact
      div_le_div_of_nonneg_left (by norm_num only)
        (add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg _))
        (add_le_add_right ((sq_le_sq₀ h₀ (h₀.trans hd)).mpr hd) _)
  rcases le_total j i with h | h
  · exact ordered j i h
  · rw [gramKernel_sub_comm (γ i), gramKernel_sub_comm (i.val : ℝ)]
    exact ordered i j h

/-- Three ordered frequencies with adjacent gaps at least one have Schur energy
constant 169/70, by comparison of each weighted row with the equally spaced row. -/
theorem energy_three_of_unit_gaps (γ : Fin 3 → ℝ) (a : Fin 3 → ℂ)
    (hg : ∀ k : Fin 2, 1 ≤ γ k.succ - γ k.castSucc) :
    energy (exponentialSum Finset.univ γ a) ≤ 169 / 70 * ∑ i, ‖a i‖ ^ 2 := by
  let h (i : Fin 3) : ℝ := if i = 1 then 8 / 7 else 1
  have hrow (i : Fin 3) :
    (∑ j : Fin 3, gramKernel ((i.val : ℝ) - j.val) * h j) / h i ≤ 169 / 70 := by
    rw [show (∑ j : Fin 3, gramKernel ((i.val : ℝ) - j.val) * h j) / h i = _ from
        three_frequency_row (8 / 7) (by norm_num only) i]
    split_ifs <;> norm_num only
  have hpos (i : Fin 3) : 0 < h i := by
    dsimp only [h]; split_ifs <;> norm_num only
  have hE :=
    energy_le_of_aux_rows Finset.univ γ (fun _ ↦ 1) h a (fun _ _ ↦ zero_le_one) (fun i _ ↦ hpos i)
      (R := 169 / 70)
      (fun i _ ↦ by
        simp only [one_mul]
        apply le_trans _ (hrow i)
        apply div_le_div_of_nonneg_right _ (hpos i).le
        exact
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (gramKernel_le_of_unit_gaps γ hg i j) (hpos j).le)
  simpa only [Complex.ofReal_one, one_mul] using hE

/-- At the three consecutive frequencies, the auxiliary weights 1, 8/7, 1
give energy constant 169/70 for every complex coefficient vector. -/
theorem energy_three_frequencies (a : Fin 3 → ℂ) :
    energy (exponentialSum Finset.univ (fun i : Fin 3 ↦ (i.val : ℝ) - 1) a) ≤
      169 / 70 * ∑ i, ‖a i‖ ^ 2 := by
  apply energy_three_of_unit_gaps
  intro k
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  linarith only

/-- The unscaled maximum row is 13/5 and the scaled maximum is 169/70,
a relative saving of 1/14 in the three-frequency Schur constant. -/
theorem three_frequency_row_saving :
    max (3 / 2 + 4 * 1 / 5 : ℝ) (1 + 8 / (5 * 1)) = 13 / 5 ∧
      max (3 / 2 + 4 * (8 / 7) / 5 : ℝ) (1 + 8 / (5 * (8 / 7))) = 169 / 70 ∧
      1 - (169 / 70 : ℝ) / (13 / 5) = 1 / 14 := by
  norm_num only [max_def, ite_true, ite_false, and_self]

/-- One auxiliary row bound controls every height prefix, by cutting only the
coefficients and bounding their weighted squared norms. -/
theorem energy_prefix_le_aux_rows {ι : Type*} (s : Finset ι) (γ m h : ι → ℝ) (a : ι → ℂ) {R : ℝ}
    (hR0 : 0 ≤ R) (hm : ∀ i ∈ s, 0 ≤ m i) (hh : ∀ i ∈ s, 0 < h i)
    (hR : ∀ i ∈ s, (∑ j ∈ s, m j * h j * gramKernel (γ i - γ j)) ≤ R * h i) (t : ℝ) :
    energy (exponentialSum s γ (heightCoefficients γ (fun i ↦ (m i : ℂ) * a i) t)) ≤
      R * ∑ i ∈ s, m i * ‖a i‖ ^ 2 := by
  rw [heightCoefficients_real_mul]
  have he :=
    energy_le_of_aux_rows s γ m h (heightCoefficients γ a t) hm hh
      (fun i hi ↦ by
        apply (div_le_iff₀ (hh i hi)).mpr
        simpa only [mul_right_comm] using hR i hi)
  have hl :=
    Finset.sum_le_sum (s := s)
      (fun i hi ↦
        mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_heightCoefficients_le γ a t i))
          (hm i hi))
  exact he.trans (mul_le_mul_of_nonneg_left hl hR0)

/-- Auxiliary Gram rows control the actual height block through the Abel
and Sobolev estimates, using the same budget for every intermediate prefix. -/
theorem block_point_le_aux_rows {ι : Type*} (s : Finset ι) (γ m h : ι → ℝ) (a : ι → ℂ) {U T R : ℝ}
    (hU : 0 ≤ U) (hUT : U ≤ T) (hR0 : 0 ≤ R) (hm : ∀ i ∈ s, 0 ≤ m i) (hh : ∀ i ∈ s, 0 < h i)
    (hR : ∀ i ∈ s, (∑ j ∈ s, m j * h j * gramKernel (γ i - γ j)) ≤ R * h i) :
    ‖exponentialSum s γ (heightCoefficients γ (fun i ↦ (m i : ℂ) * a i) T) 0 -
            exponentialSum s γ (heightCoefficients γ (fun i ↦ (m i : ℂ) * a i) U) 0‖ ^
        2 ≤
      4 * (1 + 2 * T - U) * (R * ∑ i ∈ s, m i * ‖a i‖ ^ 2) := by
  apply
    block_point_le_of_prefix s γ (fun i ↦ (m i : ℂ) * a i) hU hUT
      (mul_nonneg hR0 (Finset.sum_nonneg (fun i hi ↦ mul_nonneg (hm i hi) (sq_nonneg _))))
  exact fun t ht ↦ energy_prefix_le_aux_rows s γ m h a hR0 hm hh hR t

end PseudoPrime.Analysis.ExponentialMeanSquare
