/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.Growth

/-! # Totient-sensitive bounds for nonprincipal Dirichlet characters -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- The norms of a character over one complete residue system sum to the
totient of the modulus, since every unit has norm one and every other
residue contributes zero. -/
private theorem char_norm_sum_eq_totient {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (∑ x : ZMod N, ‖χ x‖) = Nat.totient N := by
  let U := (Finset.univ : Finset (ZMod N)ˣ).image (fun u : (ZMod N)ˣ ↦ (u : ZMod N))
  have hz (x : ZMod N) (_ : x ∈ Finset.univ) (hx : x ∉ U) : ‖χ x‖ = 0 := by
    have hn : ¬IsUnit x := fun h ↦
      hx (Finset.mem_image.mpr ⟨h.unit, Finset.mem_univ _, h.unit_spec⟩)
    rw [MulChar.map_nonunit χ hn, norm_zero]
  rw [← Finset.sum_subset (Finset.subset_univ U) hz]
  change (∑ x ∈ Finset.univ.image (fun u : (ZMod N)ˣ ↦ (u : ZMod N)), ‖χ x‖) = _
  rw [Finset.sum_image (fun _ _ _ _ he ↦ Units.val_injective he)]
  simp only [DirichletCharacter.unit_norm_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ZMod.card_units_eq_totient]

/-- A nonprincipal character sums to zero over all residues. Bounding a
subsum by its own unit mass and by the complementary unit mass gives a
bound of half the totient for any subset of residues. -/
theorem norm_char_subset_le_totient_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (S : Finset (ZMod N)) : ‖∑ x ∈ S, χ x‖ ≤ (Nat.totient N : ℝ) / 2 := by
  let T := (Finset.univ : Finset (ZMod N)) \ S
  have hsplit := Finset.sum_sdiff (f := fun x ↦ χ x) (Finset.subset_univ S)
  rw [MulChar.sum_eq_zero_of_ne_one hχ] at hsplit
  have he : (∑ x ∈ S, χ x) = -(∑ x ∈ T, χ x) := eq_neg_of_add_eq_zero_right hsplit
  have hmass := Finset.sum_sdiff (f := fun x ↦ ‖χ x‖) (Finset.subset_univ S)
  rw [char_norm_sum_eq_totient χ] at hmass
  have hs := norm_sum_le S (fun x ↦ χ x)
  have ht := norm_sum_le T (fun x ↦ χ x)
  rw [← norm_neg (∑ x ∈ T, χ x), ← he] at ht
  change (∑ x ∈ T, ‖χ x‖) + (∑ x ∈ S, ‖χ x‖) = _ at hmass
  linarith only [hs, ht, hmass]

/-- A block of at most one period maps injectively to residues. Apply the
half-totient bound to its image under the shifted natural cast. -/
private theorem norm_char_short_block {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (a : ℕ) {n : ℕ} (hn : n ≤ N) :
    ‖∑ j ∈ Finset.range n, χ (a + 1 + j : ℕ)‖ ≤ (Nat.totient N : ℝ) / 2 := by
  let f := fun j : ℕ ↦ ((a + 1 + j : ℕ) : ZMod N)
  have hinj := (bijOn_natCast_add_one_add (N := N) a).injOn
  have hsub : (Finset.range n : Set ℕ) ⊆ (Finset.range N : Set ℕ) := Finset.range_mono hn
  have h := norm_char_subset_le_totient_half hχ ((Finset.range n).image f)
  rw [Finset.sum_image (hinj.mono hsub)] at h
  exact h

/-- A partial sum of a nonprincipal character on any block of naturals
starting at `a+1` has norm at most half the modulus totient. Remove full
periods before comparing the surviving residues with their complement. -/
theorem norm_char_block_le_totient_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (a n : ℕ) : ‖∑ j ∈ Finset.range n, χ (a + 1 + j : ℕ)‖ ≤ (Nat.totient N : ℝ) / 2 := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hn : n ≤ N
    · exact norm_char_short_block hχ a hn
    have hn' : N < n := Nat.lt_of_not_ge hn
    have hfull : (∑ j ∈ Finset.range N, χ (a + 1 + j : ℕ)) = 0 := by
      have h := character_sum_period_eq_zero hχ a
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range] at h
      change (∑ j ∈ Finset.range (a + N + 1 - (a + 1)), χ (a + 1 + j : ℕ)) = 0 at h
      simpa only [Nat.add_right_comm a N 1, Nat.add_sub_cancel_left] using h
    conv_lhs => rw [← Nat.add_sub_of_le hn'.le, Finset.sum_range_add, hfull, zero_add]
    have he (j : ℕ) : (a + 1 + (N + j) : ℕ) = a + N + 1 + j := by ac_rfl
    simp only [he]
    exact ih (n - N) (Nat.sub_lt (Nat.zero_lt_of_lt hn') (NeZero.pos N)) (a + N)

/-- A nonprincipal character sums to at most half the totient in norm
on any half-open interval of naturals. Translate the interval by one full
period so the positive-block estimate also applies when the start is zero. -/
theorem norm_sum_Ico_le_totient_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (a n : ℕ) : ‖∑ j ∈ Finset.Ico a (a + n), χ j‖ ≤ (Nat.totient N : ℝ) / 2 := by
  have ha : 0 < a + N := (NeZero.pos N).trans_le (Nat.le_add_left N a)
  have hstart : a + N - 1 + 1 = a + N := Nat.sub_add_cancel (Nat.succ_le_of_lt ha)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simpa only [hstart, Nat.cast_add, ZMod.natCast_self, add_zero] using
    norm_char_block_le_totient_half hχ (a + N - 1) n

/-- A partial sum starting at one has norm at most half the totient.
This specializes the shifted block bound to the input of Abel summation. -/
theorem norm_sum_Icc_le_totient_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ (Nat.totient N : ℝ) / 2 := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  change ‖∑ j ∈ Finset.range (n + 1 - 1), χ (1 + j : ℕ)‖ ≤ (Nat.totient N : ℝ) / 2
  simpa only [Nat.add_sub_cancel_right, zero_add] using norm_char_block_le_totient_half hχ 0 n

/-- With a uniform norm bound `C` on the partial sums of a nonprincipal
character, its L-function on the positive real half-plane has norm at most
`C * ‖s‖ / s.re`. Keep the bound abstract when estimating the Abel integral. -/
theorem norm_lFunction_le_of_sum_bound {N : ℕ} [NeZero N] (hN : 1 < N) {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {C : ℝ} (hC : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ C * ‖s‖ / s.re := by
  rw [L_eq_mul_abelIntegral_of_re_pos hN hχ hs, norm_mul]
  have hpow : -(s.re + 1) < -1 := by linarith only [hs]
  have hint : (∫ t in Set.Ioi (1 : ℝ), C * t ^ (-(s.re + 1))) = C / s.re := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hpow zero_lt_one,
      show -(s.re + 1) + 1 = -s.re by ring, Real.one_rpow, neg_div_neg_eq, mul_one_div]
  have hI :
    ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ ≤ C / s.re := by
    rw [← hint]
    refine
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ norm_nonneg _)
          ((integrableOn_Ioi_rpow_of_lt hpow zero_lt_one).const_mul C) ?_)
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht₀ := zero_lt_one.trans (Set.mem_Ioi.mp ht)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀,
      show (-s - 1).re = -(s.re + 1)
        by
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
        ring,
      mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.rpow_nonneg ht₀.le _)
  exact (mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (by ring)

/-- On the half-plane `s.re ≥ 1/2`, a nonprincipal character has
`‖L(s,χ)‖ ≤ φ(N) * ‖s‖`. The partial-sum improvement cancels the factor
two from bounding the reciprocal of the real part. -/
theorem norm_lFunction_le_totient {N : ℕ} [NeZero N] (hN : 1 < N) {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (Nat.totient N : ℝ) * ‖s‖ := by
  have hs₀ : 0 < s.re := (by norm_num only : (0 : ℝ) < 1 / 2).trans_le hs
  refine (norm_lFunction_le_of_sum_bound hN hχ (norm_sum_Icc_le_totient_half hχ) hs₀).trans ?_
  apply (div_le_iff₀ hs₀).2
  have h :=
    mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg (Nat.totient N)) (norm_nonneg s))
  linarith only [h]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
