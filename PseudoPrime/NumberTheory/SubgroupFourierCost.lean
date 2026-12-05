/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.SubgroupAnnihilator
import PseudoPrime.NumberTheory.CharacterTracePenalty

/-! # Fourier cost bounds from subgroup averages -/

@[expose] public section

namespace PseudoPrime.NumberTheory

variable {n : ℕ} [NeZero n]

/-- The normalized Fourier coefficient of a real function on the units mod
`n`, formed using the conjugate of the character value and counting measure. -/
noncomputable def unitFourierCoeff (F : (ZMod n)ˣ → ℝ) (χ : DirichletCharacter ℂ n) : ℂ :=
  (∑ u : (ZMod n)ˣ, (F u : ℂ) * (starRingEnd ℂ) (χ (u : ZMod n))) / (Fintype.card (ZMod n)ˣ : ℂ)

/-- The principal coefficient is the real average on the full unit group. -/
theorem unitFourierCoeff_one (F : (ZMod n)ˣ → ℝ) :
    unitFourierCoeff F (1 : DirichletCharacter ℂ n) =
      ((∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ) : ℝ) := by
  simp only [unitFourierCoeff, MulChar.one_apply, Units.isUnit, map_one, mul_one,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]

/-- Summing the normalized coefficients over the annihilator of `H` gives
the normalized average on `H`. Orthogonality removes all units outside `H`. -/
theorem sum_unitFourierCoeff_ann (F : (ZMod n)ˣ → ℝ) (H : Subgroup (ZMod n)ˣ) :
    letI : Fintype H := Fintype.ofFinite H
    (∑ χ : subgroupAnnihilator H, unitFourierCoeff F χ.val) =
      ((∑ u : H, F u.val) / (Fintype.card H : ℝ) : ℝ) := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let V := Fintype.card (ZMod n)ˣ
  let W := Fintype.card H
  have hidx : (W : ℂ) * (H.index : ℂ) = V := by
    exact_mod_cast (by simpa only [W, V, Nat.card_eq_fintype_card] using H.card_mul_index)
  have hW : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hV : (V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have horth (u : (ZMod n)ˣ) :
    (∑ χ : subgroupAnnihilator H, (starRingEnd ℂ) (χ.val (u : ZMod n))) =
      if u ∈ H then (H.index : ℂ) else 0 := by
    rw [← map_sum]
    by_cases hu : u ∈ H
    · rw [sum_subgroupAnnihilator_eq_index H hu, map_natCast, ite_eq_left hu]
    · rw [sum_subgroupAnnihilator_eq_zero H hu, map_zero, ite_eq_right hu]
  unfold unitFourierCoeff
  rw [← Finset.sum_div, Finset.sum_comm]
  have hsum :
    (∑ u : (ZMod n)ˣ,
        ∑ χ : subgroupAnnihilator H, (F u : ℂ) * (starRingEnd ℂ) (χ.val (u : ZMod n))) =
      (∑ u : H, (F u.val : ℂ)) * (H.index : ℂ) := by
    calc
      _ = ∑ u : (ZMod n)ˣ, (F u : ℂ) * (if u ∈ H then (H.index : ℂ) else 0) := by
        exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, horth]
      _ = _ := by
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_mul]
        exact
          Finset.sum_subtype (p := fun u : (ZMod n)ˣ ↦ u ∈ H) (F := inferInstance) _
            (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
  rw [hsum, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  change _ / (V : ℂ) = _ / (W : ℂ)
  apply (div_eq_div_iff hV hW).mpr
  rw [← hidx]
  ring

/-- A real function nonpositive on `H` has full-group average at most the
sum of the absolute nonprincipal coefficients in the annihilator of `H`. -/
theorem unit_mean_le_ann_norm (F : (ZMod n)ˣ → ℝ) (H : Subgroup (ZMod n)ˣ) (hF : ∀ u ∈ H, F u ≤ 0) :
    letI : DecidableEq (subgroupAnnihilator H) := Classical.decEq _
    (∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ) ≤
      ∑ χ ∈ Finset.univ.erase (1 : subgroupAnnihilator H), ‖unitFourierCoeff F χ.val‖ := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let : DecidableEq (subgroupAnnihilator H) := Classical.decEq _
  have h := congrArg Complex.re (sum_unitFourierCoeff_ann F H)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : subgroupAnnihilator H)), Subgroup.coe_one,
    unitFourierCoeff_one] at h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum] at h
  have hnonpos : (∑ u : H, F u.val) / (Fintype.card H : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun u _ ↦ hF u.val u.property)
      (Nat.cast_nonneg _)
  calc
    _ ≤ -(∑ χ ∈ Finset.univ.erase (1 : subgroupAnnihilator H), (unitFourierCoeff F χ.val).re) := by
      linarith only [h, hnonpos]
    _ ≤ _ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun χ _ ↦ (neg_le_abs _).trans (Complex.abs_re_le_norm _)

/-- If every nonprincipal annihilator character has weight at least `c`,
the total nonprincipal Fourier cost of a function nonpositive on `H` is at
least `c` times its full-group mean. Extra characters contribute nonnegatively. -/
theorem unit_fourier_cost_ge (F : (ZMod n)ˣ → ℝ) (H : Subgroup (ZMod n)ˣ) (hF : ∀ u ∈ H, F u ≤ 0)
    (w : DirichletCharacter ℂ n → ℝ) (hw : ∀ χ, 0 ≤ w χ) {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ χ ∈ subgroupAnnihilator H, χ ≠ 1 → c ≤ w χ) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    ((∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ)) * c ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ n), ‖unitFourierCoeff F χ‖ * w χ := by
  classical
  let : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
  let : DecidableEq (subgroupAnnihilator H) := Classical.decEq _
  let S := Finset.univ.erase (1 : subgroupAnnihilator H)
  let E : subgroupAnnihilator H ↪ DirichletCharacter ℂ n := ⟨Subtype.val, Subtype.val_injective⟩
  have hne (χ : subgroupAnnihilator H) (hχ : χ ∈ S) : χ.val ≠ 1 := by
    intro he
    exact (Finset.mem_erase.mp hχ).1 (Subtype.ext he)
  calc
    _ ≤ (∑ χ ∈ S, ‖unitFourierCoeff F χ.val‖) * c :=
      mul_le_mul_of_nonneg_right (unit_mean_le_ann_norm F H hF) hc
    _ ≤ ∑ χ ∈ S, ‖unitFourierCoeff F χ.val‖ * w χ.val := by
      rw [Finset.sum_mul]
      exact
        Finset.sum_le_sum fun χ hχ ↦
          mul_le_mul_of_nonneg_left (hmin χ.val χ.property (hne χ hχ)) (norm_nonneg _)
    _ ≤ _ := by
      have hmap :
        (∑ χ ∈ S, ‖unitFourierCoeff F χ.val‖ * w χ.val) =
          ∑ χ ∈ S.map E, ‖unitFourierCoeff F χ‖ * w χ := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      refine
        Finset.sum_le_sum_of_subset_of_nonneg (fun χ hχ ↦ ?_)
          (fun χ _ _ ↦ mul_nonneg (norm_nonneg _) (hw χ))
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_map.mp hχ
      exact Finset.mem_erase.mpr ⟨hne ψ hψ, Finset.mem_univ _⟩

/-- If the nonprincipal annihilator conductors are at least `m`, a function
nonpositive on the subgroup pays at least its mean times `log m`. This is the
logarithmic conductor cost used in the Miller–Rabin application. -/
theorem unit_log_conductor_cost_ge (F : (ZMod n)ˣ → ℝ) (H : Subgroup (ZMod n)ˣ)
    (hF : ∀ u ∈ H, F u ≤ 0) {m : ℕ} (hm : 0 < m)
    (hmin : ∀ χ ∈ subgroupAnnihilator H, χ ≠ 1 → m ≤ χ.conductor) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    ((∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ)) * Real.log m ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ n),
        ‖unitFourierCoeff F χ‖ * Real.log χ.conductor := by
  have hpos (χ : DirichletCharacter ℂ n) : 0 < χ.conductor :=
    Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos n)
  exact
    unit_fourier_cost_ge F H hF (fun χ ↦ Real.log χ.conductor)
      (fun χ ↦ Real.log_nonneg (Nat.one_le_cast.mpr (hpos χ)))
      (Real.log_nonneg (Nat.one_le_cast.mpr hm))
      (fun χ hχ hne ↦ Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (hmin χ hχ hne)))

/-- A nonprincipal annihilator character cannot have conductor `d` if the
units of `H` surject onto the units mod `d`. Otherwise the inducing character
would be one on all units, forcing the original character to be principal. -/
theorem conductor_ne_of_surjective_units {d : ℕ} (H : Subgroup (ZMod n)ˣ) (hd : d ∣ n)
    (hs : Function.Surjective (fun u : H ↦ ZMod.unitsMap hd u.val)) (χ : DirichletCharacter ℂ n)
    (hχ : χ ∈ subgroupAnnihilator H) (hne : χ ≠ 1) : χ.conductor ≠ d := by
  intro he
  subst d
  have hψ : χ.primitiveCharacter = 1 := by
    apply MulChar.eq_one_iff.mpr
    intro v
    obtain ⟨u, hu⟩ := hs v
    have hv := (mem_subgroupAnnihilator_iff H χ).mp hχ u.val u.property
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
      DirichletCharacter.changeLevel_eq_cast_of_dvd] at hv
    rw [← hu]
    exact hv
  apply hne
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, hψ, map_one]

/-- The real test function `1 - Re ψ` for a real-valued nonprincipal
character has just the principal coefficient one and the coefficient minus
one at `ψ`. Unit orthogonality computes both terms independently. -/
theorem unitFourierCoeff_one_sub_char (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1)
    (hreal : ∀ u : (ZMod n)ˣ, ((ψ (u : ZMod n)).re : ℂ) = ψ (u : ZMod n))
    (χ : DirichletCharacter ℂ n) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    unitFourierCoeff (fun u ↦ 1 - (ψ (u : ZMod n)).re) χ =
      if χ = 1 then 1 else if χ = ψ then -1 else 0 := by
  classical
  have hconj (u : (ZMod n)ˣ) : (starRingEnd ℂ) (χ (u : ZMod n)) = χ⁻¹ (u : ZMod n) := by
    rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (χ.unit_norm_eq_one u)]
  have hsum (ξ : DirichletCharacter ℂ n) :
    (∑ u : (ZMod n)ˣ, ξ (u : ZMod n)) = if ξ = 1 then (Fintype.card (ZMod n)ˣ : ℂ) else 0 := by
    by_cases hx : ξ = 1
    · simp only [hx, ite_true, MulChar.one_apply, Units.isUnit, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hx, sum_character_units_eq_zero ξ hx]
  have hcard : (Fintype.card (ZMod n)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [unitFourierCoeff, Complex.ofReal_sub, Complex.ofReal_one, hreal, hconj, sub_mul,
    one_mul, Finset.sum_sub_distrib, ← MulChar.mul_apply, hsum]
  by_cases hc : χ = 1
  · subst χ
    simp only [inv_one, mul_one, hψ, ite_true, ite_false, sub_zero, div_self hcard]
  · have hci : χ⁻¹ ≠ 1 := fun h ↦ hc (inv_eq_one.mp h)
    by_cases he : χ = ψ
    · subst χ
      simp only [hψ, hci, ite_false, ite_true, mul_inv_cancel, zero_sub, neg_div, div_self hcard]
    · have hp : ψ * χ⁻¹ ≠ 1 := fun h ↦ he ((mul_inv_eq_one.mp h).symm)
      simp only [hc, he, hci, hp, ite_false, sub_zero, zero_div]

/-- The real test function of a nonprincipal real-valued character has mean
one and total nonprincipal cost equal to its single character weight. -/
theorem unit_fourier_cost_real_char (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1)
    (hreal : ∀ u : (ZMod n)ˣ, ((ψ (u : ZMod n)).re : ℂ) = ψ (u : ZMod n))
    (w : DirichletCharacter ℂ n → ℝ) :
    letI : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
    let F (u : (ZMod n)ˣ) := 1 - (ψ (u : ZMod n)).re
    (∑ u : (ZMod n)ˣ, F u) / (Fintype.card (ZMod n)ˣ : ℝ) = 1 ∧
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ n), ‖unitFourierCoeff F χ‖ * w χ) =
        w ψ := by
  classical
  intro F
  have hcoeff := unitFourierCoeff_one_sub_char ψ hψ hreal
  refine ⟨?_, ?_⟩
  · have h := hcoeff (1 : DirichletCharacter ℂ n)
    rw [ite_eq_left rfl] at h
    exact Complex.ofReal_injective ((unitFourierCoeff_one F).symm.trans h)
  · rw [Finset.sum_eq_single ψ]
    · rw [hcoeff, ite_eq_right hψ, ite_eq_left rfl, norm_neg, norm_one, one_mul]
    · intro χ hχ hne
      rw [hcoeff, ite_eq_right (Finset.mem_erase.mp hχ).1, ite_eq_right hne, norm_zero, zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ _⟩))

end PseudoPrime.NumberTheory
