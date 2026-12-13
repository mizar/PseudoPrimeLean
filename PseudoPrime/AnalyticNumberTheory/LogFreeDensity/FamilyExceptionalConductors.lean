/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FamilyWeightedZeros

/-! # Uniformly bounded exceptional conductors from unconditional family density -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- Collect the conductors occurring in the primitive-family zero ledger at the
same conductor and height cutoff. The real-part threshold is explicit. This finite
image selects all conductors with bad zeros and retains actual analytic multiplicity
in the source ledger used to bound its cardinality. -/
noncomputable def exceptionalConductors (R : ℕ) (σ : ℝ) : Finset ℕ :=
  (occurrenceLedger R σ R).image (fun o ↦ o.1.val + 1)

/-- Every selected exceptional conductor is greater than one. The source ledger
contains a nonprincipal primitive character, so its modulus cannot be one.
This supplies the lower-conductor condition in the theta-supply exception contract. -/
theorem exceptional_one_lt {R : ℕ} {σ : ℝ} {e : ℕ} (he : e ∈ exceptionalConductors R σ) :
    1 < e := by
  obtain ⟨o, ho, heq⟩ := Finset.mem_image.mp he
  obtain ⟨q, χ, hne, hp, hq, ρ, i, heo, _⟩ := ledger_mem_count_pos ho
  subst o
  exact heq ▸ hq

/-- A primitive nonprincipal completed zero above the selected real-part threshold
and below the cutoff forces its conductor into the exceptional set. Use the positive
analytic order to select an occurrence index. This covers every bad zero, including
multiple zeros, rather than choosing one zero per character. -/
theorem mem_exceptional_zero {R : ℕ} {q : Fin R} {χ : DirichletCharacter ℂ (q.val + 1)}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {σ : ℝ} {ρ : ℂ} (hz : χ.completedLFunction ρ = 0)
    (hre : σ ≤ ρ.re) (hh : |ρ.im| ≤ R) : q.val + 1 ∈ exceptionalConductors R σ := by
  let i : Fin (analyticOrderNatAt χ.completedLFunction ρ) :=
    ⟨0, DirichletL.completed_zero_orderNat_pos χ hne hz⟩
  have ho :=
    ledger_mem_of_coords i hne hp hz hre (DirichletL.completedLFunction_zero_re_lt_one hne hz).le hh
  exact Finset.mem_image.mpr ⟨⟨q, χ, ρ, i⟩, ho, rfl⟩

/-- For a primitive nonprincipal character outside the exceptional conductor set,
every completed zero below the height cutoff lies strictly left of the selected
threshold. This is the contrapositive of the bad-zero occurrence construction. -/
theorem zero_re_lt_of_not_mem {R : ℕ} {q : Fin R} {χ : DirichletCharacter ℂ (q.val + 1)}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {σ : ℝ} (hq : q.val + 1 ∉ exceptionalConductors R σ) {ρ : ℂ}
    (hz : χ.completedLFunction ρ = 0) (hh : |ρ.im| ≤ R) : ρ.re < σ := by
  by_contra hre
  exact hq (mem_exceptional_zero hp hne hz (le_of_not_gt hre) hh)

/-- Collect primitive nonprincipal exceptional conductors up to `R`
using an independent height cutoff `H`. This allows a fixed height
when the conductor cutoff tends to infinity. -/
noncomputable def exceptionalConductorsAtHeight (R H : ℕ) (σ : ℝ) : Finset ℕ :=
  (occurrenceLedger R σ H).image (fun o ↦ o.1.val + 1)

/-- An exceptional conductor at the indicated height has a primitive
nonprincipal character with a completed zero inside the stated bounds. -/
theorem exceptional_at_height_zero {R H : ℕ} {σ : ℝ} (hσ : σ ≤ 1) {e : ℕ}
    (he : e ∈ exceptionalConductorsAtHeight R H σ) :
    ∃ q : Fin R,
      ∃ χ : DirichletCharacter ℂ (q.val + 1),
        ∃ ρ : ℂ,
          q.val + 1 = e ∧
            χ ≠ 1 ∧ χ.IsPrimitive ∧ χ.completedLFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ H := by
  obtain ⟨o, ho, heq⟩ := Finset.mem_image.mp he
  obtain ⟨q, χ, ρ, i, hχ, rfl, hp, hρ⟩ := ledger_mem_extract ho
  obtain ⟨hbox, hz⟩ := (DirichletL.mem_completedZerosInRectangle_iff (hχ := hχ)).mp hρ
  rw [DirichletL.completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hbox
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.add_re,
    Complex.add_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add, Set.uIcc_of_le hσ,
    Set.uIcc_of_le (neg_le_self (Nat.cast_nonneg (α := ℝ) H))] at hbox
  exact ⟨q, χ, ρ, heq, hχ, hp, hz, hbox.1.1, abs_le.mpr hbox.2⟩

/-- A zero above the threshold and within the fixed height is detected
by the finite occurrence ledger for its conductor. -/
theorem mem_exceptional_at_height {R H : ℕ} {q : Fin R} {χ : DirichletCharacter ℂ (q.val + 1)}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {σ : ℝ} {ρ : ℂ} (hz : χ.completedLFunction ρ = 0)
    (hre : σ ≤ ρ.re) (hh : |ρ.im| ≤ H) : q.val + 1 ∈ exceptionalConductorsAtHeight R H σ := by
  let i : Fin (analyticOrderNatAt χ.completedLFunction ρ) :=
    ⟨0, DirichletL.completed_zero_orderNat_pos χ hne hz⟩
  exact
    Finset.mem_image.mpr
      ⟨⟨q, χ, ρ, i⟩,
        ledger_mem_of_coords i hne hp hz hre
          (DirichletL.completedLFunction_zero_re_lt_one hne hz).le hh,
        rfl⟩

/-- The independent-height exceptional set is contained in the square
cutoff set whenever its height does not exceed the conductor cutoff. -/
theorem exceptional_at_height_subset {R H : ℕ} {σ : ℝ} (hσ : σ ≤ 1) (hHR : H ≤ R) :
    exceptionalConductorsAtHeight R H σ ⊆ exceptionalConductors R σ := by
  intro e he
  obtain ⟨q, χ, ρ, heq, hne, hp, hz, hre, hh⟩ := exceptional_at_height_zero hσ he
  exact heq ▸ mem_exceptional_zero hp hne hz hre (hh.trans (Nat.cast_le.mpr hHR))

/-- Below a fixed height and conductor bound, the finite set of completed
zeros of real part at least one half has maximum real part strictly below
one. The resulting gap applies uniformly to the bounded conductor family. -/
theorem exists_fixed_conductor_gap (m H : ℕ) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ (q : ℕ) [NeZero q],
          q ≤ m →
            ∀ χ : DirichletCharacter ℂ q,
              χ ≠ 1 →
                χ.IsPrimitive →
                ∀ ρ : ℂ, χ.completedLFunction ρ = 0 → |ρ.im| ≤ H → ρ.re ≤ 1 - δ := by
  classical
  let F := insert (1 / 2 : ℝ) ((occurrenceLedger m (1 / 2) H).image fun o ↦ o.2.2.1.re)
  have hF : F.Nonempty := ⟨1 / 2, Finset.mem_insert_self _ _⟩
  let b := F.max' hF
  have hb : b < 1 := by
    change F.max' hF < 1
    have hm := Finset.max'_mem F hF
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
      norm_num only
    · obtain ⟨o, ho, heq⟩ := Finset.mem_image.mp he
      obtain ⟨q, χ, ρ, i, hχ, rfl, _, hr⟩ := ledger_mem_extract ho
      change ρ.re = F.max' hF at heq
      rw [← heq]
      exact
        DirichletL.completedLFunction_zero_re_lt_one hχ
          ((DirichletL.mem_completedZerosInRectangle_iff (hχ := hχ)).mp hr).2
  refine ⟨1 - b, sub_pos.mpr hb, ?_⟩
  intro q hq₀ hq χ hχ hp ρ hz hh
  rw [sub_sub_cancel]
  by_cases hre : (1 / 2 : ℝ) ≤ ρ.re
  · cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q =>
      let k : Fin m := ⟨q, Nat.lt_of_succ_le hq⟩
      let i : Fin (analyticOrderNatAt χ.completedLFunction ρ) :=
        ⟨0, DirichletL.completed_zero_orderNat_pos χ hχ hz⟩
      have ho : (⟨k, χ, ρ, i⟩ : FamilyZeroOccurrence m) ∈ occurrenceLedger m (1 / 2) H :=
        ledger_mem_of_coords (q := k) (χ := χ) (ρ := ρ) i hχ hp hz hre
          (DirichletL.completedLFunction_zero_re_lt_one hχ hz).le hh
      have hm : ρ.re ∈ F :=
        Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨(⟨k, χ, ρ, i⟩ : FamilyZeroOccurrence m), ho, rfl⟩)
      exact Finset.le_max' F ρ.re hm
  · exact (lt_of_not_ge hre).le.trans (Finset.le_max' F (1 / 2) (Finset.mem_insert_self _ _))

/-- If the completed zeros at conductors dividing a fixed modulus have
a uniform gap up to height `H`, then these conductors are eventually
absent from the fixed-height exceptional set as its threshold tends to one. -/
theorem eventually_exceptional_at_height_avoids {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (H m : ℕ)
    (hgap :
      ∀ (q : ℕ) [NeZero q],
        q ∣ m →
          ∀ χ : DirichletCharacter ℂ q,
            χ ≠ 1 →
              χ.IsPrimitive → ∀ ρ : ℂ, χ.completedLFunction ρ = 0 → |ρ.im| ≤ H → ρ.re ≤ 1 - δ) :
    ∀ᶠ R : ℕ in Filter.atTop,
      ∀ e ∈ exceptionalConductorsAtHeight R H (1 - c / Real.log R), ¬e ∣ m := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (c / δ)
  filter_upwards [hlog] with R hR
  change c / δ < Real.log R at hR
  have hL := (div_pos hc hδ).trans hR
  have hratio : c / Real.log R < δ :=
    (div_lt_iff₀ hL).mpr (((div_lt_iff₀ hδ).mp hR).trans_eq (mul_comm _ _))
  intro e he hem
  obtain ⟨q, χ, ρ, heq, hne, hp, hz, hre, hh⟩ :=
    exceptional_at_height_zero (sub_le_self _ (div_nonneg hc.le hL.le)) he
  have h := hgap (q.val + 1) (heq.symm ▸ hem) χ hne hp ρ hz hh
  linarith only [h, hre, hratio]

/-- For a positive fixed modulus, the fixed-height exceptional set
eventually contains no divisor of that modulus. Use the uniform gap for
conductors bounded by the modulus. -/
theorem eventually_no_exceptional_dvd {c : ℝ} (hc : 0 < c) (H m : ℕ) (hm : 0 < m) :
    ∀ᶠ R : ℕ in Filter.atTop,
      ∀ e ∈ exceptionalConductorsAtHeight R H (1 - c / Real.log R), ¬e ∣ m := by
  obtain ⟨δ, hδ, hgap⟩ := exists_fixed_conductor_gap m H
  exact
    eventually_exceptional_at_height_avoids hc hδ H m (fun q _ hqm ↦ hgap q (Nat.le_of_dvd hm hqm))

/-- A supplied family zero-density bound makes the exceptional-conductor
cardinality at most the ceiling of `C * exp (A*c)`. -/
theorem exceptionalCap_of_density {A C : ℝ}
    (hdensity :
      ∀ T : ℕ,
        2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → familyZeros T σ ≤ C * Real.rpow (T : ℝ) (A * (1 - σ)))
    (c : ℝ) (hc : 0 < c) (R : ℕ) (hR : 2 ≤ R) (hlog : 2 * c ≤ Real.log R) :
    (exceptionalConductors R (1 - c / Real.log R)).card ≤ ⌈C * Real.exp (A * c)⌉₊ := by
  have hRreal : (1 : ℝ) < R := by
    have hh : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith only [hh]
  have hY : 0 < Real.log R := Real.log_pos hRreal
  have hratio : c / Real.log R ≤ 1 / 2 := (div_le_iff₀ hY).mpr (by linarith only [hlog])
  have hσlo : (1 / 2 : ℝ) ≤ 1 - c / Real.log R := by linarith only [hratio]
  have hσhi : 1 - c / Real.log R ≤ 1 := sub_le_self _ (div_nonneg hc.le hY.le)
  have hcard :=
    Finset.card_image_le (s := occurrenceLedger R (1 - c / Real.log R) R) (f := fun o ↦ o.1.val + 1)
  have hreal :
    ((exceptionalConductors R (1 - c / Real.log R)).card : ℝ) ≤
      familyZeros R (1 - c / Real.log R) := by
    have hh :
      ((exceptionalConductors R (1 - c / Real.log R)).card : ℝ) ≤
        ((occurrenceLedger R (1 - c / Real.log R) R).card : ℝ) := by
      exact_mod_cast hcard
    rw [← familyNat_ledger_card, familyNatZeros_eq] at hh
    exact hh
  have hp : Real.rpow (R : ℝ) (A * (1 - (1 - c / Real.log R))) = Real.exp (A * c) := by
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (zero_lt_one.trans hRreal)]
    congr 1
    calc
      _ = A * ((c / Real.log R) * Real.log R) := by ring
      _ = A * c := by rw [div_mul_cancel₀ _ hY.ne']
  have hb := (hreal.trans (hdensity R hR _ hσlo hσhi))
  rw [hp] at hb
  exact_mod_cast hb.trans (Nat.le_ceil (C * Real.exp (A * c)))

/-- For positive `c` with `2c ≤ log R`, the explicit density constants give a
uniform natural upper bound on the number of exceptional conductors. -/
theorem exceptionalCap_at (c : ℝ) (hc : 0 < c) (R : ℕ) (hR : 2 ≤ R) (hlog : 2 * c ≤ Real.log R) :
    (exceptionalConductors R (1 - c / Real.log R)).card ≤
      ⌈familyDensityCoeff * Real.exp (familyDensityExponent * c)⌉₊ := by
  exact exceptionalCap_of_density familyDensity_at.2.2 c hc R hR hlog

/-- The family-density bound also controls the number of exceptional
conductors detected up to any fixed height below the conductor cutoff. -/
theorem exceptionalCap_at_height (c : ℝ) (hc : 0 < c) (R H : ℕ) (hR : 2 ≤ R) (hHR : H ≤ R)
    (hlog : 2 * c ≤ Real.log R) :
    (exceptionalConductorsAtHeight R H (1 - c / Real.log R)).card ≤
      ⌈familyDensityCoeff * Real.exp (familyDensityExponent * c)⌉₊ := by
  have hlog₀ : 0 ≤ Real.log R := (mul_nonneg (by norm_num only) hc.le).trans hlog
  exact
    (Finset.card_le_card
          (exceptional_at_height_subset (sub_le_self _ (div_nonneg hc.le hlog₀)) hHR)).trans
      (exceptionalCap_at c hc R hR hlog)

/-- At fixed height, the exceptional set has uniformly bounded
cardinality and eventually avoids the divisors of the fixed progression
modulus. These two properties let the same set serve across a cutoff window. -/
theorem eventually_exceptional_height_data {c : ℝ} (hc : 0 < c) (H m : ℕ) (hm : 0 < m) :
    ∀ᶠ R : ℕ in Filter.atTop,
      let E := exceptionalConductorsAtHeight R H (1 - c / Real.log R)
      E.card ≤ ⌈familyDensityCoeff * Real.exp (familyDensityExponent * c)⌉₊ ∧
        (∀ e ∈ E, 1 < e) ∧ (∀ e ∈ E, ¬e ∣ m) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * c)
  filter_upwards [eventually_no_exceptional_dvd hc H m hm, hlog,
    Filter.eventually_ge_atTop (max 2 H)] with R havoid hL hR
  have hσ : 1 - c / Real.log R ≤ 1 :=
    sub_le_self _ (div_nonneg hc.le ((mul_nonneg (by norm_num only) hc.le).trans hL))
  have hHR := (le_max_right 2 H).trans hR
  exact
    ⟨exceptionalCap_at_height c hc R H ((le_max_left 2 H).trans hR) hHR hL, fun _ he ↦
      exceptional_one_lt (exceptional_at_height_subset hσ hHR he), havoid⟩

/-- The proved log-free density gives a uniform exceptional-conductor bound at
threshold `1-c/log R`, for positive `c` and `log R ≥ 2c`. The bound is the natural
ceiling of `C exp(Ac)`, independent of the cutoff. Compare the finite image with
the occurrence count and cancel the logarithm in the density exponent. -/
theorem exists_exceptionalCap :
    ∃ A C : ℝ,
      0 < A ∧
        0 < C ∧
        ∀ (c : ℝ),
          0 < c →
            ∀ (R : ℕ),
              2 ≤ R →
                2 * c ≤ Real.log R →
                (exceptionalConductors R (1 - c / Real.log R)).card ≤ ⌈C * Real.exp (A * c)⌉₊ := by
  exact ⟨_, _, familyDensity_at.1, familyDensity_at.2.1, exceptionalCap_at⟩

/-- Every complex Dirichlet character modulo two is principal. Its character type
has cardinality one by the totient formula. This excludes conductor two from the
nonprincipal primitive-family exception set. -/
theorem character_mod2_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  have hcard : Fintype.card (DirichletCharacter ℂ 2) ≤ 1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    norm_num only [Nat.totient_two]
  have hsub := Fintype.card_le_one_iff.mp hcard
  exact hsub χ 1

/-- Conductor two never occurs in the exceptional set, since every character
modulo two is principal. Extract the recorded nonprincipal character and transport
its modulus to two. This helps isolate the fixed conductor four. -/
theorem two_not_exceptional (R : ℕ) (σ : ℝ) : 2 ∉ exceptionalConductors R σ := by
  intro hmem
  obtain ⟨o, ho, hqeq⟩ := Finset.mem_image.mp hmem
  obtain ⟨q, χ, ρ, i, hne, he, hp, hz⟩ := ledger_mem_extract ho
  subst o
  change q.val + 1 = 2 at hqeq
  have hprincipal : ∀ χ : DirichletCharacter ℂ (q.val + 1), χ = 1 := by
    rw [hqeq]
    exact character_mod2_eq_one
  exact hne (hprincipal χ)

/-- Remove conductor four from the exceptional conductor set. Moduli one and two
are already absent, so every remaining conductor fails to divide four. Conductor
four is handled separately in the arithmetic error, rather than declared zero-free. -/
noncomputable def exceptionalExceptFour (R : ℕ) (σ : ℝ) : Finset ℕ :=
  (exceptionalConductors R σ).erase 4

/-- Every selected exceptional conductor after erasing four is greater than one
and does not divide four. Enumerate the divisors of four and exclude one, two,
and four individually. This discharges the exact divisibility condition on exceptions. -/
theorem exceptFour_not_dvd {R : ℕ} {σ : ℝ} {e : ℕ} (he : e ∈ exceptionalExceptFour R σ) :
    1 < e ∧ ¬e ∣ 4 := by
  have hraw := (Finset.mem_erase.mp he).2
  have he4 := (Finset.mem_erase.mp he).1
  have he1 := exceptional_one_lt hraw
  refine ⟨he1, ?_⟩
  intro hd
  have hdiv := Nat.mem_divisors.mpr ⟨hd, (by norm_num only : (4 : ℕ) ≠ 0)⟩
  have hset : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with h1 | h2 | h4
  · exact (ne_of_gt he1) h1
  · exact two_not_exceptional R σ (h2 ▸ hraw)
  · exact he4 h4

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
