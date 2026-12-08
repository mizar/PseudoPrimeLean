/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import
  PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilyExceptionalConductors
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedLFunctionConj
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.RealZeroMultiplicity

/-! # Real exceptional zeros from a single family occurrence -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- If the family ledger in the specified rectangle has at most one occurrence,
a primitive nonprincipal zero in it is real and its character is quadratic.
Conjugation produces another occurrence, so the character and zero coordinates
must agree. This extracts the exceptional character from a zero count. -/
public theorem single_occurrence_is_quadratic {T H : ℕ} {σ : ℝ} {q : Fin T}
    {χ : DirichletCharacter ℂ (q.val + 1)} (hn : χ ≠ 1) (hp : χ.IsPrimitive)
    {ρ : ℂ} (hz : χ.completedLFunction ρ = 0) (hlo : σ ≤ ρ.re) (hh : |ρ.im| ≤ H)
    (hcard : (occurrenceLedger T σ H).card ≤ 1) : χ.IsQuadratic ∧ ρ.im = 0 := by
  have hn' : χ⁻¹ ≠ 1 := fun h ↦ hn (inv_eq_one.mp h)
  have hc' := completed_conj χ ρ
  rw [hz, map_zero] at hc'
  let ρ' := starRingEnd ℂ ρ
  have hz' : χ⁻¹.completedLFunction ρ' = 0 := hc'.symm
  have heRe : ρ'.re = ρ.re := Complex.conj_re _
  have heIm : ρ'.im = -ρ.im := Complex.conj_im _
  have hh' : |ρ'.im| ≤ H := by simpa only [heIm, abs_neg] using hh
  let i : Fin (analyticOrderNatAt χ.completedLFunction ρ) :=
    ⟨0, completed_zero_orderNat_pos χ hn hz⟩
  let j : Fin (analyticOrderNatAt χ⁻¹.completedLFunction ρ') :=
    ⟨0, completed_zero_orderNat_pos χ⁻¹ hn' hz'⟩
  have hi := ledger_mem_of_coords (q := q) i hn hp hz hlo
    (completedLFunction_zero_re_lt_one hn hz).le hh
  have hj := ledger_mem_of_coords (q := q) j hn' hp.inv hz' (heRe ▸ hlo)
    (completedLFunction_zero_re_lt_one hn' hz').le hh'
  have he := Finset.card_le_one.mp hcard _ hi _ hj
  have hpair : (⟨χ, ρ, i⟩ : Σ ψ : DirichletCharacter ℂ (q.val + 1),
      Σ z : ℂ, Fin (analyticOrderNatAt ψ.completedLFunction z)) = ⟨χ⁻¹, ρ', j⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hχ := (Sigma.mk.inj_iff.mp hpair).1
  have hρ : ρ = ρ' := congrArg occurrenceValue he
  have him := (congrArg Complex.im hρ).trans heIm
  refine ⟨MulChar.isQuadratic_iff_sq_eq_one.mpr ?_, ?_⟩
  · exact (pow_two χ).trans ((congrArg (χ * ·) hχ).trans (mul_inv_cancel χ))
  · linarith only [him]

/-- At fixed height, every conductor in the exceptional ledger with threshold
`1 - c / log R` eventually exceeds any prescribed bound `m`.
A positive conductor at most `m` would divide `m!`, which eventually has
no exceptional divisor. -/
public theorem eventually_exceptional_gt {c : ℝ} (hc : 0 < c) (H m : ℕ) :
    ∀ᶠ R : ℕ in Filter.atTop,
      ∀ e ∈ exceptionalConductorsAtHeight R H (1 - c / Real.log R), m < e := by
  refine (eventually_no_exceptional_dvd hc H m.factorial (Nat.factorial_pos m)).mono ?_
  intro R hR e he
  obtain ⟨o, _, ho⟩ := Finset.mem_image.mp he
  exact lt_of_not_ge fun hem ↦ hR e he (Nat.dvd_factorial (ho ▸ Nat.succ_pos _) hem)

/-- Membership in a completed zero rectangle with both ordinates zero
means the zero is real and lies between the two real endpoints. -/
private theorem mem_completed_real_slice {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) {ρ : ℂ} {σ : ℝ} (hσ : σ ≤ 1) :
    ρ ∈ completedZerosInRectangle χ hn (σ : ℂ) 1 ↔
      χ.completedLFunction ρ = 0 ∧ ρ.im = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 := by
  rw [mem_completedZerosInRectangle_iff, completedRectangleBox, Rectangle.rectangleClosedBox,
    Complex.mem_reProdIm]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Set.uIcc_of_le hσ, Set.mem_Icc, Set.uIcc_self, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨h.2, h.1.2, h.1.1⟩, fun h ↦ ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩

/-- A nonprincipal character of positive level has level greater than one,
since the character type at level one is a subsingleton. -/
private theorem nat_level_one_lt {q : ℕ} (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) : 1 < q := by
  by_contra h
  have he : q = 1 := le_antisymm (le_of_not_gt h) hq
  subst q
  exact hn (Subsingleton.elim _ _)

/-- For sufficiently large conductor cutoff `T`, the height-zero family ledger
above `1 - 1 / (256 log T)` contains at most one occurrence, including
multiplicity. Real zeros in this interval force quadratic characters.
The single-character count and the distinct-character exclusion then
rule out both ways of obtaining two occurrences. -/
public theorem real_ledger_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, (occurrenceLedger T (1 - (1 / 256) / Real.log T) 0).card ≤ 1 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_real_slice_card_le_one, eventually_real_zero_is_quadratic,
    eventually_distinct_real_zero_free, hlog.eventually_ge_atTop 0] with T hsame hquad hdiff hlogT
  let σ := 1 - (1 / 256 : ℝ) / Real.log T
  let σ₁ := 1 - (1 / 64 : ℝ) / Real.log T
  let σ₂ := 1 - (1 / 16 : ℝ) / Real.log T
  have hσ : σ ≤ 1 := sub_le_self _ (div_nonneg (by norm_num only) hlogT)
  have hσ₁ : σ₁ ≤ σ := sub_le_sub_left
    (div_le_div_of_nonneg_right (by norm_num only) hlogT) _
  have hσ₂ : σ₂ ≤ σ := sub_le_sub_left
    (div_le_div_of_nonneg_right (by norm_num only) hlogT) _
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨q, χ, ρ, i, hnχ, rfl, hpχ, hρ⟩ := ledger_mem_extract hx
  obtain ⟨r, ψ, τ, j, hnψ, rfl, hpψ, hτ⟩ := ledger_mem_extract hy
  simp only [Nat.cast_zero, Complex.ofReal_zero, zero_mul, sub_zero, add_zero] at hρ hτ
  obtain ⟨hzρ, hiρ, hloρ, hhiρ⟩ := (mem_completed_real_slice hnχ hσ).mp hρ
  obtain ⟨hzτ, hiτ, hloτ, hhiτ⟩ := (mem_completed_real_slice hnψ hσ).mp hτ
  have hq := nat_level_one_lt (Nat.succ_pos q.val) hnχ
  have hr := nat_level_one_lt (Nat.succ_pos r.val) hnψ
  have hqT : q.val + 1 ≤ T := Nat.succ_le_of_lt q.isLt
  have hrT : r.val + 1 ≤ T := Nat.succ_le_of_lt r.isLt
  have hquadψ := hquad _ hr hrT ψ hpψ hnψ τ hzτ hiτ hloτ
  by_cases he : (⟨q.val + 1, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) = ⟨r.val + 1, ψ⟩
  · have heq : q = r := Fin.ext (Nat.succ.inj (congrArg Sigma.fst he))
    subst r
    have hχψ : χ = ψ := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    subst ψ
    have hm (z : ℂ) (hz : χ.completedLFunction z = 0)
        (hi : z.im = 0) (hlo : σ ≤ z.re) (hhi : z.re ≤ 1)
        (k : Fin (analyticOrderNatAt χ.completedLFunction z)) :
        (⟨z, k⟩ : Σ w : ℂ, Fin (analyticOrderNatAt χ.completedLFunction w)) ∈
          completedZeroMultiplicityOccurrences χ hnχ (σ₂ : ℂ) 1 := by
      rw [completedZeroMultiplicityOccurrences]
      exact Finset.mem_sigma.mpr ⟨(mem_completed_real_slice hnχ (hσ₂.trans hσ)).mpr
        ⟨hz, hi, hσ₂.trans hlo, hhi⟩, Finset.mem_univ _⟩
    have h := Finset.card_le_one.mp (hsame _ hq hqT χ hpχ hnχ) _
      (hm ρ hzρ hiρ hloρ hhiρ i) _ (hm τ hzτ hiτ hloτ hhiτ j)
    exact congrArg (fun z ↦ (⟨q, χ, z⟩ : FamilyZeroOccurrence T)) h
  · exact (hdiff _ _ hq hqT hr hrT χ ψ hpχ hpψ hquadψ hnχ hnψ he ρ τ
      ⟨hzρ, hiρ, hσ₁.trans hloρ⟩ ⟨hzτ, hiτ, hσ₁.trans hloτ⟩).elim

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
