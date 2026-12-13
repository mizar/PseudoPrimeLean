/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FamilyExceptionalConductors
import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedLFunctionConj
import PseudoPrime.AnalyticNumberTheory.DirichletL.ComplexZeroRegion
import PseudoPrime.AnalyticNumberTheory.DirichletL.RealZeroMultiplicity

/-! # Real exceptional zeros from a single family occurrence -/

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- A primitive nonprincipal zero in a family subledger restricted by
absolute ordinate is real and quadratic if the subledger has at most
one occurrence. Both the zero and its conjugate meet the same restriction. -/
private theorem single_box_zero_real {T H : ℕ} {σ : ℝ} {q : Fin T}
    {χ : DirichletCharacter ℂ (q.val + 1)} (hn : χ ≠ 1) (hp : χ.IsPrimitive) {ρ : ℂ}
    (hz : χ.completedLFunction ρ = 0) (hlo : σ ≤ ρ.re) (hh : |ρ.im| ≤ H) {η : ℝ} (hη : |ρ.im| ≤ η)
    (hcard : ((occurrenceLedger T σ H).filter (fun o ↦ |(occurrenceValue o).im| ≤ η)).card ≤ 1) :
    χ.IsQuadratic ∧ ρ.im = 0 := by
  have hn' : χ⁻¹ ≠ 1 := fun h ↦ hn (inv_eq_one.mp h)
  have hc' := DirichletL.completed_conj χ ρ
  rw [hz, map_zero] at hc'
  let ρ' := starRingEnd ℂ ρ
  have hz' : χ⁻¹.completedLFunction ρ' = 0 := hc'.symm
  have heRe : ρ'.re = ρ.re := Complex.conj_re _
  have heIm : ρ'.im = -ρ.im := Complex.conj_im _
  have hh' : |ρ'.im| ≤ H := by simpa only [heIm, abs_neg] using hh
  let i : Fin (analyticOrderNatAt χ.completedLFunction ρ) :=
    ⟨0, DirichletL.completed_zero_orderNat_pos χ hn hz⟩
  let j : Fin (analyticOrderNatAt χ⁻¹.completedLFunction ρ') :=
    ⟨0, DirichletL.completed_zero_orderNat_pos χ⁻¹ hn' hz'⟩
  have hi :=
    ledger_mem_of_coords (q := q) i hn hp hz hlo
      (DirichletL.completedLFunction_zero_re_lt_one hn hz).le hh
  have hj :=
    ledger_mem_of_coords (q := q) j hn' hp.inv hz' (heRe ▸ hlo)
      (DirichletL.completedLFunction_zero_re_lt_one hn' hz').le hh'
  have hη' : |ρ'.im| ≤ η := by simpa only [heIm, abs_neg] using hη
  have he :=
    Finset.card_le_one.mp hcard _ (Finset.mem_filter.mpr ⟨hi, hη⟩) _
      (Finset.mem_filter.mpr ⟨hj, hη'⟩)
  have hpair :
    (⟨χ, ρ, i⟩ :
        Σ ψ : DirichletCharacter ℂ (q.val + 1),
          Σ z : ℂ, Fin (analyticOrderNatAt ψ.completedLFunction z)) =
      ⟨χ⁻¹, ρ', j⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hχ := (Sigma.mk.inj_iff.mp hpair).1
  have hρ : ρ = ρ' := congrArg occurrenceValue he
  have him := (congrArg Complex.im hρ).trans heIm
  refine ⟨MulChar.isQuadratic_iff_sq_eq_one.mpr ?_, ?_⟩
  · exact (pow_two χ).trans ((congrArg (χ * ·) hχ).trans (mul_inv_cancel χ))
  · linarith only [him]

/-- If the family ledger in the specified rectangle has at most one occurrence,
a primitive nonprincipal zero in it is real and its character is quadratic.
Conjugation produces another occurrence, so the character and zero coordinates
must agree. This extracts the exceptional character from a zero count. -/
public theorem single_occurrence_is_quadratic {T H : ℕ} {σ : ℝ} {q : Fin T}
    {χ : DirichletCharacter ℂ (q.val + 1)} (hn : χ ≠ 1) (hp : χ.IsPrimitive) {ρ : ℂ}
    (hz : χ.completedLFunction ρ = 0) (hlo : σ ≤ ρ.re) (hh : |ρ.im| ≤ H)
    (hcard : (occurrenceLedger T σ H).card ≤ 1) : χ.IsQuadratic ∧ ρ.im = 0 := by
  exact single_box_zero_real hn hp hz hlo hh hh ((Finset.card_filter_le _ _).trans hcard)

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

/-- The lower corner of a rectangle with real-part cutoff `σ` and half-height
`H` has coordinates `σ` and `-H`. -/
private theorem real_rect_left (σ H : ℝ) : (σ : ℂ) - (H : ℂ) * Complex.I = ⟨σ, -H⟩ := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero]
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero, zero_sub]

/-- The upper corner of the same rectangle has coordinates one and `H`. -/
private theorem real_rect_right (H : ℝ) : (1 : ℂ) + (H : ℂ) * Complex.I = ⟨1, H⟩ := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]

/-- A nonprincipal character of positive level has level greater than one,
since the character type at level one is a subsingleton. -/
private theorem nat_level_one_lt {q : ℕ} (hq : 0 < q) {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    1 < q := by
  by_contra h
  have he : q = 1 := le_antisymm (le_of_not_gt h) hq
  subst q
  exact hn (Subsingleton.elim _ _)

/-- For sufficiently large conductor cutoff `T`, among primitive
nonprincipal characters of level at most `T), the box at one of width
and half-height `1 / (256 log T)` has at most one occurrence, including
multiplicity. The ambient natural height cutoff may be arbitrary. -/
public theorem near_ledger_le_one :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∀ H : ℕ,
        ((occurrenceLedger T (1 - (1 / 256) / Real.log T) H).filter
              (fun o ↦ |(occurrenceValue o).im| ≤ (1 / 256) / Real.log T)).card ≤
          1 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [DirichletL.eventually_near_one_card_le_one,
    DirichletL.eventually_near_zero_is_quadratic, DirichletL.eventually_distinct_near_one,
    hlog.eventually_ge_atTop 0] with T hsame hquad hdiff hlogT
  intro H
  let δ := (1 / 256 : ℝ) / Real.log T
  let δ₁ := (1 / 64 : ℝ) / Real.log T
  let δ₂ := (1 / 16 : ℝ) / Real.log T
  let σ := 1 - δ
  let σ₁ := 1 - (1 / 64 : ℝ) / Real.log T
  let σ₂ := 1 - (1 / 16 : ℝ) / Real.log T
  have hδ : 0 ≤ δ := div_nonneg (by norm_num only) hlogT
  have hδ₁ : δ ≤ δ₁ := div_le_div_of_nonneg_right (by norm_num only) hlogT
  have hδ₂ : δ ≤ δ₂ := div_le_div_of_nonneg_right (by norm_num only) hlogT
  have hσ : σ ≤ 1 := sub_le_self _ hδ
  have hσ₁ : σ₁ ≤ σ := sub_le_sub_left hδ₁ _
  have hσ₂ : σ₂ ≤ σ := sub_le_sub_left hδ₂ _
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, hiρ⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hiτ⟩ := Finset.mem_filter.mp hy
  obtain ⟨q, χ, ρ, i, hnχ, rfl, hpχ, hρ⟩ := ledger_mem_extract hx
  obtain ⟨r, ψ, τ, j, hnψ, rfl, hpψ, hτ⟩ := ledger_mem_extract hy
  obtain ⟨hzρ, _, hloρ, hhiρ⟩ :=
    (DirichletL.completed_zero_box_iff hnχ hσ (Nat.cast_nonneg H)).mp
      (by simpa only [real_rect_left, real_rect_right] using hρ)
  obtain ⟨hzτ, _, hloτ, hhiτ⟩ :=
    (DirichletL.completed_zero_box_iff hnψ hσ (Nat.cast_nonneg H)).mp
      (by simpa only [real_rect_left, real_rect_right] using hτ)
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
    have hm (z : ℂ) (hz : χ.completedLFunction z = 0) (hi : |z.im| ≤ δ) (hlo : σ ≤ z.re)
      (hhi : z.re ≤ 1) (k : Fin (analyticOrderNatAt χ.completedLFunction z)) :
      (⟨z, k⟩ : Σ w : ℂ, Fin (analyticOrderNatAt χ.completedLFunction w)) ∈
        DirichletL.completedZeroMultiplicityOccurrences χ hnχ ⟨σ₂, -δ₂⟩ ⟨1, δ₂⟩ := by
      rw [DirichletL.completedZeroMultiplicityOccurrences]
      exact
        Finset.mem_sigma.mpr
          ⟨(DirichletL.completed_zero_box_iff hnχ (hσ₂.trans hσ) (hδ.trans hδ₂)).mpr
              ⟨hz, hi.trans hδ₂, hσ₂.trans hlo, hhi⟩,
            Finset.mem_univ _⟩
    have h :=
      Finset.card_le_one.mp (hsame _ hq hqT χ hpχ hnχ δ₂ (hδ.trans hδ₂) le_rfl) _
        (hm ρ hzρ hiρ hloρ hhiρ i) _ (hm τ hzτ hiτ hloτ hhiτ j)
    exact congrArg (fun z ↦ (⟨q, χ, z⟩ : FamilyZeroOccurrence T)) h
  · exact
      (hdiff _ _ hq hqT hr hrT χ ψ hpχ hpψ hquadψ hnχ hnψ he ρ τ
          ⟨hzρ, hiρ.trans hδ₁, hσ₁.trans hloρ⟩ ⟨hzτ, hiτ.trans hδ₁, hσ₁.trans hloτ⟩).elim

/-- For sufficiently large conductor cutoff `T`, the height-zero family ledger
above `1 - 1 / (256 log T)` contains at most one occurrence, including
multiplicity. It is contained in the small-height ledger. -/
public theorem real_ledger_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, (occurrenceLedger T (1 - (1 / 256) / Real.log T) 0).card ≤ 1 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (near_ledger_le_one.and (hlog.eventually_ge_atTop 0)).mono ?_
  intro T ⟨h, hT⟩
  refine (Finset.card_le_card ?_).trans (h 0)
  intro o ho
  refine Finset.mem_filter.mpr ⟨ho, ?_⟩
  obtain ⟨q, χ, ρ, i, hn, rfl, _, hρ⟩ := ledger_mem_extract ho
  have hδ : (0 : ℝ) ≤ (1 / 256) / Real.log T := div_nonneg (by norm_num only) hT
  have hσ := sub_le_self 1 hδ
  have him :=
    (DirichletL.completed_zero_box_iff hn hσ (show (0 : ℝ) ≤ 0 from le_rfl)).mp
      (by simpa only [Nat.cast_zero, real_rect_left, real_rect_right] using hρ)
  exact him.2.1.trans hδ

/-- At sufficiently large cutoff `T`, a primitive nonprincipal zero with
`1 - 1 / (256 log T) ≤ Re ρ` and `|Im ρ| ≤ 1 / (256 log T)` is real.
Otherwise its conjugate would supply a second occurrence in the same box. -/
public theorem near_family_zero_real :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∀ q : Fin T,
        ∀ χ : DirichletCharacter ℂ (q.val + 1),
          χ ≠ 1 →
            χ.IsPrimitive →
            ∀ ρ : ℂ,
              χ.completedLFunction ρ = 0 →
                1 - (1 / 256) / Real.log T ≤ ρ.re → |ρ.im| ≤ (1 / 256) / Real.log T → ρ.im = 0 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (near_ledger_le_one.and (hlog.eventually_ge_atTop 1)).mono ?_
  intro T ⟨h, hT⟩ q χ hn hp ρ hz hlo him
  have hsmall : (1 / 256 : ℝ) / Real.log T ≤ 1 :=
    (div_le_iff₀ (zero_lt_one.trans_le hT)).mpr
      (by
        rw [one_mul]
        exact (by norm_num only : (1 / 256 : ℝ) ≤ 1).trans hT)
  have hh : |ρ.im| ≤ (Nat.cast 1 : ℝ) := by simpa only [Nat.cast_one] using him.trans hsmall
  exact (single_box_zero_real hn hp hz hlo hh him (h 1)).2

/-- At sufficiently large cutoff, the family ledger restricted to the small
box equals the height-zero ledger. The small-height exclusion forces every
retained zero to have ordinate zero, and every real occurrence is retained. -/
public theorem near_ledger_eq_real :
    ∀ᶠ T : ℕ in Filter.atTop,
      let σ := 1 - (1 / 256 : ℝ) / Real.log T
      let δ := (1 / 256 : ℝ) / Real.log T
      ((occurrenceLedger T σ 1).filter (fun o ↦ |(occurrenceValue o).im| ≤ δ)) =
        occurrenceLedger T σ 0 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [near_family_zero_real, hlog.eventually_ge_atTop 0] with T hreal hT
  dsimp only
  let δ := (1 / 256 : ℝ) / Real.log T
  let σ := 1 - δ
  have hδ : 0 ≤ δ := div_nonneg (by norm_num only) hT
  have hσ : σ ≤ 1 := sub_le_self _ hδ
  ext o
  constructor
  · intro ho
    obtain ⟨ho, him⟩ := Finset.mem_filter.mp ho
    obtain ⟨q, χ, ρ, i, hn, rfl, hp, hρ⟩ := ledger_mem_extract ho
    obtain ⟨hz, _, hlo, hhi⟩ :=
      (DirichletL.completed_zero_box_iff hn hσ (zero_le_one' ℝ)).mp
        (by simpa only [Nat.cast_one, real_rect_left, real_rect_right] using hρ)
    have him₀ := hreal q χ hn hp ρ hz hlo him
    exact ledger_mem_of_coords i hn hp hz hlo hhi (by rw [him₀, abs_zero, Nat.cast_zero])
  · intro ho
    obtain ⟨q, χ, ρ, i, hn, rfl, hp, hρ⟩ := ledger_mem_extract ho
    obtain ⟨hz, him, hlo, hhi⟩ :=
      (DirichletL.completed_zero_box_iff hn hσ (show (0 : ℝ) ≤ 0 from le_rfl)).mp
        (by simpa only [Nat.cast_zero, real_rect_left, real_rect_right] using hρ)
    exact
      Finset.mem_filter.mpr
        ⟨ledger_mem_of_coords i hn hp hz hlo hhi (him.trans (Nat.cast_nonneg 1)), him.trans hδ⟩

/-- For sufficiently large cutoff `T`, the primitive family with levels at
most `T` and ordinates of absolute value at most `T` has at most one zero
occurrence to the right of the threshold `1 - 1 / (65536 log T)`,
including multiplicity. The complex zero-free region places every such
occurrence in the previously verified low-height box. -/
public theorem page_ledger_le_one :
    ∀ᶠ T : ℕ in Filter.atTop, (occurrenceLedger T (1 - (1 / 65536) / Real.log T) T).card ≤ 1 := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [DirichletL.eventually_no_high_near_zero, near_ledger_le_one,
    hlog.eventually_ge_atTop 0] with T hhigh hnear hT
  let σ := 1 - (1 / 65536 : ℝ) / Real.log T
  let δ := (1 / 256 : ℝ) / Real.log T
  have hσ : σ ≤ 1 := sub_le_self _ (div_nonneg (by norm_num only) hT)
  have hσ' : 1 - δ ≤ σ := sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num only) hT) _
  refine (Finset.card_le_card ?_).trans (hnear T)
  intro o ho
  obtain ⟨q, χ, ρ, i, hn, rfl, hp, hρ⟩ := ledger_mem_extract ho
  obtain ⟨hz, hhi, hre, hre₁⟩ :=
    (DirichletL.completed_zero_box_iff hn hσ (Nat.cast_nonneg T)).mp
      (by simpa only [real_rect_left, real_rect_right] using hρ)
  have hq := nat_level_one_lt (Nat.succ_pos q.val) hn
  have hqT : q.val + 1 ≤ T := Nat.succ_le_of_lt q.isLt
  have hsmall : |ρ.im| ≤ δ := le_of_not_gt fun h ↦ hhigh _ hq hqT χ hp hn ρ hz hre h.le hhi
  exact Finset.mem_filter.mpr ⟨ledger_mem_of_coords i hn hp hz (hσ'.trans hre) hre₁ hhi, hsmall⟩

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
