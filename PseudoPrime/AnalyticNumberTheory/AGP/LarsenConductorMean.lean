/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenMangoldt
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.VaughanMean

/-! # The primitive conductor mean for Larsen's sieve -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Reindex the positive moduli up to `T` by the appropriate subset of `Fin T`,
using the shift by one. -/
private theorem sum_on_fin_succ {A : Type*} [AddCommMonoid A] {S : Finset ℕ} {T : ℕ}
    (hS : ∀ q ∈ S, 1 ≤ q ∧ q ≤ T) (f : ℕ → A) :
    (∑ j ∈ (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.val + 1 ∈ S), f (j.val + 1)) =
      ∑ q ∈ S, f q := by
  classical
  refine Finset.sum_bij (fun j _ ↦ j.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun _ hj ↦ (Finset.mem_filter.mp hj).2
  · intro j _ k _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro q hq
    obtain ⟨hlo, hhi⟩ := hS q hq
    have hq₀ : q - 1 < T := (Nat.sub_lt (Nat.zero_lt_of_lt hlo) Nat.zero_lt_one).trans_le hhi
    have he := Nat.sub_add_cancel hlo
    refine ⟨⟨q - 1, hq₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    change q - 1 + 1 ∈ S
    rw [he]
    exact hq

/-- Bound a mean over selected primitive characters by the full primitive mean.
The endpoints may be changed on characters outside the selected subfamily. -/
private theorem mean_of_subfamily {S : Finset ℕ} (P : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hP : ∀ q ∈ S, ∀ χ ∈ P q, χ.IsPrimitive) (y : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (y' : (q : ℕ) → DirichletCharacter ℂ q → ℝ) (h : ∀ q ∈ S, ∀ χ ∈ P q, y' q χ = y q χ) :
    (∑ q ∈ S, (∑ χ ∈ P q, ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) / (q.totient : ℝ)) ≤
      ∑ q ∈ S,
        (∑ χ ∈ DirichletLFunction.LogFreeDensity.primitiveCharacters q,
            ‖Arithmetic.characterMangoldtSum (y' q χ) χ‖) /
          (q.totient : ℝ) := by
  classical
  refine Finset.sum_le_sum fun q hq ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ = ∑ χ ∈ P q, ‖Arithmetic.characterMangoldtSum (y' q χ) χ‖ :=
      Finset.sum_congr rfl fun χ hχ ↦ by rw [h q hq χ hχ]
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun χ hχ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP q hq χ hχ⟩)
        (fun _ _ _ ↦ norm_nonneg _)

/-- The small-conductor splitting point is below the integer Landau–Page cutoff
for every natural conductor in that range. -/
private theorem conductor_lt_page {X : ℝ} {q : ℕ}
    (h : (q : ℝ) ≤ Real.exp ((1 / 524288 : ℝ) * Real.sqrt (Real.log X))) :
    q ≤ larsenPageCutoff X := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  apply h.trans (Real.exp_le_exp.mpr _)
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by norm_num only))

/-- Transport the small-conductor mean to natural moduli at a natural endpoint.
Reindex by the shifted finite interval and preserve each character's endpoint. -/
private theorem low_conductor_mean_nat :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ {S : Finset ℕ} (P : (q : ℕ) → Finset (DirichletCharacter ℂ q))
        (y : (q : ℕ) → DirichletCharacter ℂ q → ℝ),
        (∀ q ∈ S,
            1 < q ∧
              (q : ℝ) ≤ Real.exp ((1 / 524288 : ℝ) * Real.sqrt (Real.log X)) ∧
              ∀
                e ∈
                  DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight
                    (larsenPageCutoff (X : ℝ)) (larsenPageCutoff (X : ℝ))
                    (1 - (1 / 65536 : ℝ) / Real.log (larsenPageCutoff (X : ℝ))),
                ¬e ∣ q) →
          (∀ q ∈ S, ∀ χ ∈ P q, χ.IsPrimitive ∧ χ ≠ 1) →
          (∀ q ∈ S, ∀ χ ∈ P q, 1 ≤ y q χ ∧ y q χ ≤ X) →
          (∑ q ∈ S, (∑ χ ∈ P q, ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) / (q.totient : ℝ)) ≤
            X * Real.exp (-(1 / 524288 : ℝ) * Real.sqrt (Real.log X)) := by
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  refine (hcast.eventually larsen_small_conductor_mean).mono ?_
  intro X h S P y hS hP hy
  let T := larsenPageCutoff (X : ℝ)
  let F := (Finset.univ : Finset (Fin T)).filter (fun q ↦ q.val + 1 ∈ S)
  have hF (q : Fin T) (hq : q ∈ F) : q.val + 1 ∈ S := (Finset.mem_filter.mp hq).2
  have hsmall :=
    h F (fun q ↦ P (q.val + 1)) (fun q hq ↦ hS _ (hF q hq)) (fun q hq ↦ hP _ (hF q hq))
      (fun q ↦ y (q.val + 1)) (fun q hq ↦ hy _ (hF q hq))
  rw [← sum_on_fin_succ (T := T) (fun q hq ↦ ⟨(hS q hq).1.le, conductor_lt_page (hS q hq).2.1⟩)]
  exact hsmall

/-- For sufficiently large natural `X`, bound the totient-normalized absolute
Mangoldt sums over allowed primitive nonprincipal characters of conductor at most
`X^(2/5)`. The character endpoints can vary in `[1,X]`. Exclude multiples of
conductors in the fixed Landau–Page rectangle. Combine the small- and large-conductor
bounds at `exp (sqrt (log X) / 524288)` and absorb the factor from their sum. -/
public theorem larsen_primitive_conductor_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E :=
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
          (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ) (P : (q : ℕ) → Finset (DirichletCharacter ℂ q)),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          (∀ q ∈ S, 1 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
          (∀ q ∈ S, ∀ χ ∈ P q, χ.IsPrimitive ∧ χ ≠ 1) →
          ∀ y : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
            (∀ q ∈ S, ∀ χ ∈ P q, 1 ≤ y q χ ∧ y q χ ≤ X) →
              (∑ q ∈ S,
                  (∑ χ ∈ P q, ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) / (q.totient : ℝ)) ≤
                (X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log X)) := by
  have ha : (0 : ℝ) < 1 / 524288 := by norm_num only
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hroot := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp hcast
  refine
    (low_conductor_mean_nat.and
          ((DirichletLFunction.LogFreeDensity.vaughan_large_conductor_mean ha).and
            ((hroot.eventually_ge_atTop 4194304).and (Filter.eventually_ge_atTop (1 : ℕ))))).mono
      ?_
  intro X ⟨hlo, hhi, hrootX, hX⟩ T E Q S P hQ hS hP y hy
  classical
  let u := Real.sqrt (Real.log (X : ℝ))
  let C := Real.exp ((1 / 524288 : ℝ) * u)
  let A := S.filter (fun q : ℕ ↦ (q : ℝ) ≤ C)
  let B := S.filter (fun q : ℕ ↦ ¬(q : ℝ) ≤ C)
  have hA (q : ℕ) (hq : q ∈ A) : q ∈ S ∧ (q : ℝ) ≤ C := Finset.mem_filter.mp hq
  have hB (q : ℕ) (hq : q ∈ B) : q ∈ S ∧ ¬(q : ℝ) ≤ C := Finset.mem_filter.mp hq
  let F q := (∑ χ ∈ P q, ‖Arithmetic.characterMangoldtSum (y q χ) χ‖) / (q.totient : ℝ)
  have hlow : (∑ q ∈ A, F q) ≤ X * Real.exp (-(1 / 524288 : ℝ) * u) :=
    hlo P y (fun q hq ↦ ⟨(hS q (hA q hq).1).1, (hA q hq).2, (hS q (hA q hq).1).2.2⟩)
      (fun q hq ↦ hP q (hA q hq).1) (fun q hq ↦ hy q (hA q hq).1)
  let y' (q : ℕ) (χ : DirichletCharacter ℂ q) := if χ ∈ P q then y q χ else 1
  have hyy' (q : ℕ) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ P q) : y' q χ = y q χ := ite_eq_left hχ
  have hsub :=
    mean_of_subfamily (S := B) P (fun q hq χ hχ ↦ (hP q (hB q hq).1 χ hχ).1) y y'
      (fun q _ χ hχ ↦ hyy' q χ hχ)
  have hbounds (q : ℕ) (hq : q ∈ B) (χ : DirichletCharacter ℂ q) : 1 ≤ y' q χ ∧ ⌊y' q χ⌋₊ ≤ X := by
    by_cases hχ : χ ∈ P q
    · rw [hyy' q χ hχ]
      exact ⟨(hy q (hB q hq).1 χ hχ).1, Nat.floor_le_of_le (hy q (hB q hq).1 χ hχ).2⟩
    · change 1 ≤ (if χ ∈ P q then y q χ else 1) ∧ ⌊if χ ∈ P q then y q χ else 1⌋₊ ≤ X
      simp only [ite_eq_right hχ, le_rfl, true_and, Nat.floor_one, hX]
  have hhigh : (∑ q ∈ B, F q) ≤ (X : ℝ) * Real.exp (-(1 / 2097152 : ℝ) * u) := by
    refine
      hsub.trans
        ((hhi hQ
              (fun q hq ↦ ⟨(hS q (hB q hq).1).1, lt_of_not_ge (hB q hq).2, (hS q (hB q hq).1).2.1⟩)
              y' (fun q hq χ _ ↦ hbounds q hq χ)).trans_eq
          ?_)
    congr 2
    ring
  have hsmallrate : Real.exp (-(1 / 524288 : ℝ) * u) ≤ Real.exp (-(1 / 2097152 : ℝ) * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg _))
  have hu : 1 ≤ (1 / 4194304 : ℝ) * u := by
    change (4194304 : ℝ) ≤ u at hrootX
    linarith only [hrootX]
  have he : 2 ≤ Real.exp ((1 / 4194304 : ℝ) * u) := by
    linarith only [Real.add_one_le_exp ((1 / 4194304 : ℝ) * u), hu]
  change (∑ q ∈ S, F q) ≤ (X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) * u)
  calc
    _ = (∑ q ∈ A, F q) + ∑ q ∈ B, F q :=
      (Finset.sum_filter_add_sum_filter_not S (fun q : ℕ ↦ (q : ℝ) ≤ C) F).symm
    _ ≤ 2 * ((X : ℝ) * Real.exp (-(1 / 2097152 : ℝ) * u)) :=
      (add_le_add (hlow.trans (mul_le_mul_of_nonneg_left hsmallrate (Nat.cast_nonneg _)))
            hhigh).trans_eq
        (by ring)
    _ ≤ Real.exp ((1 / 4194304 : ℝ) * u) * ((X : ℝ) * Real.exp (-(1 / 2097152 : ℝ) * u)) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = (X : ℝ) * (Real.exp ((1 / 4194304 : ℝ) * u) * Real.exp (-(1 / 2097152 : ℝ) * u)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

end PseudoPrime.AnalyticNumberTheory.AGP
