/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Absolute convergence of the Dedekind zeta series -/

public section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- Grouping the positive-norm ideals by their norms identifies the partial sum of the zeta
coefficients with the ideal counting function. -/
private theorem sum_norm_eq_ideal_count (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (Finset.Icc 1 n).sum
        (fun k ↦ Nat.card { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = k }) =
      Nat.card
        { I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) //
          (I : Ideal (NumberField.RingOfIntegers K)).absNorm ≤ n } := by
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = 0 }
      by
      let _ : Subsingleton { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = 0 } :=
        ⟨fun I J ↦
          Subtype.ext
            ((Ideal.absNorm_eq_zero_iff.mp I.property).trans
              (Ideal.absNorm_eq_zero_iff.mp J.property).symm)⟩
      exact (Nat.card_of_subsingleton ⟨⊥, Ideal.absNorm_bot⟩).symm,
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le, ←
    Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  apply Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ ?_)
  change (I.absNorm ∈ Finset.Icc 0 n) ↔ I.absNorm ≤ n
  exact Finset.mem_Icc.trans (and_iff_right (Nat.zero_le _))

/-- The nonnegative ideal-counting coefficients of Dedekind zeta have a summable L-series
for `1 < s.re`. The linear ideal counting asymptotic bounds the coefficient partial sums. -/
theorem dedekindZeta_lSeriesSummable (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ (Nat.card { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = n } : ℂ)) s := by
  refine
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      hs
  simp only [Real.rpow_one, ← Nat.cast_sum, sum_norm_eq_ideal_count]
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ (NumberField.dedekindZeta_residue K) ?_
  · exact (Filter.eventually_ne_atTop (0 : ℕ)).mono fun _ hn h ↦ (hn (Nat.cast_eq_zero.mp h)).elim
  apply ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
  intro n
  simp only [Function.comp_apply, Nat.cast_le, Pi.div_apply]

/-- The weight of an integral ideal in the Dedekind zeta series. Using the L-series term
convention assigns zero weight to the zero ideal. -/
noncomputable def idealZetaTerm {K : Type} [Field K] [NumberField K] (s : ℂ)
    (I : Ideal (NumberField.RingOfIntegers K)) : ℂ :=
  LSeries.term 1 s I.absNorm

/-- Multiplying a constant L-series term by the size of its ideal norm fiber gives the
corresponding Dedekind zeta coefficient term. -/
private theorem idealZeta_fiber_term (K : Type) [Field K] [NumberField K] (s : ℂ) (n : ℕ) :
    (Nat.card { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = n } : ℂ) *
        LSeries.term 1 s n =
      LSeries.term
        (fun k ↦ (Nat.card { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = k } : ℂ)) s
        n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero, mul_zero]
  simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, div_eq_mul_inv, one_mul]

/-- The sum of the norms of the weights in a fixed fiber equals the norm of the
corresponding L-series term, because the fiber has a constant complex weight. -/
private theorem idealZeta_fiber_norm (K : Type) [Field K] [NumberField K] (s : ℂ) (n : ℕ) :
    (∑' _ : { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = n }, ‖LSeries.term 1 s n‖) =
      ‖LSeries.term
          (fun k ↦ (Nat.card { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = k } : ℂ)) s
          n‖ := by
  let _ := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := NumberField.RingOfIntegers K) n).fintype
  rw [← idealZeta_fiber_term, norm_mul, Complex.norm_natCast, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]

/-- Absolute convergence of the Dedekind zeta sum indexed by individual integral ideals,
obtained by grouping the absolute values by norm. -/
theorem summable_idealZetaTerm (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    Summable (idealZetaTerm (K := K) s) := by
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (NumberField.RingOfIntegers K) → ℕ)
  refine e.summable_iff.mp (Summable.of_norm ?_)
  change
    Summable
      (fun a : Σ n, { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = n } ↦
        ‖LSeries.term 1 s a.2.val.absNorm‖)
  refine Summable.congr ?_ (fun a ↦ congrArg (fun n ↦ ‖LSeries.term 1 s n‖) a.2.property.symm)
  apply (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
  refine ⟨fun n ↦ ?_, ?_⟩
  · let _ :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := NumberField.RingOfIntegers K) n).fintype
    exact (hasSum_fintype _).summable
  · simpa only [idealZeta_fiber_norm] using (dedekindZeta_lSeriesSummable K hs).norm

/-- Reindexing the Dedekind zeta series by individual ideals preserves its sum on
the half-plane of absolute convergence. -/
theorem dedekindZeta_eq_tsum_ideals (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s = ∑' I, idealZetaTerm (K := K) s I := by
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (NumberField.RingOfIntegers K) → ℕ)
  rw [← e.tsum_eq (idealZetaTerm (K := K) s)]
  have h := e.summable_iff.mpr (summable_idealZetaTerm K hs)
  change _ = ∑' a, (idealZetaTerm (K := K) s ∘ e) a
  have hfinite (n : ℕ) : Summable (fun a ↦ (idealZetaTerm (K := K) s ∘ e) ⟨n, a⟩) := by
    let _ :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := NumberField.RingOfIntegers K) n).fintype
    exact (hasSum_fintype _).summable
  rw [h.tsum_sigma' hfinite]
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  let _ := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := NumberField.RingOfIntegers K) n).fintype
  change
    _ =
      ∑' I : { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = n },
        LSeries.term 1 s I.val.absNorm
  have heq (I : { I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = n }) :
    LSeries.term 1 s I.val.absNorm = LSeries.term 1 s n := congrArg (LSeries.term 1 s) I.property
  simp only [heq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    nsmul_eq_mul, ← idealZeta_fiber_term]

/-- The inverse norm power is multiplicative on the monoid of nonzero integral ideals.
This form permits decomposition of the zeta series using prime ideal factorization. -/
noncomputable def nonzeroIdealZetaWeight (K : Type) [Field K] [NumberField K] (s : ℂ) :
    nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) →* ℂ
    where
  toFun I := (I.val.absNorm : ℂ) ^ (-s)
  map_one' := by
    change ((Ideal.absNorm (1 : Ideal (NumberField.RingOfIntegers K)) : ℕ) : ℂ) ^ (-s) = 1
    rw [map_one, Nat.cast_one, Complex.one_cpow]
  map_mul' I J := by
    change
      (Ideal.absNorm (I.val * J.val) : ℂ) ^ (-s) =
        (I.val.absNorm : ℂ) ^ (-s) * (J.val.absNorm : ℂ) ^ (-s)
    rw [map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]

/-- Evaluation of the zeta weight is the inverse power of the absolute ideal norm. -/
theorem nonzeroIdealZetaWeight_apply (K : Type) [Field K] [NumberField K] (s : ℂ)
    (I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))) :
    nonzeroIdealZetaWeight K s I = (I.val.absNorm : ℂ) ^ (-s) := by
  unfold nonzeroIdealZetaWeight
  rfl

/-- On a nonzero ideal, the L-series term convention agrees with the inverse norm power. -/
private theorem idealZetaTerm_nonzero (K : Type) [Field K] [NumberField K] (s : ℂ)
    (I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))) :
    idealZetaTerm (K := K) s I.val = nonzeroIdealZetaWeight K s I := by
  have hI : I.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hn : I.val.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI
  change LSeries.term 1 s I.val.absNorm = (I.val.absNorm : ℂ) ^ (-s)
  rw [LSeries.term_of_ne_zero hn, Pi.one_apply, Complex.cpow_neg, one_div]

/-- The multiplicative weights on nonzero ideals are summable on the half-plane of
absolute convergence of the Dedekind zeta function. -/
theorem summable_nonzeroIdealZetaWeight (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) : Summable (nonzeroIdealZetaWeight K s) :=
  ((summable_idealZetaTerm K hs).subtype
        (fun I ↦ I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)))).congr
    (idealZetaTerm_nonzero K s)

/-- Dedekind zeta is the sum of the multiplicative weights of the nonzero integral ideals.
The zero ideal contributes zero to the sum over all ideals. -/
theorem dedekindZeta_eq_tsum_nonzero_ideals (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) : NumberField.dedekindZeta K s = ∑' I, nonzeroIdealZetaWeight K s I := by
  rw [dedekindZeta_eq_tsum_ideals K hs]
  refine (tsum_subtype_eq_of_support_subset ?_).symm.trans (tsum_congr (idealZetaTerm_nonzero K s))
  intro I hI
  refine mem_nonZeroDivisors_iff_ne_zero.mpr fun he ↦ hI ?_
  change LSeries.term 1 s I.absNorm = 0
  rw [he, map_zero, LSeries.term_zero]

end PseudoPrime.AnalyticNumberTheory.NumberField
