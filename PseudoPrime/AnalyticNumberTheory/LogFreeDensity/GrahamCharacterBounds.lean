/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Algebra.Order.Chebyshev
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.GrahamSieveWeights
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.LargeSieve

/-! # Primitive character sums with Graham sieve weights -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- On a subset of the positive prefix, a Graham coefficient square sum
bounds the threshold times the number of primitive characters whose twisted polynomial reaches
a given squared threshold. The twist may vary with the index and has norm at most `M`. -/
theorem graham_char_count_le {U V X Q : ℕ} (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (a : ℕ → ℂ) (M B threshold : ℝ) (ha : ∀ n ∈ S, ‖a n‖ ≤ M)
    (hB :
      ∑ n ∈ Finset.Ioc 0 X,
          ((∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d) / Real.log ((V : ℝ) / U)) ^ 2 ≤
        B) :
    let w (n : ℕ) := (∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d) / Real.log ((V : ℝ) / U)
    (∑ q ∈ (Finset.Ioc 1 Q).attach,
          (((primitiveCharacters q.val).filter
                (fun χ ↦
                  threshold ≤
                    Complex.normSq (∑ n ∈ S, (a n * (w n : ℂ)) * χ (n : ZMod q.val)))).card :
            ℝ)) *
        threshold ≤
      ((X : ℝ) + 2 * ((Q * Q : ℕ) : ℝ)) * (M ^ 2 * B) := by
  intro w
  have hs : S ⊆ Finset.Ico 1 (1 + X) := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (hS hn)
    exact Finset.mem_Ico.mpr ⟨hl, Nat.add_comm X 1 ▸ Nat.lt_succ_of_le hu⟩
  apply (charCount_sieve_Ioc Q hQ 1 X S hs (fun n ↦ a n * (w n : ℂ)) threshold).trans
  apply
    mul_le_mul_of_nonneg_left _
      (add_nonneg (Nat.cast_nonneg X) (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  calc
    _ ≤ ∑ n ∈ S, M ^ 2 * (w n) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ ↦ sq_nonneg (w n))).trans hB

/-- For sufficiently large lengths and cutoffs above the square-root power threshold,
the switched Graham mean square gives an explicit large-value count for primitive
character polynomials. The estimate is uniform in the support and bounded twist. -/
theorem eventually_graham_char_count {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ U V : ℕ,
        0 < U →
          U ≤ V →
            V ≤ X →
              (X : ℝ) ^ (1 / 2 + ε) ≤ V →
                let L := Real.log ((V : ℝ) / U)
                0 < L →
                  1 + Real.log X ≤ K * L →
                    (U : ℝ) ^ 2 ≤ X * L →
                      ∀ (Q : ℕ),
                        0 < Q →
                          ∀ S ⊆ Finset.Ioc 0 X,
                            ∀ (a : ℕ → ℂ) (M threshold : ℝ),
                              (∀ n ∈ S, ‖a n‖ ≤ M) →
                                let w (n : ℕ) :=
                                  (∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d) / L
                                (∑ q ∈ (Finset.Ioc 1 Q).attach,
                                      (((primitiveCharacters q.val).filter
                                            (fun χ ↦
                                              threshold ≤
                                                Complex.normSq
                                                  (∑ n ∈ S,
                                                    (a n * (w n : ℂ)) * χ (n : ZMod q.val)))).card :
                                        ℝ)) *
                                    threshold ≤
                                  ((X : ℝ) + 2 * ((Q * Q : ℕ) : ℝ)) *
                                    (M ^ 2 *
                                      (((7000 + 4 * Real.log 4 + 3200 / Real.log 2) * K + 4) *
                                        (X / L))) := by
  filter_upwards [Arithmetic.eventually_graham_normalized_switch hε K] with X hx
  intro U V hU hUV hVX hv L hL hsep hfloor Q hQ S hS a M threshold ha
  exact graham_char_count_le hQ S hS a M _ threshold ha (hx U V hU hUV hVX hv hL hsep hfloor)

/-- For all characters of one nonzero modulus, the polynomial mean square is at
most the totient times the maximum residue multiplicity times coefficient energy.
Parseval groups the coefficients by unit residue before Cauchy-Schwarz is applied. -/
theorem charPoly_residue_bound {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) (B : ℕ)
    (hB : ∀ x : ZMod q, (S.filter (fun n : ℕ ↦ (n : ZMod q) = x)).card ≤ B) :
    (∑ χ : DirichletCharacter ℂ q, Complex.normSq (∑ n ∈ S, a n * χ (n : ZMod q))) ≤
      q.totient * (B * ∑ n ∈ S, ‖a n‖ ^ 2 : ℝ) := by
  classical
  let F (x : ZMod q) := S.filter (fun n : ℕ ↦ (n : ZMod q) = x)
  let T := Finset.univ.filter (fun x : ZMod q ↦ IsUnit x)
  have hp := congrArg Complex.re (charPoly_parseval (q := q) S a)
  simp only [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hp
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hf (x : ZMod q) : Complex.normSq (∑ n ∈ F x, a n) ≤ B * ∑ n ∈ F x, ‖a n‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    exact
      (sq_sum_le_card_mul_sum_sq (s := F x) (f := fun n ↦ ‖a n‖)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB x))
          (Finset.sum_nonneg fun n _ ↦ sq_nonneg _))
  calc
    _ ≤ ∑ x ∈ T, (B : ℝ) * ∑ n ∈ F x, ‖a n‖ ^ 2 := Finset.sum_le_sum fun x _ ↦ hf x
    _ ≤ ∑ x : ZMod q, (B : ℝ) * ∑ n ∈ F x, ‖a n‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum,
        Finset.sum_fiberwise_of_maps_to (fun n (_ : n ∈ S) ↦ Finset.mem_univ (n : ZMod q))
          (fun n ↦ ‖a n‖ ^ 2)]

/-- Up to length `X`, each residue class contains at most `X / q + 1` indices:
the integer quotient distinguishes indices with the same residue. -/
private theorem residue_prefix_card {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (x : ZMod q) : (S.filter (fun n : ℕ ↦ (n : ZMod q) = x)).card ≤ X / q + 1 := by
  let F := S.filter (fun n : ℕ ↦ (n : ZMod q) = x)
  have hi : Set.InjOn (fun n : ℕ ↦ n / q) (F : Set ℕ) := by
    intro m hm n hn he
    have hc := (Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm
    have hr := (ZMod.natCast_eq_natCast_iff m n q).mp hc
    change m / q = n / q at he
    change m % q = n % q at hr
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      _ = n % q + q * (n / q) := by rw [hr, he]
      _ = n := Nat.mod_add_div n q
  have hsub : F.image (fun n ↦ n / q) ⊆ Finset.range (X / q + 1) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    exact
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Finset.mem_Ioc.mp (hS (Finset.mem_filter.mp hn).1)).2))
  simpa only [Finset.card_image_of_injOn hi, Finset.card_range] using Finset.card_le_card hsub

/-- For a fixed nonzero modulus, the full character family has mean square at most
`φ(q) (X / q + 1)` times the coefficient energy on any subset of the positive prefix. -/
theorem charPoly_fixed_level_le {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, Complex.normSq (∑ n ∈ S, a n * χ (n : ZMod q))) ≤
      q.totient * (((X / q + 1 : ℕ) : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2) := by
  exact charPoly_residue_bound S a _ (residue_prefix_card S hS)

/-- At one fixed level the normalised Graham polynomial, twisted by any bounded
complex phase, satisfies a mean-square estimate over all characters, including
imprimitive ones. Above the square-root power threshold the coefficient energy
contributes only a constant multiple of the length divided by logarithmic width. -/
theorem eventually_graham_fixed_level {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ U V : ℕ,
        0 < U →
          U ≤ V →
            V ≤ X →
              (X : ℝ) ^ (1 / 2 + ε) ≤ V →
                let L := Real.log ((V : ℝ) / U)
                0 < L →
                  1 + Real.log X ≤ K * L →
                    (U : ℝ) ^ 2 ≤ X * L →
                      ∀ (q : ℕ) [NeZero q],
                        ∀ S ⊆ Finset.Ioc 0 X,
                          ∀ (a : ℕ → ℂ) (M : ℝ),
                            (∀ n ∈ S, ‖a n‖ ≤ M) →
                              let w (n : ℕ) := (∑ d ∈ n.divisors, Arithmetic.grahamWeight U V d) / L
                              (∑ χ : DirichletCharacter ℂ q,
                                  Complex.normSq (∑ n ∈ S, (a n * (w n : ℂ)) * χ (n : ZMod q))) ≤
                                q.totient *
                                  (((X / q + 1 : ℕ) : ℝ) *
                                    (M ^ 2 *
                                      (((7000 + 4 * Real.log 4 + 3200 / Real.log 2) * K + 4) *
                                        (X / L)))) := by
  filter_upwards [Arithmetic.eventually_graham_normalized_switch hε K] with X hx
  intro U V hU hUV hVX hv L hL hsep hfloor q _ S hS a M ha w
  apply (charPoly_fixed_level_le S hS (fun n ↦ a n * (w n : ℂ))).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ n ∈ S, M ^ 2 * (w n) ^ 2 := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
      exact
        (Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ ↦ sq_nonneg (w n))).trans
          (hx U V hU hUV hVX hv hL hsep hfloor)

/-- On an interval starting at `A`, subtracting `A` before taking the quotient
shows that each residue occurs at most `N / q + 1` times in width `N`. -/
private theorem shifted_residue_card {q A N : ℕ} [NeZero q] (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc A (A + N)) (x : ZMod q) :
    (S.filter (fun n : ℕ ↦ (n : ZMod q) = x)).card ≤ N / q + 1 := by
  let F := S.filter (fun n : ℕ ↦ (n : ZMod q) = x)
  have hi : Set.InjOn (fun n : ℕ ↦ (n - A) / q) (F : Set ℕ) := by
    intro m hm n hn he
    obtain ⟨hmS, hmx⟩ := Finset.mem_filter.mp hm
    obtain ⟨hnS, hnx⟩ := Finset.mem_filter.mp hn
    have hmA := (Finset.mem_Icc.mp (hS hmS)).1
    have hnA := (Finset.mem_Icc.mp (hS hnS)).1
    have hc : ((m - A : ℕ) : ZMod q) = ((n - A : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hmA, Nat.cast_sub hnA, hmx, hnx]
    have hr := (ZMod.natCast_eq_natCast_iff (m - A) (n - A) q).mp hc
    change (m - A) % q = (n - A) % q at hr
    change (m - A) / q = (n - A) / q at he
    have hd : m - A = n - A := by
      calc
        _ = (m - A) % q + q * ((m - A) / q) := (Nat.mod_add_div _ _).symm
        _ = (n - A) % q + q * ((n - A) / q) := by rw [hr, he]
        _ = _ := Nat.mod_add_div _ _
    simpa only [Nat.sub_add_cancel hmA, Nat.sub_add_cancel hnA] using congrArg (· + A) hd
  have hsub : F.image (fun n ↦ (n - A) / q) ⊆ Finset.range (N / q + 1) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    have hu := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hn).1)).2
    exact
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Nat.sub_le_iff_le_add.mpr (hu.trans_eq (Nat.add_comm A N)))))
  simpa only [Finset.card_image_of_injOn hi, Finset.card_range] using Finset.card_le_card hsub

/-- For any coefficients supported in an interval of width `N`, the fixed-level
character mean square is bounded by `N + q` times their energy, independently
of the left endpoint. This applies to narrow logarithmic localization windows. -/
theorem charPoly_fixed_interval_le {q A N : ℕ} [NeZero q] (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc A (A + N)) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, Complex.normSq (∑ n ∈ S, a n * χ (n : ZMod q))) ≤
      ((N : ℝ) + q) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hb := charPoly_residue_bound S a _ (shifted_residue_card (q := q) S hS)
  have hf : q.totient * (N / q + 1) ≤ N + q := by
    calc
      _ ≤ q * (N / q + 1) := Nat.mul_le_mul_right _ (Nat.totient_le q)
      _ ≤ _ := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q (N / q)]
        exact Nat.add_le_add_right (Nat.div_mul_le_self N q) q
  rw [← mul_assoc] at hb
  exact
    hb.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (Finset.sum_nonneg fun n _ ↦ sq_nonneg _))

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
