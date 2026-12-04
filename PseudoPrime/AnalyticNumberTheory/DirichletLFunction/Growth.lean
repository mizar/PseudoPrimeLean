/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PseudoPrime.AnalyticNumberTheory.Gamma.GrowthElementary
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.Growth
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.VerticalGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Boundedness of partial Dirichlet character sums

This file records the elementary fact that partial sums `∑_{k=1}^n χ(k)` of a nontrivial
Dirichlet character are bounded (uniformly in `n`), by periodicity plus
`MulChar.sum_eq_zero_of_ne_one`. This is the input replacing the linearly-growing `⌊t⌋` term
in the classical zeta Euler-Maclaurin
argument with a bounded one for `L(s, χ)`, `χ` nonprincipal,
letting a single level of Abel summation give a growth bound valid on `Re s > 0` (no sawtooth
refinement needed).
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

variable {N : ℕ} [NeZero N]

/-- `N` consecutive naturals starting at `a + 1` map bijectively onto `ZMod N`. -/
theorem bijOn_natCast_add_one_add (a : ℕ) :
    Set.BijOn (fun j : ℕ => ((a + 1 + j : ℕ) : ZMod N)) (Finset.range N) Set.univ := by
  refine ⟨fun j _ => Set.mem_univ _, ?_, ?_⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    have heq' : ((j₁ : ℕ) : ZMod N) = ((j₂ : ℕ) : ZMod N) := by
      have hcast : ((a + 1 + j₁ : ℕ) : ZMod N) = ((a + 1 + j₂ : ℕ) : ZMod N) := heq
      push_cast at hcast
      linear_combination hcast
    have hmod : j₁ ≡ j₂ [MOD N] := (ZMod.natCast_eq_natCast_iff j₁ j₂ N).mp heq'
    exact Nat.ModEq.eq_of_lt_of_lt hmod hj₁ hj₂
  · intro c _
    refine ⟨(c - (a + 1 : ZMod N)).val, ?_, ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio]
      exact ZMod.val_lt _
    · change ((a + 1 + (c - (a + 1 : ZMod N)).val : ℕ) : ZMod N) = c
      have hcast :
        ((a + 1 + (c - (a + 1 : ZMod N)).val : ℕ) : ZMod N) =
          (a + 1 : ZMod N) + (((c - (a + 1 : ZMod N)).val : ℕ) : ZMod N) := by
        push_cast
        ring
      rw [hcast, ZMod.natCast_rightInverse (c - (a + 1 : ZMod N))]
      ring

/-- Sum over any block of `N` consecutive naturals (indices `a+1, …, a+N`) of a nontrivial
character vanishes. -/
theorem character_sum_period_eq_zero {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) (a : ℕ) :
    ∑ k ∈ Finset.Icc (a + 1) (a + N), ψ k = 0 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hIcc : Finset.Icc (a + 1) (a + N) = (Finset.range N).image (fun j => a + 1 + j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      refine ⟨k - (a + 1), ?_, ?_⟩
      · calc
          k - (a + 1) ≤ (a + N) - (a + 1) := Nat.sub_le_sub_right h.2 (a + 1)
          _ = N - 1 := Nat.add_sub_add_left a N 1
          _ < N := Nat.sub_lt hNpos (Nat.zero_lt_succ 0)
      · calc
          a + 1 + (k - (a + 1)) = (k - (a + 1)) + (a + 1) := Nat.add_comm _ _
          _ = k := Nat.sub_add_cancel h.1
    · intro h
      obtain ⟨j, hj, hjk⟩ := h
      constructor
      · calc
          a + 1 ≤ a + 1 + j := Nat.le_add_right (a + 1) j
          _ = k := hjk
      · calc
          k = a + 1 + j := hjk.symm
          _ = a + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
          _ ≤ a + N := Nat.add_le_add_left (Nat.succ_le_of_lt hj) a
  rw [hIcc, Finset.sum_image (fun j₁ _ j₂ _ h => Nat.add_left_cancel h)]
  have hbij := bijOn_natCast_add_one_add (N := N) a
  have hreindex :
    ∑ j ∈ Finset.range N, ψ ((a + 1 + j : ℕ)) = ∑ c ∈ (Finset.univ : Finset (ZMod N)), ψ c := by
    apply Finset.sum_nbij (fun j : ℕ => ((a + 1 + j : ℕ) : ZMod N))
    · intro j _
      exact Finset.mem_univ _
    · exact hbij.injOn
    · intro c hc
      simpa only [Nat.cast_add, Nat.cast_one, Finset.coe_range, Set.mem_image, Set.mem_Iio] using
        hbij.surjOn (Set.mem_univ c)
    · intro j _
      rfl
  rw [hreindex]
  exact MulChar.sum_eq_zero_of_ne_one hψ

/-- Partial character sums are periodic with period `N`. -/
theorem character_sum_periodic {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + N), ψ k = ∑ k ∈ Finset.Icc 1 n, ψ k := by
  have hunion : Finset.Icc 1 (n + N) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hk1, hknN⟩
      by_cases hkn : k ≤ n
      · exact Or.inl ⟨hk1, hkn⟩
      · exact Or.inr ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hkn), hknN⟩
    · rintro (⟨hk1, hkn⟩ | ⟨hkn1, hknN⟩)
      · exact ⟨hk1, Nat.le_trans hkn (Nat.le_add_right n N)⟩
      · exact ⟨Nat.le_trans (Nat.le_add_left 1 n) hkn1, hknN⟩
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (n + N)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    exact Nat.not_succ_le_self n (Nat.le_trans hk2.1 hk1.2)
  rw [hunion, Finset.sum_union hdisj, character_sum_period_eq_zero hψ n, add_zero]

/--
Input/assumptions: a nontrivial Dirichlet character `ψ` modulo `N`.
Conclusion: every partial sum `∑_{k=1}^n ψ(k)` has norm at most `N`, uniformly in `n`.
Content: partial sums are periodic with period `N` (blocks of `N` consecutive terms sum to zero,
by `MulChar.sum_eq_zero_of_ne_one` and a bijection between `N` consecutive naturals and `ZMod N`),
so it suffices to bound one period, where the crude termwise bound `‖ψ(k)‖ ≤ 1` already gives
`≤ N`.
Role: is the input replacing the linearly-growing `⌊t⌋` term of the classical zeta
Euler-Maclaurin argument with a bounded one, letting a single level of Abel summation give
an `L(s, ψ)` growth
bound valid on `Re s > 0` for nonprincipal `ψ` (no sawtooth refinement needed, unlike `ζ`).
-/
theorem norm_sum_Icc_one_le {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, ψ k‖ ≤ N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with hn | hn
    · calc
        ‖∑ k ∈ Finset.Icc 1 n, ψ k‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖ψ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          exact DirichletCharacter.norm_le_one ψ k
        _ = (n : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
        _ ≤ N := by exact_mod_cast hn.le
    · have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      have hm : n - N < n := Nat.sub_lt (Nat.lt_of_lt_of_le hNpos hn) hNpos
      have hmn : n - N + N = n := Nat.sub_add_cancel hn
      have hperiodic := character_sum_periodic hψ (n - N)
      rw [hmn] at hperiodic
      rw [hperiodic]
      exact ih (n - N) hm

/--
Input/assumptions: a Dirichlet character `ψ` modulo `N` with `N > 1`, a nonzero `s`.
Conclusion: the finite Abel-summation identity
`∑_{k=1}^M ψ(k) k^{-s} = A(M) M^{-s} + s ∫_1^M t^{-s-1} A(⌊t⌋) dt`, where
`A(n) := ∑_{k=1}^n ψ(k)`.
Content: apply `sum_mul_eq_sub_integral_mul₀` (Abel summation) to the coefficient sequence `ψ`
and the smooth weight `t ↦ t^{-s}`, mirroring
`PseudoPrime.AnalyticNumberTheory.RiemannZeta.sum_cpow_eq_sub_integral`
(the unweighted zeta identity) with `ψ` in place of
`PseudoPrime.AnalyticNumberTheory.RiemannZeta.oneFromOne`.
Role: the finite identity, the starting point for the `M → ∞` limit
giving `L(s, ψ)`'s Abel/Mellin integral representation on `Re s > 0`, without the `ζ`-style
sawtooth correction (the partial sums `A(n)` are already bounded,
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.norm_sum_Icc_one_le`, unlike
`ζ`'s linearly growing `⌊t⌋`).
-/
theorem sum_charCpow_eq_sub_integral {N : ℕ} [NeZero N] (hN1 : 1 < N) {ψ : DirichletCharacter ℂ N}
    {s : ℂ} (hs0 : s ≠ 0) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ψ k * (k : ℂ) ^ (-s) =
      (∑ k ∈ Finset.Icc 1 M, ψ k) * (M : ℂ) ^ (-s) +
        s *
          ∫ t in Set.Ioc (1 : ℝ) (M : ℝ), (t : ℂ) ^ (-s - 1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) := by
  have hψ0 : ψ (0 : ℕ) = 0 := by
    have hcop : ¬Nat.Coprime 0 N := by
      rw [Nat.coprime_zero_left]
      exact Ne.symm (Nat.ne_of_lt hN1)
    simpa only [Int.cast_natCast] using
      (DirichletCharacter.apply_eq_zero_iff ψ ((0 : ℕ) : ℤ)).mpr
        (by simpa only [Nat.isCoprime_iff_coprime] using hcop)
  have hf_diff :
    ∀ t ∈ Set.Icc (1 : ℝ) (M : ℝ), DifferentiableAt ℝ (fun y : ℝ => (y : ℂ) ^ (-s)) t := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    have ht0 : t ≠ (0 : ℝ) := by linarith only [ht.1]
    exact (RiemannZeta.hasDerivAt_cpow_neg hs0 ht0).differentiableAt
  have hf_int :
    MeasureTheory.IntegrableOn (deriv (fun y : ℝ => (y : ℂ) ^ (-s))) (Set.Icc (1 : ℝ) (M : ℝ)) := by
    have hderiv_eq :
      ∀ t ∈ Set.Icc (1 : ℝ) (M : ℝ),
        deriv (fun y : ℝ => (y : ℂ) ^ (-s)) t = -s * (t : ℂ) ^ (-s - 1) := by
      intro t ht
      simp only [Set.mem_Icc] at ht
      have ht0 : t ≠ (0 : ℝ) := by linarith only [ht.1]
      exact (RiemannZeta.hasDerivAt_cpow_neg hs0 ht0).deriv
    exact ((RiemannZeta.continuousOn_deriv_cpow_neg s zero_lt_one).congr hderiv_eq).integrableOn_Icc
  have hraw := sum_mul_eq_sub_integral_mul₀ (fun k : ℕ => ψ k) hψ0 (M : ℝ) hf_diff hf_int
  rw [Nat.floor_natCast] at hraw
  push_cast at hraw
  have h4 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, ψ k = ∑ k ∈ Finset.Icc 1 n, ψ k := fun n ↦ by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,
      Finset.sum_insert
        (by
          intro h
          exact (Nat.not_succ_le_zero 0) (Finset.mem_Icc.mp h).1),
      hψ0, zero_add, zero_add]
  have hlhs :
    ∑ k ∈ Finset.Icc 0 M, (k : ℂ) ^ (-s) * ψ k = ∑ k ∈ Finset.Icc 1 M, ψ k * (k : ℂ) ^ (-s) := by
    rw [←
      Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
        (fun k hk0M hk1 => by
          simp only [Finset.mem_Icc] at hk0M hk1
          have hk0 : k = 0 :=
            Nat.eq_zero_of_not_pos (fun hkpos => hk1 ⟨Nat.succ_le_iff.mpr hkpos, hk0M.2⟩)
          rw [hk0, hψ0, mul_zero])]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_comm]
  rw [hlhs, h4] at hraw
  have hint_eq :
    ∫ t in Set.Ioc (1 : ℝ) (M : ℝ),
        deriv (fun y : ℝ => (y : ℂ) ^ (-s)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, ψ k =
      -s * ∫ t in Set.Ioc (1 : ℝ) (M : ℝ), (t : ℂ) ^ (-s - 1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [Set.mem_Ioc] at ht
    dsimp only
    have ht0 : t ≠ (0 : ℝ) := by linarith only [ht.1]
    rw [h4 ⌊t⌋₊, (RiemannZeta.hasDerivAt_cpow_neg hs0 ht0).deriv]
    ring
  rw [hint_eq] at hraw
  linear_combination hraw

/-- Pointwise bound on the Abel/Mellin integrand, for any `s` and `t > 0`: `A` is bounded
(`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.norm_sum_Icc_one_le`), so
`‖t^{-s-1} · A(⌊t⌋)‖ ≤ N · t^{-(Re s + 1)}`. -/
theorem norm_charCpow_mul_partialSum_le {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1)
    {s : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k‖ ≤ (N : ℝ) * t ^ (-(s.re + 1)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have h1 : (-s - 1).re = -(s.re + 1) := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    ring
  rw [h1]
  calc
    t ^ (-(s.re + 1)) * ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k‖ ≤ t ^ (-(s.re + 1)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (norm_sum_Icc_one_le hψ ⌊t⌋₊) (Real.rpow_nonneg ht.le _)
    _ = (N : ℝ) * t ^ (-(s.re + 1)) := by ring

/--
Input/assumptions: a nontrivial Dirichlet character `ψ` modulo `N`, and `Re s > 0`.
Conclusion: the Abel/Mellin integrand `t ↦ t^{-s-1} · A(⌊t⌋)`, where
`A(n) := ∑_{k=1}^n ψ(k)`, is integrable on `Set.Ioi 1`.
Content: dominate by `N · t^{-(Re s + 1)}`, itself integrable on `Ioi 1` since `Re s + 1 > 1`
(`integrableOn_Ioi_rpow_of_lt`), using
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.norm_sum_Icc_one_le` for the numerator bound;
mirrors `PseudoPrime.AnalyticNumberTheory.RiemannZeta.integrableOn_cpow_mul_sawtooth_Ioi` with
a bounded partial character sum in place of the bounded sawtooth correction.
Role: the integrability step, needed for the `M → ∞` limit of
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.sum_charCpow_eq_sub_integral` giving
the Abel/Mellin representation of `L(s, ψ)` on `Re s > 0`.
-/
theorem integrableOn_charCpow_partialSum {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k))
      (Set.Ioi (1 : ℝ)) := by
  have hdom :
    MeasureTheory.IntegrableOn (fun t : ℝ => (N : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith only [hs]) zero_lt_one).const_mul _
  refine MeasureTheory.Integrable.mono' hdom ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
      intro y hy
      simp only [Set.mem_Ioi] at hy
      exact
        (Complex.continuousAt_ofReal_cpow_const y (-s - 1)
            (Or.inr (by exact ne_of_gt (lt_trans zero_lt_one hy)))).continuousWithinAt
    have h1 :
      MeasureTheory.AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
      hcont.aestronglyMeasurable measurableSet_Ioi
    have hmeas : Measurable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ψ k) := Measurable.of_discrete
    have h2 :
      MeasureTheory.AEStronglyMeasurable (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
      (hmeas.comp Nat.measurable_floor).aestronglyMeasurable
    exact h1.mul h2
  · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
    simp only [Set.mem_Ioi] at ht
    exact norm_charCpow_mul_partialSum_le hψ (lt_trans zero_lt_one ht)

/-! ### Holomorphicity of the Abel/Mellin integral via the Mellin transform

`I(s) := ∫_{Ioi 1} t^{-s-1} · A(⌊t⌋) dt`, where `A(n) := ∑_{k=1}^n ψ(k)`, is (up to the
affine change of variable `w = -s`) the Mellin transform of `A(⌊·⌋)` restricted to `Ioi 1`
(extended by `0` on `(0,1]`). Since `A` is bounded
(`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.norm_sum_Icc_one_le`) and the extension
vanishes near `0`, mathlib's general Mellin-transform holomorphicity criterion applies
directly, with no `Re s` lower bound needed beyond `Re s > 0` — unlike the `ζ` case
no second Euler-Maclaurin layer is required since `A` is
already `O(1)`, not `O(t)`. -/

/-- `A(⌊t⌋)`, extended by `0` on `(0,1]`, viewed as a complex-valued function of `t > 0`. -/
noncomputable def charPartialSumIndicator {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (t : ℝ) :
    ℂ :=
  if t ≤ 1 then 0 else ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k

/-- For any character of nonzero level, the truncated partial-sum indicator is measurable.
Compose the discrete partial-sum function with the measurable natural floor and split
at the measurable set `t ≤ 1`. This supplies measurability for the Mellin transform. -/
theorem measurable_charPartialSumIndicator {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    Measurable (charPartialSumIndicator ψ) := by
  unfold charPartialSumIndicator
  have hmeas : Measurable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ψ k) := Measurable.of_discrete
  exact Measurable.ite measurableSet_Iic measurable_const (hmeas.comp Nat.measurable_floor)

/-- For a nontrivial character, the indicator has norm at most its level `N` at every
real `t`. Below the cutoff it is zero; above it, use the uniform partial-sum bound.
This is the constant majorant for local integrability and growth at infinity. -/
theorem norm_charPartialSumIndicator_le {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1)
    (t : ℝ) : ‖charPartialSumIndicator ψ t‖ ≤ N := by
  unfold charPartialSumIndicator
  split_ifs with h
  · simp only [norm_zero]
    exact Nat.cast_nonneg N
  · exact norm_sum_Icc_one_le hψ ⌊t⌋₊

/-- For any character and `t ≤ 1`, the partial-sum indicator is zero by its defining
cutoff. This removes the near-zero part of its Mellin integral. -/
theorem partialSumIndicator_zero_of_le_one {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N} {t : ℝ}
    (ht : t ≤ 1) : charPartialSumIndicator ψ t = 0 := by
  unfold charPartialSumIndicator
  rw [ite_eq_left ht]

/-- For any character and `t > 1`, the indicator equals the sum of character values
from `1` to the natural floor of `t`. Unfold the upper branch to identify its
Mellin transform with the Abel integral. -/
theorem charPartialSumIndicator_eq_of_lt {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N} {t : ℝ}
    (ht : 1 < t) : charPartialSumIndicator ψ t = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k := by
  unfold charPartialSumIndicator
  rw [ite_eq_right (not_le.mpr ht)]

/-- Above the cutoff at one, translating the partial-sum indicator by the modulus leaves it
unchanged for a nonprincipal character. The natural floor translates by the same modulus. -/
private theorem charPartialSumIndicator_add_period {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {t : ℝ} (ht : 1 < t) :
    charPartialSumIndicator ψ (t + N) = charPartialSumIndicator ψ t := by
  have hshift : 1 < t + N := ht.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg N))
  rw [charPartialSumIndicator_eq_of_lt hshift, charPartialSumIndicator_eq_of_lt ht,
    Nat.floor_add_natCast (zero_le_one.trans ht.le), character_sum_periodic hψ]

/-- Measurability and the uniform modulus bound give integrability on every bounded interval. -/
private theorem intervalIntegrable_charPartialSum {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) (a b : ℝ) :
    IntervalIntegrable (charPartialSumIndicator ψ) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  have hfinite : MeasureTheory.volume (Set.uIoc a b) < ⊤ :=
    (MeasureTheory.measure_mono Set.uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top
  exact
    (MeasureTheory.integrableOn_const (C := (N : ℝ)) hfinite.ne (by finiteness)).mono'
      (measurable_charPartialSumIndicator ψ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ norm_charPartialSumIndicator_le hψ t)

/-- The primitive based at one of a centered partial sum is periodic above one if the centered
integral over the first period vanishes. The value at the cutoff does not affect the integrals. -/
private theorem charPartialSum_primitive_add_period {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {m : ℂ}
    (hmean : (∫ t in (1 : ℝ)..1 + (N : ℝ), charPartialSumIndicator ψ t - m) = 0) {b : ℝ}
    (hb : 1 ≤ b) :
    (∫ t in (1 : ℝ)..b + (N : ℝ), charPartialSumIndicator ψ t - m) =
      ∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m := by
  let f := fun t ↦ charPartialSumIndicator ψ t - m
  have hi (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b :=
    (intervalIntegrable_charPartialSum hψ a b).sub intervalIntegrable_const
  change (∫ t in (1 : ℝ)..b + (N : ℝ), f t) = ∫ t in (1 : ℝ)..b, f t
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 (1 + N)) (hi (1 + N) (b + N)), hmean,
    zero_add, ← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr_Ioo_of_le hb
  intro t ht
  exact congrArg (fun z ↦ z - m) (charPartialSumIndicator_add_period hψ ht.1)

/-- A centered primitive with zero integral over the first period is bounded by the pointwise
norm bound times one period. Reduce the upper endpoint by whole periods before estimating. -/
private theorem norm_charPartialSum_primitive_le {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {m : ℂ} {b : ℝ} (hb : 1 ≤ b)
    (hmean : (∫ t in (1 : ℝ)..1 + (N : ℝ), charPartialSumIndicator ψ t - m) = 0) :
    ‖∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m‖ ≤ (N + ‖m‖) * N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let k := ⌊(b - 1) / (N : ℝ)⌋₊
  let r := b - (k : ℝ) * N
  have hk : (k : ℝ) ≤ (b - 1) / N := Nat.floor_le (div_nonneg (sub_nonneg.mpr hb) hN.le)
  have hk' : (b - 1) / N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : 1 ≤ r := by
    dsimp only [r]
    linarith only [(le_div_iff₀ hN).mp hk]
  have hr' : r < 1 + N := by
    dsimp only [r]
    have h := (div_lt_iff₀ hN).mp hk'
    linarith only [h, add_mul (k : ℝ) 1 (N : ℝ), one_mul (N : ℝ)]
  have hreduce (j : ℕ) :
    (∫ t in (1 : ℝ)..r + (j : ℝ) * N, charPartialSumIndicator ψ t - m) =
      ∫ t in (1 : ℝ)..r, charPartialSumIndicator ψ t - m := by
    induction j with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        charPartialSum_primitive_add_period hψ hmean
          (hr.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hN.le))),
        ih]
  have heq : r + (k : ℝ) * N = b := sub_add_cancel _ _
  rw [← heq, hreduce]
  refine
    (intervalIntegral.norm_integral_le_of_norm_le_const
          (fun t _ ↦
            (norm_sub_le _ _).trans
              (add_le_add (norm_charPartialSumIndicator_le hψ t) le_rfl))).trans
      ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hr']) (add_nonneg hN.le (norm_nonneg _))

/-- A nonprincipal character of modulus `N` admits a centering constant of norm at most `N`
such that the primitive of the centered partial-sum indicator, based at one, has norm at most
`2 * N ^ 2` above one. Take the average over the first period to obtain a bounded primitive
for a second Abel summation. -/
theorem exists_bounded_charPartialSum_primitive {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) :
    ∃ m : ℂ,
      ‖m‖ ≤ N ∧
        ∀ b : ℝ,
          1 ≤ b → ‖∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m‖ ≤ 2 * (N : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let A := ∫ t in (1 : ℝ)..1 + (N : ℝ), charPartialSumIndicator ψ t
  let m := (N : ℝ)⁻¹ • A
  have hA : ‖A‖ ≤ (N : ℝ) * N := by
    have h :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := 1 + (N : ℝ))
        (fun t _ ↦ norm_charPartialSumIndicator_le hψ t)
    simpa only [add_sub_cancel_left, abs_of_nonneg hN.le] using h
  have hm : ‖m‖ ≤ N := by
    change ‖(N : ℝ)⁻¹ • A‖ ≤ N
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN.le)]
    exact
      (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hN.le)).trans_eq (inv_mul_cancel_left₀ hN.ne' _)
  have hint := intervalIntegrable_charPartialSum hψ 1 (1 + N)
  have hmean : (∫ t in (1 : ℝ)..1 + (N : ℝ), charPartialSumIndicator ψ t - m) = 0 := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left]
    change A - (N : ℝ) • ((N : ℝ)⁻¹ • A) = 0
    rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul, sub_self]
  refine ⟨m, hm, fun b hb ↦ (norm_charPartialSum_primitive_le hψ hb hmean).trans ?_⟩
  calc
    (N + ‖m‖) * N ≤ (N + N) * N := mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) hN.le
    _ = 2 * (N : ℝ) ^ 2 := by ring

/-- For a nontrivial character, the indicator is locally integrable on the positive
real axis. Measurability and its constant norm bound give integrability on every
compact set of finite measure. This supplies the Mellin holomorphicity criterion. -/
theorem locallyIntegrableOn_partialSum {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) :
    MeasureTheory.LocallyIntegrableOn (charPartialSumIndicator ψ) (Set.Ioi (0 : ℝ)) := by
  refine (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr fun K _ hK ↦ ?_
  apply
    MeasureTheory.Integrable.mono'
      (MeasureTheory.integrableOn_const (C := (N : ℝ)) hK.measure_lt_top.ne (by finiteness))
  · exact (measurable_charPartialSumIndicator ψ).aestronglyMeasurable.restrict
  · exact Filter.Eventually.of_forall fun t => norm_charPartialSumIndicator_le hψ t

/-- For a nontrivial character, the indicator is `O(t^0)` as `t → ∞`. Its uniform
norm bound by `N` gives the Big-O coefficient directly. This fixes the upper
growth threshold in the Mellin holomorphicity criterion. -/
theorem isBigO_atTop_charPartialSumIndicator {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) : charPartialSumIndicator ψ =O[Filter.atTop] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (N : ℝ)
  filter_upwards with t
  rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact norm_charPartialSumIndicator_le hψ t

/-- For any character and real exponent `b`, the indicator is `O(t^(-b))` as
`t → 0` through positive values. It vanishes identically near zero, so eventual
equality with zero proves the bound without nontriviality. This allows any
near-zero threshold in the Mellin holomorphicity criterion. -/
theorem isBigO_partialSum_near_zero {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N} (b : ℝ) :
    charPartialSumIndicator ψ =O[nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))] fun t : ℝ => t ^ (-b) := by
  have hev : charPartialSumIndicator ψ =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))] 0 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num only)),
      self_mem_nhdsWithin] with t ht1 ht2
    exact partialSumIndicator_zero_of_le_one ht1.le
  exact hev.trans_isBigO (Asymptotics.isBigO_zero (fun t : ℝ => t ^ (-b)) _)

/-- The Abel integral `I(s)`, as the Mellin transform of
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.charPartialSumIndicator ψ`, is
holomorphic in `w` throughout `Re w < 0` (no lower bound: the indicator vanishes identically
near `0`, so the near-zero growth threshold `b` can be taken as negative as needed). -/
theorem differentiableAt_mellin_partialSum {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {w : ℂ} (hw1 : w.re < 0) :
    DifferentiableAt ℂ (mellin (charPartialSumIndicator ψ)) w :=
  mellin_differentiableAt_of_isBigO_rpow (locallyIntegrableOn_partialSum hψ)
    (isBigO_atTop_charPartialSumIndicator hψ) (by simpa only using hw1)
    (isBigO_partialSum_near_zero (w.re - 1)) (sub_lt_self w.re zero_lt_one)

/-- `mellin (PseudoPrime.AnalyticNumberTheory.DirichletLFunction.charPartialSumIndicator ψ) w`
agrees with the Abel integral `I` at `w = -s`,
provided `Re s > 0` (so the integral is genuinely convergent,
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.integrableOn_charCpow_partialSum`). -/
theorem mellin_charPartialSumIndicator_eq {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    mellin (charPartialSumIndicator ψ) (-s) =
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k := by
  have hint1 :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • charPartialSumIndicator ψ t)
      (Set.Ioc (0 : ℝ) 1) := by
    apply MeasureTheory.integrableOn_zero.congr_fun_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [partialSumIndicator_zero_of_le_one ht.2, smul_zero]
  have hint2 :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • charPartialSumIndicator ψ t)
      (Set.Ioi (1 : ℝ)) := by
    have heq :
      (fun t : ℝ =>
          (t : ℂ) ^ (-s - 1) •
            charPartialSumIndicator ψ
              t) =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)))]
        (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Set.mem_Ioi] at ht
      rw [charPartialSumIndicator_eq_of_lt ht, smul_eq_mul]
    rw [MeasureTheory.IntegrableOn, MeasureTheory.integrable_congr heq]
    exact integrableOn_charCpow_partialSum hψ hs
  rw [mellin,
    show Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) from by
      ext t
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht
        by_cases h : t ≤ 1
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr (not_le.mp h)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact lt_trans zero_lt_one ht,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℂ)) fun t ht => by
      rw [partialSumIndicator_zero_of_le_one ht.2, smul_zero],
    MeasureTheory.integral_zero, zero_add]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [Set.mem_Ioi] at ht
  change
    (t : ℂ) ^ (-s - 1) • charPartialSumIndicator ψ t =
      (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k
  rw [charPartialSumIndicator_eq_of_lt ht, smul_eq_mul]

/-- **the Abel/Mellin identity**: the Abel/Mellin integral `I(s) = ∫_{Ioi 1} t^{-s-1} · A(⌊t⌋) dt`
is holomorphic in `s` throughout `Re s > 0`. -/
theorem differentiableAt_charAbelIntegral {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ
      (fun s => ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) s := by
  have hcomp : DifferentiableAt ℂ (fun s : ℂ => -s) s := by fun_prop
  have hd : DifferentiableAt ℂ (mellin (charPartialSumIndicator ψ)) (-s) :=
    differentiableAt_mellin_partialSum hψ
      (by
        simp only [Complex.neg_re]
        exact neg_lt_zero.mpr hs)
  have hcd := hd.comp s hcomp
  have heq :
    (mellin (charPartialSumIndicator ψ) ∘ fun s : ℂ => -s) =ᶠ[nhds s]
      (fun s => ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show (0 : ℝ) < s.re from hs : s ∈ Complex.re ⁻¹' Set.Ioi (0 : ℝ))] with
      t ht
    exact mellin_charPartialSumIndicator_eq hψ ht
  exact hcd.congr_of_eventuallyEq heq.symm

/-- **the continuation identity**: for `Re s > 1`, `L(s, ψ)` equals `s` times the Abel/Mellin
integral `I(s)`, obtained as the `M → ∞` limit of the finite identity
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.sum_charCpow_eq_sub_integral` (the
`A(M) M^{-s}` boundary term vanishes since `A` is bounded and `M^{-s} → 0`). -/
theorem lFunction_eq_mul_charAbelIntegral {N : ℕ} [NeZero N] (hN1 : 1 < N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction ψ s =
      s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k := by
  have hs0 : s ≠ 0 := fun h => by
    simp only [h, Complex.zero_re] at hs
    linarith only [hs]
  have hsumtail :
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M, ψ k * (k : ℂ) ^ (-s)) Filter.atTop
      (nhds (DirichletCharacter.LFunction ψ s)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
    have hsumm := DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hs
    have hhasSum := hsumm.LSeriesHasSum
    have hcongr :
      ∀ M : ℕ,
        ∑ k ∈ Finset.Icc 1 M, ψ k * (k : ℂ) ^ (-s) =
          ∑ n ∈ Finset.range (M + 1), LSeries.term (fun n => ψ n) s n := by
      intro M
      rw [Nat.range_succ_eq_Icc_zero, ←
        Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
          (fun k hk hk1 => by
            simp only [Finset.mem_Icc] at hk hk1
            have hk0 : k = 0 :=
              Nat.eq_zero_of_not_pos (fun hkpos => hk1 ⟨Nat.succ_le_iff.mpr hkpos, hk.2⟩)
            rw [hk0]
            simp only [LSeries.term, ↓reduceIte])]
      exact
        Finset.sum_congr rfl fun k hk => by
          simp only [Finset.mem_Icc] at hk
          rw [LSeries.term_of_ne_zero (Ne.symm (Nat.ne_of_lt (Nat.lt_of_succ_le hk.1))),
            Complex.cpow_neg, div_eq_mul_inv]
    simp_rw [hcongr]
    exact hhasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hz : Filter.Tendsto (fun M : ℕ => ‖(M : ℂ) ^ (-s)‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (RiemannZeta.tendsto_natCast_cpow_atTop_zero (z := -s)
        (by
          simp only [Complex.neg_re]
          linarith only [hs]))
  have hAM :
    Filter.Tendsto (fun M : ℕ => (∑ k ∈ Finset.Icc 1 M, ψ k) * (M : ℂ) ^ (-s)) Filter.atTop
      (nhds 0) := by
    apply squeeze_zero_norm' (a := fun M : ℕ => (N : ℝ) * ‖(M : ℂ) ^ (-s)‖)
    · filter_upwards with M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_Icc_one_le hψ M) (norm_nonneg _)
    · simpa only [mul_zero] using hz.const_mul (N : ℝ)
  have heqIoc :
    (fun M : ℕ =>
        ∫ t in Set.Ioc (1 : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) =ᶠ[Filter.atTop]
      (fun M : ℕ =>
        ∫ t in (1 : ℝ)..(M : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hM)]
  have hI0 :
    Filter.Tendsto
      (fun M : ℕ => ∫ t in (1 : ℝ)..(M : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k)
      Filter.atTop
      (nhds (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_charCpow_partialSum hψ (lt_trans zero_lt_one hs)) tendsto_natCast_atTop_atTop
  have hI :
    Filter.Tendsto
      (fun M : ℕ =>
        s * ∫ t in Set.Ioc (1 : ℝ) (M : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k)
      Filter.atTop
      (nhds (s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k)) :=
    (hI0.congr' heqIoc.symm).const_mul s
  have hraw := hAM.add hI
  rw [zero_add] at hraw
  refine tendsto_nhds_unique hsumtail (hraw.congr' (Filter.Eventually.of_forall fun M => ?_))
  exact (sum_charCpow_eq_sub_integral hN1 hs0 M).symm

/-- **the continuation theorem**: the equality `L(s, ψ) = s · I(s)` extends from `Re s > 1` to
all of `Re s > 0`, via the identity theorem: `LFunction ψ` is entire (`ψ` nontrivial) and
`s ↦ s · I(s)` is analytic on `Re s > 0` by `differentiableAt_charAbelIntegral`,
and they agree on the open, nonempty subset `Re s > 1` by `lFunction_eq_mul_charAbelIntegral`. -/
theorem L_eq_mul_abelIntegral_of_re_pos {N : ℕ} [NeZero N] (hN1 : 1 < N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction ψ s =
      s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k := by
  set U : Set ℂ := {u : ℂ | 0 < u.re} with hU_def
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hlin : IsLinearMap ℝ Complex.re := ⟨Complex.add_re, Complex.smul_re⟩
  have hUconn : IsPreconnected U := (convex_halfSpace_gt hlin 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) U :=
    (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hUopen
  have hg :
    AnalyticOnNhd ℂ
      (fun u => u * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-u - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k)
      U := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro u hu
    exact
      ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ => u) u).mul
          (differentiableAt_charAbelIntegral hψ hu)).differentiableWithinAt
  have h0 : (2 : ℂ) ∈ U := by simp only [hU_def, Set.mem_ofPred_eq, Complex.re_ofNat, Nat.ofNat_pos]
  have hfg :
    (DirichletCharacter.LFunction ψ) =ᶠ[nhds (2 : ℂ)]
      (fun u => u * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-u - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by
          change (1 : ℝ) < 2
          norm_num only)] with
      z hz
    exact lFunction_eq_mul_charAbelIntegral hN1 hψ hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUconn h0 hfg hs

/-- The partial-sum indicator is right-continuous above one, since the natural floor is constant
between a point and the next integer. -/
private theorem continuousWithin_partialSum_right {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 1 < x) : ContinuousWithinAt (charPartialSumIndicator ψ) (Set.Ici x) x := by
  apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
  have hnear : Set.Iio ((⌊x⌋₊ : ℝ) + 1) ∈ nhdsWithin x (Set.Ici x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.lt_floor_add_one x))
  filter_upwards [self_mem_nhdsWithin, hnear] with y hy hy'
  have hyx : 1 < y := hx.trans_le hy
  have hfloor : ⌊y⌋₊ = ⌊x⌋₊ :=
    (Nat.floor_eq_iff (zero_le_one.trans hyx.le)).mpr
      ⟨(Nat.floor_le (zero_le_one.trans hx.le)).trans hy, hy'⟩
  rw [charPartialSumIndicator_eq_of_lt hx, charPartialSumIndicator_eq_of_lt hyx, hfloor]

/-- The centered primitive has right derivative equal to the centered indicator above one.
Use the right-continuous value of the indicator at jumps. -/
private theorem centeredPrimitive_hasDeriv_right {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 1 < x) (m : ℂ)
    (hi : IntervalIntegrable (fun t ↦ charPartialSumIndicator ψ t - m) MeasureTheory.volume 1 x) :
    HasDerivWithinAt (fun b : ℝ ↦ ∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m)
      (charPartialSumIndicator ψ x - m) (Set.Ioi x) x := by
  have hc := (continuousWithin_partialSum_right ψ hx).sub (continuousWithinAt_const (b := m))
  have hm :
    StronglyMeasurableAtFilter (fun t ↦ charPartialSumIndicator ψ t - m) (nhdsWithin x (Set.Ioi x))
      MeasureTheory.volume :=
    ((measurable_charPartialSumIndicator ψ).sub
        (measurable_const (a := m))).stronglyMeasurable.stronglyMeasurableAtFilter
  exact
    (intervalIntegral.integral_hasDerivWithinAt_right hi (s := Set.Ici x) hm
          (hc.mono Set.Ioi_subset_Ici_self)).mono
      Set.Ioi_subset_Ici_self

/-- Integrate a differentiable weight against the centered partial sum on a finite interval.
The right derivative suffices at jumps of the partial sum. -/
private theorem centeredPartialSum_integral_mul {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (m : ℂ) {b : ℝ} (hb : 1 ≤ b) {w w' : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 1 b))
    (hd : ∀ x ∈ Set.Ioo 1 b, HasDerivAt w (w' x) x)
    (hw' : IntervalIntegrable w' MeasureTheory.volume 1 b)
    (hi :
      ∀ a b : ℝ,
        IntervalIntegrable (fun t ↦ charPartialSumIndicator ψ t - m) MeasureTheory.volume a b) :
    (∫ t in (1 : ℝ)..b, w t * (charPartialSumIndicator ψ t - m)) =
      w b * (∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m) -
        ∫ x in (1 : ℝ)..b, w' x * (∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m) := by
  have hwc : ContinuousOn w (Set.uIcc 1 b) := by simpa only [Set.uIcc_of_le hb] using hw
  have hvc := (intervalIntegral.continuous_primitive hi 1).continuousOn (s := Set.uIcc 1 b)
  have hwd (x : ℝ) (hx : x ∈ Set.Ioo (min 1 b) (max 1 b)) :
    HasDerivWithinAt w (w' x) (Set.Ioi x) x :=
    (hd x (by simpa only [min_eq_left hb, max_eq_right hb] using hx)).hasDerivWithinAt
  have hvd (x : ℝ) (hx : x ∈ Set.Ioo (min 1 b) (max 1 b)) :=
    centeredPrimitive_hasDeriv_right ψ (by simpa only [min_eq_left hb] using hx.1) m (hi 1 x)
  simpa only [intervalIntegral.integral_same, mul_zero, sub_zero] using
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hwc hvc hwd hvd hw' (hi 1 b)

/-- Apply finite-interval integration by parts to a nonzero complex exponent. The primitive
vanishes at one, leaving the upper endpoint term and the integral with exponent decreased by one. -/
private theorem centeredPartialSum_integral_cpow {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (m a : ℂ) (ha : a ≠ 0) {b : ℝ} (hb : 1 ≤ b)
    (hi :
      ∀ x y : ℝ,
        IntervalIntegrable (fun t ↦ charPartialSumIndicator ψ t - m) MeasureTheory.volume x y) :
    (∫ t in (1 : ℝ)..b, (t : ℂ) ^ a * (charPartialSumIndicator ψ t - m)) =
      (b : ℂ) ^ a * (∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m) -
        a *
          ∫ x in (1 : ℝ)..b,
            (x : ℂ) ^ (a - 1) * (∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m) := by
  have hc (r : ℂ) : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ r) (Set.Icc 1 b) := by
    intro x hx
    exact
      (Complex.continuousAt_ofReal_cpow_const x r
          (Or.inr (ne_of_gt (zero_lt_one.trans_le hx.1)))).continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Set.Ioo 1 b) :=
    hasDerivAt_ofReal_cpow_const (ne_of_gt (zero_lt_one.trans hx.1)) ha
  have hw' : IntervalIntegrable (fun x : ℝ ↦ a * (x : ℂ) ^ (a - 1)) MeasureTheory.volume 1 b :=
    (continuousOn_const.mul (hc (a - 1))).intervalIntegrable_of_Icc hb
  rw [centeredPartialSum_integral_mul m hb (hc a) hd hw' hi]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- Extend the weighted integration by parts identity to infinity when both integrals converge.
A bounded centered primitive and a negative real exponent make the upper endpoint term vanish. -/
private theorem centeredPartialSum_integral_Ioi_cpow {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (m a : ℂ) (ha : a.re < 0) {B : ℝ}
    (hbound : ∀ b : ℝ, 1 ≤ b → ‖∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m‖ ≤ B)
    (hi :
      ∀ x y : ℝ,
        IntervalIntegrable (fun t ↦ charPartialSumIndicator ψ t - m) MeasureTheory.volume x y)
    (hleft :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ a * (charPartialSumIndicator ψ t - m))
        (Set.Ioi 1))
    (hright :
      MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (a - 1) * (∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m))
        (Set.Ioi 1)) :
    (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ a * (charPartialSumIndicator ψ t - m)) =
      -a *
        ∫ x in Set.Ioi (1 : ℝ),
          (x : ℂ) ^ (a - 1) * (∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m) := by
  have ha₀ : a ≠ 0 := fun he ↦ (he ▸ ha).false
  have hlim :
    Filter.Tendsto (fun b : ℝ ↦ (b : ℂ) ^ a * (∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun b : ℝ ↦ b ^ a.re * B) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with b hb
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hb)]
      exact mul_le_mul_of_nonneg_left (hbound b hb) (Real.rpow_nonneg (zero_le_one.trans hb) _)
    · simpa only [neg_neg, zero_mul] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).mul_const B
  have hl := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hleft Filter.tendsto_id
  have hr := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hright Filter.tendsto_id
  have he :=
    (hlim.sub (hr.const_mul a)).congr'
      (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with b hb
        exact (centeredPartialSum_integral_cpow m a ha₀ hb hi).symm)
  simpa only [zero_sub, neg_mul] using tendsto_nhds_unique hl he

/-- A bounded measurable factor preserves integrability of a complex power above one
when the exponent has real part less than minus one. -/
private theorem integrableOn_cpow_mul_bounded {f : ℝ → ℂ}
    (hf : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 1))) {r : ℂ}
    (hr : r.re < -1) {C : ℝ} (hC : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ C) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ r * f x) (Set.Ioi 1) := by
  have hp := integrableOn_Ioi_cpow_of_lt hr (c := 1) zero_lt_one
  refine
    ((integrableOn_Ioi_rpow_of_lt hr (c := 1) zero_lt_one).mul_const C).mono'
      (hp.aestronglyMeasurable.mul hf) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
  exact mul_le_mul_of_nonneg_left (hC x hx) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)

private theorem L_eq_second_abelIntegral_of_re_pos {N : ℕ} [NeZero N] (hN : 1 < N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re) {m : ℂ} {B : ℝ}
    (hbound : ∀ b : ℝ, 1 ≤ b → ‖∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m‖ ≤ B) :
    ψ.LFunction s =
      m +
        s * (s + 1) *
          ∫ x in Set.Ioi (1 : ℝ),
            (x : ℂ) ^ (-s - 1 - 1) * (∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m) := by
  have hi (x y : ℝ) :
    IntervalIntegrable (fun t ↦ charPartialSumIndicator ψ t - m) MeasureTheory.volume x y :=
    (intervalIntegrable_charPartialSum hψ x y).sub intervalIntegrable_const
  let a := -s - 1
  let f := fun t ↦ charPartialSumIndicator ψ t - m
  let P := fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, f t
  have ha : a.re < -1 := by
    dsimp only [a, Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith only [hs]
  have ha' : (a - 1).re < -1 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith only [ha]
  have hleft : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ a * f x) (Set.Ioi 1) :=
    integrableOn_cpow_mul_bounded
      (((measurable_charPartialSumIndicator ψ).sub measurable_const).aestronglyMeasurable) ha
      (fun x _ ↦
        (norm_sub_le _ _).trans (add_le_add (norm_charPartialSumIndicator_le hψ x) (le_refl ‖m‖)))
  have hright : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (a - 1) * P x) (Set.Ioi 1) :=
    integrableOn_cpow_mul_bounded (intervalIntegral.continuous_primitive hi 1).aestronglyMeasurable
      ha' (fun b hb ↦ hbound b hb.le)
  have hparts :=
    centeredPartialSum_integral_Ioi_cpow m a (ha.trans (by norm_num only)) hbound hi hleft hright
  have hpow := integrableOn_Ioi_cpow_of_lt ha (c := 1) zero_lt_one
  have hmean : (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ a * m) = s⁻¹ * m := by
    rw [MeasureTheory.integral_mul_const, integral_Ioi_cpow_of_lt ha zero_lt_one,
      Complex.ofReal_one, Complex.one_cpow]
    change -(1 : ℂ) / (-s - 1 + 1) * m = _
    rw [sub_add_cancel, div_neg, neg_div, neg_neg, one_div]
  rw [L_eq_mul_abelIntegral_of_re_pos hN hψ hs]
  have hsplit :
    (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k) =
      ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ a * f t + (t : ℂ) ^ a * m) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [a, f]
    rw [← mul_add]
    rw [sub_add_cancel, charPartialSumIndicator_eq_of_lt ht]
  rw [hsplit, MeasureTheory.integral_add hleft (hpow.mul_const m), hmean, hparts]
  have hs₀ : s ≠ 0 := fun he ↦ (he ▸ hs).false
  dsimp only [a, P, f]
  rw [mul_add, ← mul_assoc s s⁻¹, mul_inv_cancel₀ hs₀, one_mul, ← mul_assoc, neg_sub,
    sub_neg_eq_add, add_comm 1 s, add_comm]

/-- The second Abel formula extends to real parts greater than minus one. The bounded primitive
is zero below one after truncation, so its Mellin transform is holomorphic on the needed
half-plane and agrees with the integral above one. -/
theorem L_eq_second_abelIntegral {N : ℕ} [NeZero N] (hN : 1 < N) {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : -1 < s.re) {m : ℂ} {B : ℝ}
    (hbound : ∀ b : ℝ, 1 ≤ b → ‖∫ t in (1 : ℝ)..b, charPartialSumIndicator ψ t - m‖ ≤ B) :
    ψ.LFunction s =
      m +
        s * (s + 1) *
          ∫ x in Set.Ioi (1 : ℝ),
            (x : ℂ) ^ (-s - 1 - 1) * (∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m) := by
  have hi (x y : ℝ) :
    IntervalIntegrable (fun t ↦ charPartialSumIndicator ψ t - m) MeasureTheory.volume x y :=
    (intervalIntegrable_charPartialSum hψ x y).sub intervalIntegrable_const
  let P := fun x : ℝ ↦ ∫ t in (1 : ℝ)..max 1 x, charPartialSumIndicator ψ t - m
  have hPc : Continuous P :=
    (intervalIntegral.continuous_primitive hi 1).comp (continuous_const.max continuous_id)
  have hPzero {x : ℝ} (hx : x ≤ 1) : P x = 0 := by
    simp only [P, max_eq_left hx, intervalIntegral.integral_same]
  have hPbig : P =O[Filter.atTop] fun x : ℝ ↦ x ^ (-(0 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound B
    filter_upwards with x
    simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using
      hbound (max 1 x) (le_max_left 1 x)
  have hPsmall (b : ℝ) : P =O[nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))] fun x : ℝ ↦ x ^ (-b) := by
    have hz : P =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))] 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with x hx
      exact hPzero hx.le
    exact hz.trans_isBigO (Asymptotics.isBigO_zero _ _)
  have hdiff {w : ℂ} (hw : w.re < 0) : DifferentiableAt ℂ (mellin P) w :=
    mellin_differentiableAt_of_isBigO_rpow (hPc.locallyIntegrable.locallyIntegrableOn (Set.Ioi 0))
      hPbig (by simpa only using hw) (hPsmall (w.re - 1)) (sub_lt_self w.re zero_lt_one)
  have htransform (z : ℂ) :
    mellin P (-z - 1) =
      ∫ x in Set.Ioi (1 : ℝ),
        (x : ℂ) ^ (-z - 1 - 1) * (∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m) := by
    unfold mellin
    have hh (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ) \ Set.Ioi 1) : (x : ℂ) ^ (-z - 1 - 1) • P x = 0 := by
      rw [hPzero (le_of_not_gt hx.2), smul_zero]
    calc
      _ = ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-z - 1 - 1) • P x :=
        MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (Set.Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one)) hh
      _ = _ := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp only [smul_eq_mul, P, max_eq_right (show (1 : ℝ) ≤ x from hx.le)]
  let U : Set ℂ := {z | -1 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U :=
    (convex_halfSpace_gt (show IsLinearMap ℝ Complex.re from ⟨Complex.add_re, Complex.smul_re⟩)
        (-1)).isPreconnected
  let F := fun z : ℂ ↦ m + z * (z + 1) * mellin P (-z - 1)
  have hF : AnalyticOnNhd ℂ F U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hw : (-z - 1).re < 0 := by
      change -1 < z.re at hz
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith only [hz]
    have hz₁ : DifferentiableAt ℂ (fun z : ℂ ↦ -z - 1) z :=
      differentiableAt_id.neg.sub (differentiableAt_const 1)
    have hz₂ : DifferentiableAt ℂ (fun z : ℂ ↦ mellin P (-z - 1)) z := by
      change DifferentiableAt ℂ (mellin P ∘ (fun z : ℂ ↦ -z - 1)) z
      exact (hdiff hw).comp z hz₁
    have hz₃ : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1)) z :=
      differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
    exact ((differentiableAt_const m).add (hz₃.mul hz₂)).differentiableWithinAt
  have hL := (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hU
  have hEq : ψ.LFunction =ᶠ[nhds (1 : ℂ)] F := by
    have hpos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hpos.mem_nhds
        (show 0 < (1 : ℂ).re by
          rw [Complex.one_re]; exact zero_lt_one)] with
      z hz
    change ψ.LFunction z = m + z * (z + 1) * mellin P (-z - 1)
    rw [htransform]
    exact L_eq_second_abelIntegral_of_re_pos hN hψ hz hbound
  have h1 : (1 : ℂ) ∈ U := by
    change -1 < (1 : ℂ).re
    rw [Complex.one_re]
    norm_num only
  calc
    ψ.LFunction s = F s := hL.eqOn_of_preconnected_of_eventuallyEq hF hUc h1 hEq hs
    _ = _ := by
      change m + s * (s + 1) * mellin P (-s - 1) = _
      rw [htransform]

/-- Bound the L-value of a nonprincipal character of modulus `N` on the closed right half-plane.
The centering constant contributes at most `N`. The remaining integral contributes at most
`2 * N ^ 2` times the two factors from Abel summation, including on the imaginary axis. -/
theorem norm_lFunction_le_second_abel {N : ℕ} [NeZero N] (hN : 1 < N) {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖ψ.LFunction s‖ ≤ N + ‖s‖ * ‖s + 1‖ * (2 * (N : ℝ) ^ 2) := by
  obtain ⟨m, hm, hp⟩ := exists_bounded_charPartialSum_primitive hψ
  have hi (x y : ℝ) :
    IntervalIntegrable (fun t ↦ charPartialSumIndicator ψ t - m) MeasureTheory.volume x y :=
    (intervalIntegrable_charPartialSum hψ x y).sub intervalIntegrable_const
  let P := fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, charPartialSumIndicator ψ t - m
  let f := fun x : ℝ ↦ (x : ℂ) ^ (-s - 1 - 1) * P x
  let B : ℝ := 2 * (N : ℝ) ^ 2
  have hr : (-s - 1 - 1).re ≤ (-2 : ℝ) := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith only [hs]
  have hf : MeasureTheory.IntegrableOn f (Set.Ioi 1) :=
    integrableOn_cpow_mul_bounded (intervalIntegral.continuous_primitive hi 1).aestronglyMeasurable
      (hr.trans_lt (by norm_num only)) (fun x hx ↦ hp x hx.le)
  have hd := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num only) zero_lt_one
  have hmajor (x : ℝ) (hx : x ∈ Set.Ioi 1) : ‖f x‖ ≤ x ^ (-2 : ℝ) * B := by
    change 1 < x at hx
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
    exact
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le hr) (hp x hx.le) (norm_nonneg _)
        (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
  have hint : ‖∫ x in Set.Ioi (1 : ℝ), f x‖ ≤ B := by
    have hmono :=
      MeasureTheory.setIntegral_mono_on hf.norm (hd.mul_const B) measurableSet_Ioi hmajor
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (hmono.trans_eq ?_)
    rw [MeasureTheory.integral_mul_const, integral_Ioi_rpow_of_lt (by norm_num only) zero_lt_one,
      Real.one_rpow]
    norm_num only [show (-2 : ℝ) + 1 = -1 by norm_num only, neg_div_neg_eq, div_one, one_mul]
  rw [L_eq_second_abelIntegral hN hψ ((show (-1 : ℝ) < 0 by norm_num only).trans_le hs) hp]
  change ‖m + s * (s + 1) * (∫ x in Set.Ioi (1 : ℝ), f x)‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add hm ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hint (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **the growth bound**: the crude growth bound `|L(s, ψ)| ≤ N |s| / Re s` for `Re s > 0`, obtained
by bounding `I(s)` via
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.norm_charCpow_mul_partialSum_le` and
`∫_1^∞ t^{-σ-1} dt = 1/σ`. -/
theorem norm_lFunction_le {N : ℕ} [NeZero N] (hN1 : 1 < N) {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : ‖DirichletCharacter.LFunction ψ s‖ ≤ (N : ℝ) * ‖s‖ / s.re := by
  rw [L_eq_mul_abelIntegral_of_re_pos hN1 hψ hs, norm_mul]
  have hint : ∫ t in Set.Ioi (1 : ℝ), (N : ℝ) * t ^ (-(s.re + 1)) = (N : ℝ) / s.re := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith only [hs]) zero_lt_one]
    have h1 : -(s.re + 1) + 1 = -s.re := by ring
    rw [h1, Real.one_rpow, neg_div_neg_eq, mul_one_div]
  have hI :
    ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k‖ ≤
      (N : ℝ) / s.re := by
    rw [← hint]
    refine
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
          ((integrableOn_Ioi_rpow_of_lt (by linarith only [hs]) zero_lt_one).const_mul _) ?_)
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
    simp only [Set.mem_Ioi] at ht
    exact norm_charCpow_mul_partialSum_le hψ (lt_trans zero_lt_one ht)
  calc
    ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ψ k‖ ≤
        ‖s‖ * ((N : ℝ) / s.re) :=
      mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = (N : ℝ) * ‖s‖ / s.re := by ring

/-- **the right-half-plane bound**: restricted to `Re s ≥ 1/2`, `norm_lFunction_le` simplifies to
the explicit polynomial growth `|L(s, ψ)| ≤ 2N|s|`. -/
theorem norm_lFunction_le_two_mul {N : ℕ} [NeZero N] (hN1 : 1 < N) {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction ψ s‖ ≤ 2 * (N : ℝ) * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith only [hs]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine (norm_lFunction_le hN1 hψ hs0).trans ?_
  rw [div_le_iff₀ hs0]
  calc
    (N : ℝ) * ‖s‖ = (N : ℝ) * ‖s‖ * 1 := by ring
    _ ≤ (N : ℝ) * ‖s‖ * (2 * s.re) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) (mul_nonneg hNpos.le (norm_nonneg s))
    _ = 2 * (N : ℝ) * ‖s‖ * s.re := by ring

/-! ### `Complex.Gamma` growth on `Re z ≥ 1/4`

`gammaFactor χ s` is `Gammaℝ s = π^{-s/2}Γ(s/2)` or `Gammaℝ(s+1) = π^{-(s+1)/2}Γ((s+1)/2)`,
whose argument has `Re ≥ 1/4` whenever `Re s ≥ 1/2`. Since
`PseudoPrime.AnalyticNumberTheory.Gamma.log_Gamma_le_of_one_le` in `Gamma.GrowthElementary`
only applies once the argument's real part is `≥ 1` (unlike
`PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannXi`'s own `Γ(s/2+1)`, which is shifted by
exactly `1` for this reason), the bound below
reduces `Γ(z)` to `Γ(z+1)/z` (`Complex.Gamma_add_one`) first. -/

/-- Elementary bound `‖Γ(z)‖ ≤ 4 · exp((‖z‖+1)·log(‖z‖+1))` for `Re z ≥ 1/4`, via
`Γ(z) = Γ(z+1)/z` reducing to the `Re ≥ 1` regime where
`PseudoPrime.AnalyticNumberTheory.RiemannZeta.norm_Gamma_le_Gamma_re` and
`PseudoPrime.AnalyticNumberTheory.Gamma.log_Gamma_le_of_one_le` apply,
and `‖z‖ ≥ Re z ≥ 1/4` making `1/‖z‖ ≤ 4` a crude but
sufficient bound on the extra factor. -/
theorem norm_Gamma_le_of_one_quarter_le_re {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.Gamma z‖ ≤ 4 * Real.exp ((‖z‖ + 1) * Real.log (‖z‖ + 1)) := by
  have hzre_le_norm : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hzne : z ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hz
    linarith only [hz]
  have hznorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hzne
  have hz1re : (z + 1).re = z.re + 1 := by simp only [Complex.add_re, Complex.one_re]
  have hz1pos : (0 : ℝ) < (z + 1).re := by
    rw [hz1re]
    linarith only [hz]
  have hz1ge1 : (1 : ℝ) ≤ (z + 1).re := by
    rw [hz1re]
    linarith only [hz]
  have hzinv : (1 : ℝ) / ‖z‖ ≤ 4 := by
    rw [div_le_iff₀ hznorm_pos]
    linarith only [hz, hzre_le_norm]
  have hb : ‖Complex.Gamma (z + 1)‖ ≤ Real.exp ((‖z‖ + 1) * Real.log (‖z‖ + 1)) := by
    have hstep1 : ‖Complex.Gamma (z + 1)‖ ≤ Real.Gamma (z + 1).re :=
      RiemannZeta.norm_Gamma_le_Gamma_re hz1pos
    have hpos : 0 < Real.Gamma (z + 1).re := Real.Gamma_pos_of_pos hz1pos
    have hstep2 : Real.Gamma (z + 1).re ≤ Real.exp ((z + 1).re * Real.log (z + 1).re) := by
      calc
        Real.Gamma (z + 1).re = Real.exp (Real.log (Real.Gamma (z + 1).re)) :=
          (Real.exp_log hpos).symm
        _ ≤ Real.exp ((z + 1).re * Real.log (z + 1).re) :=
          Real.exp_le_exp.mpr (Gamma.log_Gamma_le_of_one_le hz1ge1)
    have hstep3 : (z + 1).re ≤ ‖z‖ + 1 := by
      rw [hz1re]
      linarith only [hzre_le_norm]
    have hstep4 :
      Real.exp ((z + 1).re * Real.log (z + 1).re) ≤ Real.exp ((‖z‖ + 1) * Real.log (‖z‖ + 1)) :=
      Real.exp_le_exp.mpr (Gamma.mul_log_mono_of_one_le hz1ge1 hstep3)
    exact hstep1.trans (hstep2.trans hstep4)
  have hGammaEq : Complex.Gamma z = Complex.Gamma (z + 1) / z := by
    rw [eq_div_iff hzne, mul_comm]
    exact (Complex.Gamma_add_one z hzne).symm
  rw [hGammaEq, norm_div, div_eq_mul_one_div]
  calc
    ‖Complex.Gamma (z + 1)‖ * (1 / ‖z‖) ≤ Real.exp ((‖z‖ + 1) * Real.log (‖z‖ + 1)) * 4 :=
      mul_le_mul hb hzinv (div_pos zero_lt_one hznorm_pos).le (Real.exp_pos _).le
    _ = 4 * Real.exp ((‖z‖ + 1) * Real.log (‖z‖ + 1)) := by ring

/-- Growth bound for Deligne's archimedean factor `Gammaℝ w = π^{-w/2}Γ(w/2)` on `Re w ≥ 1/2`:
the `π^{-w/2}` factor is bounded by its value at `Re w = 1/2` (`π ≥ 1`, exponent decreasing),
and `Γ(w/2)` by
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.norm_Gamma_le_of_one_quarter_le_re`
(`Re(w/2) ≥ 1/4`). -/
theorem norm_Gammaℝ_le {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖Complex.Gammaℝ w‖ ≤
      Real.pi ^ (-(1 : ℝ) / 4) * (4 * Real.exp ((‖w‖ + 1) * Real.log (‖w‖ + 1))) := by
  rw [Complex.Gammaℝ_def, norm_mul]
  have hfac1 : ‖(Real.pi : ℂ) ^ (-w / 2)‖ ≤ Real.pi ^ (-(1 : ℝ) / 4) := by
    have heq : ‖(Real.pi : ℂ) ^ (-w / 2)‖ = Real.pi ^ (-w / 2).re :=
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos _
    rw [heq]
    have hre_eq : (-w / 2).re = -w.re / 2 := by simp only [Complex.div_ofNat_re, Complex.neg_re]
    rw [hre_eq]
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    exact Real.rpow_le_rpow_of_exponent_le hpi1 (by linarith only [hw])
  have hzre : (1 : ℝ) / 4 ≤ (w / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith only [hw]
  have hfac2 : ‖Complex.Gamma (w / 2)‖ ≤ 4 * Real.exp ((‖w / 2‖ + 1) * Real.log (‖w / 2‖ + 1)) :=
    norm_Gamma_le_of_one_quarter_le_re hzre
  have hnormhalf : ‖w / 2‖ = ‖w‖ / 2 := by rw [norm_div, Complex.norm_two]
  have hmono :
    Real.exp ((‖w / 2‖ + 1) * Real.log (‖w / 2‖ + 1)) ≤
      Real.exp ((‖w‖ + 1) * Real.log (‖w‖ + 1)) := by
    apply Real.exp_le_exp.mpr
    apply Gamma.mul_log_mono_of_one_le (by linarith only [norm_nonneg (w / 2)])
    rw [hnormhalf]
    linarith only [norm_nonneg w]
  calc
    ‖(Real.pi : ℂ) ^ (-w / 2)‖ * ‖Complex.Gamma (w / 2)‖ ≤
        Real.pi ^ (-(1 : ℝ) / 4) * (4 * Real.exp ((‖w / 2‖ + 1) * Real.log (‖w / 2‖ + 1))) :=
      mul_le_mul hfac1 hfac2 (norm_nonneg _) (Real.rpow_nonneg Real.pi_pos.le _)
    _ ≤ Real.pi ^ (-(1 : ℝ) / 4) * (4 * Real.exp ((‖w‖ + 1) * Real.log (‖w‖ + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num only))
        (Real.rpow_nonneg Real.pi_pos.le _)

/-- **The gamma-factor bound**: `gammaFactor χ s` is bounded uniformly in the parity of
`χ`, on `Re s ≥ 1/2`. Even case is `norm_Gammaℝ_le` directly; odd case applies it at `s + 1`
(`Re(s+1) ≥ 3/2 ≥ 1/2`) and absorbs `‖s+1‖ ≤ ‖s‖ + 1` into the same envelope shape via
`PseudoPrime.AnalyticNumberTheory.Gamma.mul_log_mono_of_one_le`. -/
theorem norm_gammaFactor_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {s : ℂ}
    (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.gammaFactor χ s‖ ≤
      Real.pi ^ (-(1 : ℝ) / 4) * (4 * Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2))) := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    refine (norm_Gammaℝ_le hs).trans ?_
    have hmono :
      Real.exp ((‖s‖ + 1) * Real.log (‖s‖ + 1)) ≤ Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)) :=
      Real.exp_le_exp.mpr
        (Gamma.mul_log_mono_of_one_le (by linarith only [norm_nonneg s])
          (by linarith only [norm_nonneg s]))
    exact
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num only))
        (Real.rpow_nonneg Real.pi_pos.le _)
  · rw [hχ.gammaFactor_def]
    have hs1 : 1 / 2 ≤ (s + 1).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith only [hs]
    refine (norm_Gammaℝ_le hs1).trans ?_
    have hnorm1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by
      calc
        ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le s 1
        _ = ‖s‖ + 1 := by norm_num only [norm_one]
    have hmono :
      Real.exp ((‖s + 1‖ + 1) * Real.log (‖s + 1‖ + 1)) ≤
        Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)) :=
      Real.exp_le_exp.mpr
        (Gamma.mul_log_mono_of_one_le (by linarith only [norm_nonneg (s + 1)])
          (by linarith only [hnorm1]))
    exact
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num only))
        (Real.rpow_nonneg Real.pi_pos.le _)

/-- **the gamma-factor input**: an explicit order-one growth bound for `completedLFunction χ` on
`Re s ≥ 1/2`, combining `norm_lFunction_le_two_mul` with the Gamma-factor bound
`PseudoPrime.AnalyticNumberTheory.DirichletLFunction.norm_gammaFactor_le` via
`completedLFunction χ s = LFunction χ s * gammaFactor χ s`
(`LFunction_eq_completed_div_gammaFactor`, `gammaFactor` nonvanishing on `Re s > 0`
via `Complex.Gammaℝ_ne_zero_of_re_pos`). -/
theorem norm_completedLFunction_le {N : ℕ} [NeZero N] (hN1 : 1 < N) {χ : DirichletCharacter ℂ N}
    (hχ1 : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.completedLFunction χ s‖ ≤
      2 * (N : ℝ) * ‖s‖ *
        (Real.pi ^ (-(1 : ℝ) / 4) * (4 * Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)))) := by
  have hgamma_ne : DirichletCharacter.gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with hχ | hχ
    · rw [hχ.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith only [hs])
    · rw [hχ.gammaFactor_def]
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re, Complex.one_re]
      linarith only [hs]
  have hcompleted_eq :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN1.ne'),
      div_mul_cancel₀ _ hgamma_ne]
  rw [hcompleted_eq, norm_mul]
  exact
    mul_le_mul (norm_lFunction_le_two_mul hN1 hχ1 hs) (norm_gammaFactor_le hs) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num only) (Nat.cast_nonneg N))
        (norm_nonneg s))

/-! ### Extending to `Re s < 1/2` via the functional equation

`IsPrimitive.completedLFunction_one_sub` reflects `completedLFunction χ` at `1 - s` to
`completedLFunction χ⁻¹` at `s`, up to the elementary factors `N^{s-1/2}` and `rootNumber χ`.
Only crude (not sharp) bounds on these two factors are needed to keep the growth order-one;
in particular the classical fact `‖rootNumber χ‖ = 1` (via `|gaussSum| = √N`) is not needed.
-/

/-- Crude bound: `‖gaussSum χ stdAddChar‖ ≤ N`, via the triangle inequality and
`‖χ a‖ ≤ 1`, `‖stdAddChar a‖ = 1` (termwise), summed over the `N` elements of `ZMod N`.
-/
theorem norm_gaussSum_stdAddChar_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} :
    ‖gaussSum χ (ZMod.stdAddChar (N := N))‖ ≤ (N : ℝ) := by
  rw [gaussSum]
  calc
    ‖∑ a, χ a * ZMod.stdAddChar a‖ ≤ ∑ a : ZMod N, ‖χ a * ZMod.stdAddChar a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
      exact DirichletCharacter.norm_le_one χ a
    _ = (N : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

/-- Crude bound: `‖rootNumber χ‖ ≤ N` (far from the sharp value `1`, but sufficient to keep
the functional-equation reflection order-one in the growth argument). -/
theorem norm_rootNumber_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} :
    ‖DirichletCharacter.rootNumber χ‖ ≤ (N : ℝ) := by
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, norm_pow, Complex.norm_I, one_pow, div_one]
  have hNhalf : (1 : ℝ) ≤ ‖(N : ℂ) ^ (1 / 2 : ℂ)‖ := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from by
        norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
          Complex.ofReal_ofNat, Nat.cast_ofNat],
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
    simp only [Complex.ofReal_re]
    exact
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
        (by norm_num only)
  calc
    ‖gaussSum χ (ZMod.stdAddChar (N := N))‖ / ‖(N : ℂ) ^ (1 / 2 : ℂ)‖ ≤
        ‖gaussSum χ (ZMod.stdAddChar (N := N))‖ :=
      div_le_self (norm_nonneg _) hNhalf
    _ ≤ (N : ℝ) := norm_gaussSum_stdAddChar_le

/-- An order-one growth bound for `completedLFunction χ` on `Re s < 1/2`,
`χ` primitive. Reflects `s` to `1 - s` (where `Re(1-s) > 1/2`, so `norm_completedLFunction_le`
applies to `χ⁻¹`) via
`IsPrimitive.completedLFunction_one_sub`, absorbing `N^{1/2-s}` and `rootNumber χ` with the
crude bounds above. -/
theorem norm_completedLFunction_lt_half_le {N : ℕ} [NeZero N] (hN1 : 1 < N)
    {χ : DirichletCharacter ℂ N} (hprimitive : χ.IsPrimitive) (hχ1inv : χ⁻¹ ≠ 1) {s : ℂ}
    (hs : s.re < 1 / 2) :
    ‖DirichletCharacter.completedLFunction χ s‖ ≤
      (N : ℝ) ^ (1 / 2 - s.re) * (N : ℝ) *
        (2 * (N : ℝ) * ‖1 - s‖ *
          (Real.pi ^ (-(1 : ℝ) / 4) *
            (4 * Real.exp ((‖1 - s‖ + 2) * Real.log (‖1 - s‖ + 2))))) := by
  have heq :
    DirichletCharacter.completedLFunction χ s =
      (N : ℂ) ^ (1 / 2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hprimitive.completedLFunction_one_sub (1 - s)
    rwa [show (1 : ℂ) - (1 - s) = s from by ring,
      show (1 - s : ℂ) - 1 / 2 = 1 / 2 - s from by ring] at h
  have hs1re : 1 / 2 ≤ ((1 : ℂ) - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith only [hs]
  have hNpow : ‖(N : ℂ) ^ (1 / 2 - s)‖ = (N : ℝ) ^ (1 / 2 - s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
    congr 1
    simp only [one_div, Complex.sub_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
      div_self_mul_self']
  rw [heq, norm_mul, norm_mul]
  exact
    mul_le_mul
      (mul_le_mul hNpow.le norm_rootNumber_le (norm_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      (norm_completedLFunction_le hN1 hχ1inv hs1re) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Nat.cast_nonneg N))

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
