/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.VaughanIdentity
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.LargeSieve
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FixedLevelZeroDetection
import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # The Type I part of Vaughan's mean estimate -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- Identify the positive prefix with the closed interval starting at one. -/
private theorem positive_Ioc_eq_Icc (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by
  ext m
  exact Finset.mem_Ioc.trans ((and_congr_left' Nat.succ_le_iff.symm).trans Finset.mem_Icc.symm)

/-- Extend Pólya–Vinogradov to every positive prefix of a primitive character.
Complete periods cancel since the modulus exceeds one. -/
private theorem primitive_prefix_Ioc_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (n : ℕ) :
    ‖∑ m ∈ Finset.Ioc 0 n, χ m‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  have hn : χ ≠ 1 := by
    rintro rfl
    exact
      (ne_of_lt hq)
        (DirichletCharacter.conductor_one.symm.trans ((DirichletCharacter.isPrimitive_def _).mp hp))
  rw [positive_Ioc_eq_Icc]
  apply (character_prefix_period_bound hn ?_ n).trans (primitive_prefix_log_le hq χ hp)
  exact fun m hm ↦
    Finset.le_sup' (s := Finset.range q) (fun j ↦ ‖∑ i ∈ Finset.Icc 1 j, χ i‖)
      (Finset.mem_range.mpr hm)

/-- The logarithm is monotone on natural arguments, including the zero convention. -/
private theorem log_nat_mono {n m : ℕ} (hnm : n ≤ m) : Real.log n ≤ Real.log m := by
  cases n with
  | zero => simpa only [Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg m
  | succ n => exact Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos n)) (Nat.cast_le.mpr hnm)

/-- Apply discrete summation by parts to a logarithmically weighted prefix.
The error uses the increments of the logarithm and unweighted prefixes. -/
private theorem log_abel_sum (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (Real.log n : ℂ) * f n) =
      (Real.log N : ℂ) * (∑ n ∈ Finset.Ioc 0 N, f n) -
        ∑ j ∈ Finset.range N,
          ((Real.log (j + 1) - Real.log j : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc 0 j, f n := by
  induction N with
  | zero => simp only [Finset.Ioc_self, Finset.range_zero, Finset.sum_empty, mul_zero, sub_self]
  | succ N
    ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih, Finset.sum_range_succ,
      Finset.sum_Ioc_succ_top (Nat.zero_le _), Complex.ofReal_sub]
    push_cast only [Nat.cast_succ]
    ring

/-- A uniform bound `B` on the unweighted prefixes through `N` gives
`2 B log N` for the logarithmically weighted prefix. Sum the positive increments. -/
private theorem norm_log_prefix_le (f : ℕ → ℂ) (N : ℕ) {B : ℝ}
    (hB : ∀ j ≤ N, ‖∑ n ∈ Finset.Ioc 0 j, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc 0 N, (Real.log n : ℂ) * f n‖ ≤ 2 * B * Real.log N := by
  have hw (j : ℕ) : 0 ≤ Real.log (j + 1) - Real.log j := by
    simpa only [Nat.cast_succ] using sub_nonneg.mpr (log_nat_mono (Nat.le_succ j))
  have htail :
    ‖∑ j ∈ Finset.range N, ((Real.log (j + 1) - Real.log j : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc 0 j, f n‖ ≤
      B * Real.log N := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range N, B * (Real.log (j + 1) - Real.log j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB j (Finset.mem_range.mp hj).le) (hw j)
      _ = B * Real.log N := by
        rw [← Finset.mul_sum]
        have ht := Finset.sum_range_sub (fun j : ℕ ↦ Real.log j) N
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.log_zero, sub_zero] at ht
        rw [ht]
  have hhead : ‖(Real.log N : ℂ) * ∑ n ∈ Finset.Ioc 0 N, f n‖ ≤ B * Real.log N := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg N),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hB N le_rfl) (Real.log_natCast_nonneg N)
  rw [log_abel_sum]
  exact (norm_sub_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))

/-- The initial truncated Mangoldt prefix and the two Type I terms for cutoffs
`U` and `V`, with the sign of the correction as in Vaughan's identity. -/
@[expose]
public noncomputable def vaughanTypeIPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) (U V : ℕ) :
    ℂ :=
  Arithmetic.arithmeticCharacterSum y χ (Arithmetic.restrictLE V ArithmeticFunction.vonMangoldt) +
      (∑ d ∈ Finset.Ioc 0 (min U ⌊y⌋₊),
        ((ArithmeticFunction.moebius d : ℂ) * χ d) *
          ∑ m ∈ Finset.Ioc 0 (⌊y⌋₊ / d), (Real.log m : ℂ) * χ m) -
    ∑ d ∈ Finset.Ioc 0 (min (U * V) ⌊y⌋₊),
      ((Arithmetic.vaughanTypeI U V d : ℂ) * χ d) * ∑ m ∈ Finset.Ioc 0 (⌊y⌋₊ / d), χ m

/-- Split the twisted Mangoldt prefix into the Type I contribution and the
remaining Type II sum, with both of its variables above their cutoffs. -/
public theorem vaughan_prefix_split {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) (U V : ℕ) :
    Arithmetic.characterMangoldtSum y χ =
      vaughanTypeIPrefix χ y U V +
        ∑ d ∈ Finset.Ioc V ⌊y⌋₊,
          ((ArithmeticFunction.vonMangoldt d : ℂ) * χ d) *
            ∑ m ∈ Finset.Ioc U (⌊y⌋₊ / d), (Arithmetic.vaughanTypeII U m : ℂ) * χ m :=
  Arithmetic.character_mangoldt_vaughan y χ U V

/-- The short initial term is bounded by the Chebyshev upper bound at `V`,
using that the character values have norm at most one. -/
private theorem vaughan_initial_le {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) (V : ℕ) :
    ‖Arithmetic.arithmeticCharacterSum y χ
          (Arithmetic.restrictLE V ArithmeticFunction.vonMangoldt)‖ ≤
      (Real.log 4 + 4) * V := by
  let S := Finset.Ioc 0 ⌊y⌋₊
  have hs : S.filter (fun n ↦ n ≤ V) ⊆ Finset.Ioc 0 V := by
    intro n hn
    exact
      Finset.mem_Ioc.mpr
        ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
  calc
    _ ≤ ∑ n ∈ S, Arithmetic.restrictLE V ArithmeticFunction.vonMangoldt n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro n _
      have hn : 0 ≤ Arithmetic.restrictLE V ArithmeticFunction.vonMangoldt n :=
        ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_of_le_one_right hn (χ.norm_le_one _)
    _ = ∑ n ∈ S.filter (fun n ↦ n ≤ V), ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      rfl
    _ ≤ ∑ n ∈ Finset.Ioc 0 V, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi V := by rw [Arithmetic.psi_eq_positive_sum, Nat.floor_natCast]
    _ ≤ _ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

/-- A uniform norm bound `A` on this prefix gives an upper bound `D A` for its norm. -/
private theorem norm_short_sum_le {D X : ℕ} {A : ℝ} (hA : 0 ≤ A) (f : ℕ → ℂ)
    (hf : ∀ d ∈ Finset.Ioc 0 (min D X), ‖f d‖ ≤ A) :
    ‖∑ d ∈ Finset.Ioc 0 (min D X), f d‖ ≤ (D : ℝ) * A := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hA

/-- For the logarithmic Type I term, apply the weighted prefix bound at
each complementary cutoff and use the absolute bound one for Möbius. -/
private theorem primary_typeI_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {y : ℝ} {X : ℕ} (hy : ⌊y⌋₊ ≤ X) (U : ℕ) :
    ‖∑ d ∈ Finset.Ioc 0 (min U ⌊y⌋₊),
          ((ArithmeticFunction.moebius d : ℂ) * χ d) *
            ∑ m ∈ Finset.Ioc 0 (⌊y⌋₊ / d), (Real.log m : ℂ) * χ m‖ ≤
      U * (2 * (Real.sqrt q * (1 + Real.log q)) * Real.log X) := by
  let B := Real.sqrt q * (1 + Real.log q)
  have hB : 0 ≤ B :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (Real.log_natCast_nonneg q))
  have h2B : 0 ≤ 2 * B := mul_nonneg (by norm_num only) hB
  apply norm_short_sum_le (mul_nonneg h2B (Real.log_natCast_nonneg X))
  intro d _
  have hcoeff : ‖(ArithmeticFunction.moebius d : ℂ) * χ d‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs]
    have hm : 0 ≤ ((|ArithmeticFunction.moebius d| : ℤ) : ℝ) := by
      exact_mod_cast abs_nonneg (ArithmeticFunction.moebius d)
    exact
      (mul_le_of_le_one_right hm (χ.norm_le_one _)).trans
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [norm_mul]
  refine
    (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans
      ((norm_log_prefix_le (fun n ↦ χ n) _ (fun j _ ↦ primitive_prefix_Ioc_le hq χ hp j)).trans ?_)
  exact mul_le_mul_of_nonneg_left (log_nat_mono ((Nat.div_le_self _ _).trans hy)) h2B

/-- For the Type I correction, bound the outer coefficients by `log X` and
apply Pólya–Vinogradov to the complementary prefixes. -/
private theorem correcting_typeI_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {y : ℝ} {X : ℕ} (hy : ⌊y⌋₊ ≤ X) (U V : ℕ) :
    ‖∑ d ∈ Finset.Ioc 0 (min (U * V) ⌊y⌋₊),
          ((Arithmetic.vaughanTypeI U V d : ℂ) * χ d) * ∑ m ∈ Finset.Ioc 0 (⌊y⌋₊ / d), χ m‖ ≤
      ((U * V : ℕ) : ℝ) * (Real.log X * (Real.sqrt q * (1 + Real.log q))) := by
  let B := Real.sqrt q * (1 + Real.log q)
  have hB : 0 ≤ B :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (Real.log_natCast_nonneg q))
  apply norm_short_sum_le (mul_nonneg (Real.log_natCast_nonneg X) hB)
  intro d hd
  have hdX := (Finset.mem_Ioc.mp hd).2.trans ((min_le_right _ _).trans hy)
  have hcoeff : ‖(Arithmetic.vaughanTypeI U V d : ℂ) * χ d‖ ≤ Real.log X := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact
      ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
            (Arithmetic.abs_vaughan_typeI_le_log U V d)).trans
        (log_nat_mono hdX)
  rw [norm_mul]
  exact
    mul_le_mul hcoeff (primitive_prefix_Ioc_le hq χ hp _) (norm_nonneg _)
      (Real.log_natCast_nonneg X)

/-- A primitive character modulo `q > 1` has the stated Type I bound for every
evaluation endpoint with natural floor at most `X`. Add the three norm estimates. -/
public theorem typeI_prefix_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {y : ℝ} {X : ℕ} (hy : ⌊y⌋₊ ≤ X) (U V : ℕ) :
    ‖vaughanTypeIPrefix χ y U V‖ ≤
      (Real.log 4 + 4) * V +
        ((2 * U + U * V : ℕ) : ℝ) * (Real.log X * (Real.sqrt q * (1 + Real.log q))) := by
  unfold vaughanTypeIPrefix
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have ha := vaughan_initial_le χ y V
  have hb := primary_typeI_le hq χ hp hy U
  have hc := correcting_typeI_le hq χ hp hy U V
  refine (add_le_add (add_le_add ha hb) hc).trans_eq ?_
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Replacing an individual modulus by an upper bound increases the Type I estimate. -/
private theorem typeI_modulus_mono {q Q X U V : ℕ} (hqQ : q ≤ Q) :
    (Real.log 4 + 4) * V +
        ((2 * U + U * V : ℕ) : ℝ) * (Real.log X * (Real.sqrt q * (1 + Real.log q))) ≤
      (Real.log 4 + 4) * V +
        ((2 * U + U * V : ℕ) : ℝ) * (Real.log X * (Real.sqrt Q * (1 + Real.log Q))) := by
  have hs :=
    mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hqQ))
      (add_le_add (le_refl (1 : ℝ)) (log_nat_mono hqQ))
      (add_nonneg zero_le_one (Real.log_natCast_nonneg q)) (Real.sqrt_nonneg _)
  exact
    add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (Real.log_natCast_nonneg _))
        (Nat.cast_nonneg _))

/-- Sum the totient-normalized Type I contributions over moduli through `Q`.
Each primitive character may choose its own evaluation endpoint up to `X`. -/
public theorem typeI_mean_le {S : Finset ℕ} {Q X U V : ℕ} (hS : ∀ q ∈ S, 1 < q ∧ q ≤ Q)
    (y : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hy : ∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, ⌊y q χ⌋₊ ≤ X) :
    (∑ q ∈ S, (∑ χ ∈ primitiveCharacters q, ‖vaughanTypeIPrefix χ (y q χ) U V‖) / (q.totient : ℝ)) ≤
      (Q : ℝ) *
        ((Real.log 4 + 4) * V +
          ((2 * U + U * V : ℕ) : ℝ) * (Real.log X * (Real.sqrt Q * (1 + Real.log Q)))) := by
  classical
  let B :=
    (Real.log 4 + 4) * (V : ℝ) +
      ((2 * U + U * V : ℕ) : ℝ) * (Real.log X * (Real.sqrt Q * (1 + Real.log Q)))
  have hB : 0 ≤ B :=
    add_nonneg
      (mul_nonneg (add_nonneg (Real.log_nonneg (by norm_num only)) (by norm_num only))
        (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Real.log_natCast_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))))
  have hs : S ⊆ Finset.Ioc 0 Q := fun q hq ↦
    Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one.trans (hS q hq).1, (hS q hq).2⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  calc
    _ ≤ ∑ q ∈ S, B := by
      apply Finset.sum_le_sum
      intro q hq
      have hq₀ : 0 < q := Nat.zero_lt_one.trans (hS q hq).1
      let _ : NeZero q := ⟨hq₀.ne'⟩
      have hφ := Nat.cast_pos (α := ℝ).mpr (Nat.totient_pos.mpr hq₀)
      have hpCard : (primitiveCharacters q).card ≤ q.totient := by
        rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q,
          Nat.card_eq_fintype_card]
        exact Finset.card_le_univ _
      apply (div_le_iff₀ hφ).mpr
      calc
        _ ≤ ∑ χ ∈ primitiveCharacters q, B := by
          apply Finset.sum_le_sum
          intro χ hχ
          have hp := (Finset.mem_filter.mp hχ).2
          exact
            (typeI_prefix_le (hS q hq).1 χ hp (hy q hq χ hχ) U V).trans
              (typeI_modulus_mono (hS q hq).2)
        _ = ((primitiveCharacters q).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpCard) hB).trans_eq (mul_comm _ _)
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB

/-- At the power cutoffs for the Larsen application, the Type I estimate
saves a power of `X` and loses at most two logarithmic factors. -/
private theorem typeI_cutoff_le {Q X U V : ℕ} (hX : 1 ≤ X) (hQ : (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ))
    (hU : (U : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ)) (hV : (V : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ)) :
    (Q : ℝ) *
        ((Real.log 4 + 4) * V +
          ((2 * U + U * V : ℕ) : ℝ) * (Real.log X * (Real.sqrt Q * (1 + Real.log Q)))) ≤
      (Real.log 4 + 7) * (X : ℝ) ^ (14 / 15 : ℝ) * (1 + Real.log X) ^ 2 := by
  let x : ℝ := X
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hX
  have hx₀ := zero_le_one.trans hx
  have hlog₀ := Real.log_natCast_nonneg X
  have hQX : (Q : ℝ) ≤ x :=
    hQ.trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num only : (2 / 5 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one x))
  have hlogQ := log_nat_mono (Nat.cast_le.mp hQX)
  have hqS : Real.sqrt Q ≤ x ^ (1 / 5 : ℝ) := by
    have h := Real.sqrt_le_sqrt hQ
    rw [Real.sqrt_eq_rpow (x ^ (2 / 5 : ℝ)), ← Real.rpow_mul hx₀] at h
    exact
      h.trans_eq
        (by
          congr 1; norm_num only)
  have hsmall := Real.rpow_le_rpow_of_exponent_le hx (by norm_num only : (1 / 6 : ℝ) ≤ 1 / 3)
  have hUV : ((U * V : ℕ) : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul hU hV (Nat.cast_nonneg _) (Real.rpow_nonneg hx₀ _)).trans_eq ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
    congr 1
    norm_num only
  have hsum : ((2 * U + U * V : ℕ) : ℝ) ≤ 3 * x ^ (1 / 3 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_left (hU.trans hsmall) (by norm_num only : (0 : ℝ) ≤ 2)
    linarith only [h, hUV]
  have hQV : (Q : ℝ) * V ≤ x ^ (14 / 15 : ℝ) := by
    have h := mul_le_mul hQ (hV.trans hsmall) (Nat.cast_nonneg _) (Real.rpow_nonneg hx₀ _)
    rw [← Real.rpow_add (zero_lt_one.trans_le hx)] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num only))
  have hprod : (Q : ℝ) * ((2 * U + U * V : ℕ) : ℝ) * Real.sqrt Q ≤ 3 * x ^ (14 / 15 : ℝ) := by
    have h₁ := mul_le_mul hQ hsum (Nat.cast_nonneg _) (Real.rpow_nonneg hx₀ _)
    have h₂ :=
      mul_le_mul h₁ hqS (Real.sqrt_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hx₀ _)
          (mul_nonneg (by norm_num only) (Real.rpow_nonneg hx₀ _)))
    refine h₂.trans_eq ?_
    calc
      _ = 3 * ((x ^ (2 / 5 : ℝ) * x ^ (1 / 3 : ℝ)) * x ^ (1 / 5 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hx), ← Real.rpow_add (zero_lt_one.trans_le hx)]
        congr 2
        norm_num only
  have hl : Real.log X * (1 + Real.log Q) ≤ (1 + Real.log X) ^ 2 := by
    rw [pow_two]
    exact
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (add_le_add (le_refl _) hlogQ)
        (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) (add_nonneg zero_le_one hlog₀)
  have hlog₂ : 1 ≤ (1 + Real.log X) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right hlog₀)
  have hconst : 0 ≤ Real.log 4 + 4 :=
    add_nonneg (Real.log_nonneg (by norm_num only)) (by norm_num only)
  have hi :=
    mul_le_mul_of_nonneg_left
      (hQV.trans (le_mul_of_one_le_right (Real.rpow_nonneg hx₀ (14 / 15 : ℝ)) hlog₂)) hconst
  have hh :=
    mul_le_mul hprod hl (mul_nonneg hlog₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg Q)))
      (mul_nonneg (by norm_num only) (Real.rpow_nonneg hx₀ _))
  change _ ≤ (Real.log 4 + 7) * x ^ (14 / 15 : ℝ) * (1 + Real.log X) ^ 2
  linarith only [hi, hh]

/-- If the moduli are at most `X^(2/5)` and both Vaughan cutoffs are at most
`X^(1/6)`, the Type I mean is bounded by `(log 4 + 7) X^(14/15) (1 + log X)^2`. -/
public theorem typeI_mean_power {S : Finset ℕ} {Q X U V : ℕ} (hX : 1 ≤ X)
    (hQ : (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ)) (hU : (U : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ))
    (hV : (V : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ)) (hS : ∀ q ∈ S, 1 < q ∧ q ≤ Q)
    (y : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hy : ∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, ⌊y q χ⌋₊ ≤ X) :
    (∑ q ∈ S, (∑ χ ∈ primitiveCharacters q, ‖vaughanTypeIPrefix χ (y q χ) U V‖) / (q.totient : ℝ)) ≤
      (Real.log 4 + 7) * (X : ℝ) ^ (14 / 15 : ℝ) * (1 + Real.log X) ^ 2 :=
  (typeI_mean_le hS y hy).trans (typeI_cutoff_le hX hQ hU hV)

/-- The Type I power saving eventually absorbs its two logarithmic factors
and gives the displayed square-root logarithmic exponential saving. -/
private theorem typeI_eventually_exp (c : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (Real.log 4 + 7) * (X : ℝ) ^ (14 / 15 : ℝ) * (1 + Real.log X) ^ 2 ≤
        (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log X)) := by
  have hcast : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp hcast
  have hC : 0 ≤ Real.log 4 + 7 := add_nonneg (Real.log_nonneg (by norm_num only)) (by norm_num only)
  have hp :=
    hcast.eventually
      (Analysis.eventually_mul_one_add_log_pow_lt_rpow hC (by norm_num only : (0 : ℝ) < 1 / 30) 2)
  refine
    ((hp.and (hlog.eventually_ge_atTop (30 * c))).and (Filter.eventually_ge_atTop (1 : ℕ))).mono ?_
  intro X ⟨⟨hx, hu⟩, hX⟩
  let x : ℝ := X
  let u := Real.sqrt (Real.log x)
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr hX
  have hx₀ := zero_lt_one.trans_le hx₁
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  change 30 * c ≤ u at hu
  have hh := mul_le_mul_of_nonneg_right hu hu₀
  rw [← pow_two, show u ^ 2 = Real.log x from Real.sq_sqrt (Real.log_nonneg hx₁)] at hh
  calc
    _ = ((Real.log 4 + 7) * (1 + Real.log x) ^ 2) * x ^ (14 / 15 : ℝ) := by ring
    _ ≤ x ^ (1 / 30 : ℝ) * x ^ (14 / 15 : ℝ) :=
      mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hx₀.le _)
    _ ≤ x * Real.exp (-c * u) := by
      rw [← Real.rpow_add hx₀, Real.rpow_def_of_pos hx₀]
      calc
        _ ≤ Real.exp (Real.log x + -c * u) := Real.exp_le_exp.mpr (by linarith only [hh])
        _ = _ := by rw [Real.exp_add, Real.exp_log hx₀]

/-- At the Larsen power cutoffs and all sufficiently large `X`, the Type I
mean is at most `X exp(-c sqrt(log X))` for any fixed real `c`. -/
public theorem typeI_mean_exp (c : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ {S : Finset ℕ} {Q U V : ℕ},
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          (U : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) →
          (V : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) →
          (∀ q ∈ S, 1 < q ∧ q ≤ Q) →
          ∀ y : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
            (∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, ⌊y q χ⌋₊ ≤ X) →
              (∑ q ∈ S,
                  (∑ χ ∈ primitiveCharacters q, ‖vaughanTypeIPrefix χ (y q χ) U V‖) /
                    (q.totient : ℝ)) ≤
                (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log X)) := by
  refine ((typeI_eventually_exp c).and (Filter.eventually_ge_atTop (1 : ℕ))).mono ?_
  intro X ⟨h, hX⟩ S Q U V hQ hU hV hS y hy
  exact (typeI_mean_power hX hQ hU hV hS y hy).trans h

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
