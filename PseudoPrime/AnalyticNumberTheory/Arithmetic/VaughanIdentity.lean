/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import all PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevMobius
import PseudoPrime.AnalyticNumberTheory.Arithmetic.GrahamSieveWeights

/-! # Vaughan's identity for finite character sums -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Keep the values of an arithmetic function on `n ≤ U` and set its other values to zero. -/
@[expose]
public def restrictLE {R : Type*} [Zero R] (U : ℕ) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by
    rw [ite_eq_left (Nat.zero_le _), ArithmeticFunction.map_zero]⟩

/-- The Type I correction convolves Möbius through `U` with Mangoldt through `V`. -/
@[expose]
public noncomputable def vaughanTypeI (U V : ℕ) : ArithmeticFunction ℝ :=
  restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
    restrictLE V ArithmeticFunction.vonMangoldt

/-- The Type II Möbius coefficient subtracts the truncated divisor sum from the convolution unit. -/
@[expose]
public noncomputable def vaughanTypeII (U : ℕ) : ArithmeticFunction ℝ :=
  1 - restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.zeta

/-- Vaughan's identity in the Dirichlet convolution ring.
Expand the truncations and use `Λ * ζ = log`. -/
public theorem vaughan_identity (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      restrictLE V ArithmeticFunction.vonMangoldt +
            restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              ArithmeticFunction.log -
          vaughanTypeI U V * ArithmeticFunction.zeta +
        (ArithmeticFunction.vonMangoldt - restrictLE V ArithmeticFunction.vonMangoldt) *
          vaughanTypeII U := by
  rw [vaughanTypeI, vaughanTypeII, ← ArithmeticFunction.vonMangoldt_mul_zeta]
  ring

/-- Evaluate the restriction at a natural argument. -/
private theorem restrictLE_apply {R : Type*} [Zero R] {U : ℕ} {f : ArithmeticFunction R} {n : ℕ} :
    restrictLE U f n = if n ≤ U then f n else 0 :=
  rfl

/-- The first factor of a divisor pair is at most its product. -/
private theorem pair_left_le {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ n.divisorsAntidiagonal) : p.1 ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hp).2)
    ⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩

/-- The Type I correction vanishes above the product of the two cutoffs. -/
public theorem vaughan_typeI_eq_zero {U V n : ℕ} (h : U * V < n) : vaughanTypeI U V n = 0 := by
  rw [vaughanTypeI, ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases hu : p.1 ≤ U
  · have hv : ¬p.2 ≤ V := fun hv ↦
      (not_le_of_gt h) ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ Nat.mul_le_mul hu hv)
    rw [restrictLE_apply (U := V), ite_eq_right hv, mul_zero]
  · rw [restrictLE_apply, ite_eq_right hu, zero_mul]

/-- At or below `U`, the truncated Möbius sum includes every divisor
and equals the convolution unit. -/
public theorem vaughan_typeII_eq_zero {U n : ℕ} (h : n ≤ U) : vaughanTypeII U n = 0 := by
  have hm :
    (restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
        n =
      (1 : ArithmeticFunction ℝ) n := by
    rw [← ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply]
    exact
      Finset.sum_congr rfl fun p hp ↦ by
        rw [restrictLE_apply, ite_eq_left ((pair_left_le hp).trans h)]
  rw [vaughanTypeII, sub_apply, hm, sub_self]

/-- Sum a real arithmetic function twisted by a complex character on positive integers up to `x`. -/
@[expose]
public noncomputable def arithmeticCharacterSum {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q)
    (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (f n : ℂ) * χ n

/-- Expand a twisted convolution over the integer hyperbola by multiplicativity of the character. -/
public theorem character_sum_convolution {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℝ) :
    arithmeticCharacterSum x χ (f * g) =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
        ((f d : ℂ) * χ d) * ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / d), (g m : ℂ) * χ m := by
  have hχ (d m : ℕ) : χ (d * m : ℕ) = χ d * χ m := by rw [Nat.cast_mul, map_mul]
  unfold arithmeticCharacterSum
  simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  have h :
    (∑ t ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ p ∈ t.divisorsAntidiagonal, ((f p.1 : ℂ) * (g p.2 : ℂ)) * χ t) =
      ∑ t ∈ Finset.Ioc 0 ⌊x⌋₊,
        ∑ p ∈ t.divisorsAntidiagonal, ((f p.1 : ℂ) * χ p.1) * ((g p.2 : ℂ) * χ p.2) := by
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro p hp
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, hχ]
    ring
  rw [h, sum_over_products ⌊x⌋₊ (fun d m ↦ ((f d : ℂ) * χ d) * ((g m : ℂ) * χ m))]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm

/-- The twisted prefix distributes over sums. -/
private theorem arithmeticCharacterSum_add {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℝ) :
    arithmeticCharacterSum x χ (f + g) =
      arithmeticCharacterSum x χ f + arithmeticCharacterSum x χ g := by
  simp only [arithmeticCharacterSum, add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

/-- The twisted prefix distributes over differences. -/
private theorem arithmeticCharacterSum_sub {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℝ) :
    arithmeticCharacterSum x χ (f - g) =
      arithmeticCharacterSum x χ f - arithmeticCharacterSum x χ g := by
  simp only [arithmeticCharacterSum, sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

/-- Apply the convolution identity to the twisted sum before using support
to restrict its ranges. -/
private theorem character_mangoldt_vaughan_full {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q)
    (U V : ℕ) :
    characterMangoldtSum x χ =
      arithmeticCharacterSum x χ (restrictLE V ArithmeticFunction.vonMangoldt) +
            (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
              ((restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℂ) * χ d) *
                ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / d), (Real.log m : ℂ) * χ m) -
          (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
            ((vaughanTypeI U V d : ℂ) * χ d) *
              ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / d), ((ArithmeticFunction.zeta m : ℝ) : ℂ) * χ m) +
        ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
          (((ArithmeticFunction.vonMangoldt - restrictLE V ArithmeticFunction.vonMangoldt) d : ℂ) *
              χ d) *
            ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / d), (vaughanTypeII U m : ℂ) * χ m := by
  change arithmeticCharacterSum x χ ArithmeticFunction.vonMangoldt = _
  conv_lhs => rw [vaughan_identity U V]
  simp only [arithmeticCharacterSum_add, arithmeticCharacterSum_sub, character_sum_convolution,
    ArithmeticFunction.log_apply, ArithmeticFunction.natCoe_apply, Complex.ofReal_natCast]

/-- Each truncated real Möbius coefficient has absolute value at most one. -/
private theorem abs_restrict_moebius_le_one (U n : ℕ) :
    |restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n| ≤ 1 := by
  by_cases h : n ≤ U
  · rw [restrictLE_apply, ite_eq_left h, ArithmeticFunction.intCoe_apply, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  · rw [restrictLE_apply, ite_eq_right h, abs_zero]
    exact zero_le_one

/-- Each truncated Mangoldt coefficient is nonnegative and at most the original value. -/
private theorem restrict_mangoldt_bounds (V n : ℕ) :
    0 ≤ restrictLE V ArithmeticFunction.vonMangoldt n ∧
      restrictLE V ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases h : n ≤ V
  · rw [restrictLE_apply, ite_eq_left h]
    exact ⟨ArithmeticFunction.vonMangoldt_nonneg, le_rfl⟩
  · rw [restrictLE_apply, ite_eq_right h]
    exact ⟨le_rfl, ArithmeticFunction.vonMangoldt_nonneg⟩

/-- Drop the Möbius signs and remove the two truncations to bound the correction by `log n`. -/
public theorem abs_vaughan_typeI_le_log (U V n : ℕ) : |vaughanTypeI U V n| ≤ Real.log n := by
  rw [vaughanTypeI, ArithmeticFunction.mul_apply, ← ArithmeticFunction.log_apply, ←
    ArithmeticFunction.zeta_mul_vonMangoldt, ArithmeticFunction.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  have hz : ArithmeticFunction.zeta p.1 = 1 :=
    ArithmeticFunction.zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
  rw [ArithmeticFunction.natCoe_apply, hz, Nat.cast_one, one_mul, abs_mul,
    abs_of_nonneg (restrict_mangoldt_bounds V p.2).1]
  exact
    (mul_le_of_le_one_left (restrict_mangoldt_bounds V p.2).1
          (abs_restrict_moebius_le_one U p.1)).trans
      (restrict_mangoldt_bounds V p.2).2

/-- For `U ≥ 1`, count divisors of `n` through `U` to bound the Type II Möbius coefficient. -/
private theorem abs_vaughan_typeII_le_count {U : ℕ} (hU : 1 ≤ U) (n : ℕ) :
    |vaughanTypeII U n| ≤ (((Finset.Icc 1 U).filter (fun d ↦ d ∣ n)).card : ℝ) := by
  by_cases hn : n ≤ U
  · rw [vaughan_typeII_eq_zero hn, abs_zero]
    exact Nat.cast_nonneg _
  have hne : n ≠ 1 := fun h ↦ hn (h ▸ hU)
  have hn₀ : n ≠ 0 := fun h ↦ hn (h ▸ Nat.zero_le U)
  rw [vaughanTypeII, sub_apply, ArithmeticFunction.one_apply_ne hne, zero_sub, abs_neg,
    ArithmeticFunction.coe_mul_zeta_apply]
  have hs : n.divisors.filter (fun d ↦ d ≤ U) = (Finset.Icc 1 U).filter (fun d ↦ d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    exact
      ⟨fun h ↦ ⟨⟨Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hn₀ h.1.1), h.2⟩, h.1.1⟩,
        fun h ↦ ⟨⟨h.2, hn₀⟩, h.1.2⟩⟩
  have hh :
    (∑ d ∈ n.divisors, restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) =
      ∑ d ∈ n.divisors.filter (fun d ↦ d ≤ U), (ArithmeticFunction.moebius d : ℝ) := by
    simp only [restrictLE_apply, Finset.sum_filter, ArithmeticFunction.intCoe_apply]
  rw [hh, hs]
  calc
    _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d ↦ d ∣ n), |(ArithmeticFunction.moebius d : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (Finset.Icc 1 U).filter (fun d ↦ d ∣ n), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Bound the prefix second moment of the Type II Möbius coefficient
by `X` times the cube of the harmonic sum through `U`. -/
public theorem vaughan_typeII_second_moment {U : ℕ} (hU : 1 ≤ U) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X, |vaughanTypeII U n| ^ 2) ≤
      (X : ℝ) * (∑ j ∈ Finset.Icc 1 U, 1 / (j : ℝ)) ^ 3 := by
  exact
    (Finset.sum_le_sum fun n _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (abs_vaughan_typeII_le_count hU n) 2).trans
      (short_divisor_count_square_le X U)

/-- Shorten the upper endpoint if the omitted summands vanish. -/
private theorem sum_Ioc_min_of_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A) (X U : ℕ)
    (hf : ∀ n, U < n → f n = 0) :
    (∑ n ∈ Finset.Ioc 0 X, f n) = ∑ n ∈ Finset.Ioc 0 (min U X), f n := by
  symm
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right (min_le_right _ _))
  intro n hn hnot
  apply hf
  exact
    lt_of_not_ge fun h ↦
      hnot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, le_min h (Finset.mem_Ioc.mp hn).2⟩)

/-- Raise the lower endpoint if the omitted summands vanish. -/
private theorem sum_Ioc_start_of_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A) (X V : ℕ)
    (hf : ∀ n, n ≤ V → f n = 0) : (∑ n ∈ Finset.Ioc 0 X, f n) = ∑ n ∈ Finset.Ioc V X, f n := by
  symm
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
  intro n hn hnot
  exact hf n (le_of_not_gt fun h ↦ hnot (Finset.mem_Ioc.mpr ⟨h, (Finset.mem_Ioc.mp hn).2⟩))

/-- Restrict the logarithmic Type I term to the support of the Möbius factor. -/
private theorem vaughan_primary_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (U X : ℕ) :
    (∑ d ∈ Finset.Ioc 0 X,
        (((restrictLE U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) d : ℂ) * χ d) *
          ∑ m ∈ Finset.Ioc 0 (X / d), (Real.log m : ℂ) * χ m) =
      ∑ d ∈ Finset.Ioc 0 (min U X),
        ((ArithmeticFunction.moebius d : ℂ) * χ d) *
          ∑ m ∈ Finset.Ioc 0 (X / d), (Real.log m : ℂ) * χ m := by
  rw [sum_Ioc_min_of_zero (U := U) (hf := fun d hd ↦ by
      simp only [restrictLE_apply, ite_eq_right (not_le_of_gt hd), Complex.ofReal_zero, zero_mul])]
  exact
    Finset.sum_congr rfl fun d hd ↦ by
      rw [restrictLE_apply, ite_eq_left ((Finset.mem_Ioc.mp hd).2.trans (min_le_left _ _)),
        ArithmeticFunction.intCoe_apply, Complex.ofReal_intCast]

/-- Restrict the Type I correction to `U * V` and simplify zeta on positive integers. -/
private theorem vaughan_correcting_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (U V X : ℕ) :
    (∑ d ∈ Finset.Ioc 0 X,
        ((vaughanTypeI U V d : ℂ) * χ d) *
          ∑ m ∈ Finset.Ioc 0 (X / d), ((ArithmeticFunction.zeta m : ℝ) : ℂ) * χ m) =
      ∑ d ∈ Finset.Ioc 0 (min (U * V) X),
        ((vaughanTypeI U V d : ℂ) * χ d) * ∑ m ∈ Finset.Ioc 0 (X / d), χ m := by
  rw [sum_Ioc_min_of_zero (U := U * V) (hf := fun d hd ↦ by
      simp only [vaughan_typeI_eq_zero hd, Complex.ofReal_zero, zero_mul])]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  exact
    Finset.sum_congr rfl fun m hm ↦ by
      rw [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Ioc.mp hm).1)]
      simp only [Nat.cast_one, Complex.ofReal_one, one_mul]

/-- Restrict the Type II term to `d > V` and `m > U` by the support of its coefficients. -/
private theorem vaughan_bilinear_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (U V X : ℕ) :
    (∑ d ∈ Finset.Ioc 0 X,
        (((ArithmeticFunction.vonMangoldt - restrictLE V ArithmeticFunction.vonMangoldt) d : ℂ) *
            χ d) *
          ∑ m ∈ Finset.Ioc 0 (X / d), (vaughanTypeII U m : ℂ) * χ m) =
      ∑ d ∈ Finset.Ioc V X,
        ((ArithmeticFunction.vonMangoldt d : ℂ) * χ d) *
          ∑ m ∈ Finset.Ioc U (X / d), (vaughanTypeII U m : ℂ) * χ m := by
  rw [sum_Ioc_start_of_zero (V := V) (hf := fun d hd ↦ by
      simp only [sub_apply, restrictLE_apply, ite_eq_left hd, sub_self, Complex.ofReal_zero,
        zero_mul])]
  apply Finset.sum_congr rfl
  intro d hd
  rw [sub_apply, restrictLE_apply, ite_eq_right (not_le_of_gt (Finset.mem_Ioc.mp hd).1), sub_zero]
  rw [sum_Ioc_start_of_zero (V := U) (hf := fun m hm ↦ by
      simp only [vaughan_typeII_eq_zero hm, Complex.ofReal_zero, zero_mul])]

/-- Decompose a twisted Mangoldt prefix into an initial term, two Type I sums,
and a Type II sum, with their cutoffs in the ranges. This applies at each scale in a maximal mean.
-/
public theorem character_mangoldt_vaughan {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) (U V : ℕ) :
    characterMangoldtSum x χ =
      arithmeticCharacterSum x χ (restrictLE V ArithmeticFunction.vonMangoldt) +
            (∑ d ∈ Finset.Ioc 0 (min U ⌊x⌋₊),
              ((ArithmeticFunction.moebius d : ℂ) * χ d) *
                ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / d), (Real.log m : ℂ) * χ m) -
          (∑ d ∈ Finset.Ioc 0 (min (U * V) ⌊x⌋₊),
            ((vaughanTypeI U V d : ℂ) * χ d) * ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / d), χ m) +
        ∑ d ∈ Finset.Ioc V ⌊x⌋₊,
          ((ArithmeticFunction.vonMangoldt d : ℂ) * χ d) *
            ∑ m ∈ Finset.Ioc U (⌊x⌋₊ / d), (vaughanTypeII U m : ℂ) * χ m := by
  rw [character_mangoldt_vaughan_full, vaughan_primary_sum, vaughan_correcting_sum,
    vaughan_bilinear_sum]

/-- The Type II Mangoldt coefficient has prefix second moment at most
`(log 4 + 4) X log X`, by bounding its square by `Λ(n) log X` and applying Chebyshev. -/
public theorem vaughan_mangoldt_tail_second_moment (V X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X,
        ((ArithmeticFunction.vonMangoldt - restrictLE V ArithmeticFunction.vonMangoldt) n) ^ 2) ≤
      (Real.log 4 + 4) * (X : ℝ) * Real.log X := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 X, ArithmeticFunction.vonMangoldt n * Real.log X := by
      apply Finset.sum_le_sum
      intro n hn
      let z := (ArithmeticFunction.vonMangoldt - restrictLE V ArithmeticFunction.vonMangoldt) n
      have hz : 0 ≤ z ∧ z ≤ ArithmeticFunction.vonMangoldt n := by
        dsimp only [z]
        rw [sub_apply]
        exact
          ⟨sub_nonneg.mpr (restrict_mangoldt_bounds V n).2,
            sub_le_self _ (restrict_mangoldt_bounds V n).1⟩
      have hb :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1)
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2))
      change z ^ 2 ≤ _
      rw [pow_two]
      exact mul_le_mul hz.2 (hz.2.trans hb) hz.1 ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi X * Real.log X := by
      rw [psi_eq_positive_sum, Nat.floor_natCast, Finset.sum_mul]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X))
        (Real.log_natCast_nonneg X)

end PseudoPrime.AnalyticNumberTheory.Arithmetic
