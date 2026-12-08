/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.VaughanIdentity
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.VaughanTypeII
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.VaughanTypeIIMaximal

/-! # Dyadic assembly of Vaughan's Type II term -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- Take the part of `S` with binary logarithm `i`. On positive inputs this is
the intersection with the half-open interval `[2^i, 2^(i+1))`. -/
@[expose]
public def dyadicPart (S : Finset ℕ) (i : ℕ) : Finset ℕ :=
  S.filter (fun n ↦ n.log2 = i)

/-- The left endpoint of the dyadic part is a lower bound for a positive member. -/
public theorem dyadic_lower {S : Finset ℕ} {i n : ℕ} (hn : n ∈ dyadicPart S i) (hp : 0 < n) :
    2 ^ i ≤ n := by
  rw [← (Finset.mem_filter.mp hn).2]
  exact Nat.log2_self_le hp.ne'

/-- Each member of the dyadic part is strictly below the right endpoint. -/
public theorem dyadic_upper {S : Finset ℕ} {i n : ℕ} (hn : n ∈ dyadicPart S i) :
    n < 2 ^ (i + 1) := by
  rw [← (Finset.mem_filter.mp hn).2]
  exact Nat.lt_log2_self

/-- Partition a finite sum into the nonempty fibers of the binary logarithm. -/
private theorem sum_dyadic {A : Type*} [AddCommMonoid A] (S : Finset ℕ) (f : ℕ → A) :
    ∑ n ∈ S, f n = ∑ i ∈ S.image Nat.log2, ∑ n ∈ dyadicPart S i, f n :=
  (Finset.sum_fiberwise_of_maps_to (fun _ hn ↦ Finset.mem_image_of_mem Nat.log2 hn) f).symm

/-- The dyadic index set for positive inputs at most `X` has at most `log₂ X + 1` members.
Every index belongs to the range ending at `log₂ X`. -/
public theorem dyadic_index_card_le (S : Finset ℕ) {X : ℕ} (hS : S ⊆ Finset.Icc 1 X) :
    (S.image Nat.log2).card ≤ X.log2 + 1 := by
  rw [← Finset.card_range (X.log2 + 1)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hp, hX⟩ := Finset.mem_Icc.mp (hS hn)
  exact Finset.mem_range.mpr ((Nat.log2_lt (Nat.ne_of_gt hp)).mpr (hX.trans_lt Nat.lt_log2_self))

/-- Sum two coefficient sequences over the rectangle `S × T`, retaining products at most `y`.
This form lets the cutoff vary with the character before applying the large sieve. -/
@[expose]
public noncomputable def truncRect (S T : Finset ℕ) (a c : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ T, (if m * n ≤ y then (1 : ℂ) else 0) * (a m * c n)

/-- Partition both supports of the truncated rectangle by binary logarithm. -/
private theorem trunc_rect_dyadic (S T : Finset ℕ) (a c : ℕ → ℂ) (y : ℕ) :
    truncRect S T a c y =
      ∑ i ∈ S.image Nat.log2,
        ∑ j ∈ T.image Nat.log2, truncRect (dyadicPart S i) (dyadicPart T j) a c y := by
  rw [truncRect, sum_dyadic S]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [sum_dyadic T]
  exact Finset.sum_comm

/-- A rectangle whose least possible product exceeds the common bound has zero contribution. -/
private theorem trunc_rect_zero {S T : Finset ℕ} {X i j y : ℕ} (hy : y ≤ X)
    (hS : S ⊆ Finset.Icc 1 X) (hT : T ⊆ Finset.Icc 1 X) (hij : X < 2 ^ i * 2 ^ j) (a c : ℕ → ℂ) :
    truncRect (dyadicPart S i) (dyadicPart T j) a c y = 0 := by
  unfold truncRect
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  have hm₀ : 0 < m := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hm).1)).1
  have hn₀ : 0 < n := (Finset.mem_Icc.mp (hT (Finset.mem_filter.mp hn).1)).1
  have hmn :=
    (hy.trans_lt hij).trans_le (Nat.mul_le_mul (dyadic_lower hm hm₀) (dyadic_lower hn hn₀))
  rw [ite_eq_right (not_le_of_gt hmn), zero_mul]

/-- The bound for one block of conductors and two dyadic coefficient supports.
At the lower corner above `X` the cost is zero. Otherwise the rectangular large sieve
uses the upper endpoints, and division by the lower conductor converts the weight. -/
@[expose]
public noncomputable def typeIIRectCost (D X : ℕ) (S T : Finset ℕ) (a c : ℕ → ℂ) (k i j : ℕ) : ℝ :=
  if 2 ^ i * 2 ^ j ≤ X then
    (2 + Real.log D) *
        Real.sqrt
          (((2 * ((2 ^ (i + 1) : ℕ) : ℝ) + 3 * ((2 ^ (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ)) *
              ∑ m ∈ dyadicPart S i, ‖a m‖ ^ 2) *
            ((2 * ((2 ^ (j + 1) : ℕ) : ℝ) + 3 * ((2 ^ (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ)) *
              ∑ n ∈ dyadicPart T j, ‖c n‖ ^ 2)) /
      ((2 ^ k : ℕ) : ℝ)
  else 0

/-- Convert the weighted large sieve estimate to totient normalization on one block.
A rectangle above the product cutoff vanishes for every character in the block. -/
private theorem normalized_block_le {D X : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D)
    (Q S T : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) (hS : S ⊆ Finset.Icc 1 X) (hT : T ⊆ Finset.Icc 1 X)
    (a c : ℕ → ℂ) (y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hy : ∀ q ∈ Q, ∀ χ ∈ primitiveCharacters q, 0 < y q χ ∧ y q χ ≤ X) (k i j : ℕ) :
    (∑ q ∈ dyadicPart Q k,
        (∑ χ ∈ primitiveCharacters q,
            ‖truncRect (dyadicPart S i) (dyadicPart T j) (fun m ↦ a m * χ m) (fun n ↦ c n * χ n)
                (y q χ)‖) /
          (q.totient : ℝ)) ≤
      typeIIRectCost D X S T a c k i j := by
  let P (q : ℕ) :=
    ∑ χ ∈ primitiveCharacters q,
      ‖truncRect (dyadicPart S i) (dyadicPart T j) (fun m ↦ a m * χ m) (fun n ↦ c n * χ n) (y q χ)‖
  change (∑ q ∈ dyadicPart Q k, P q / (q.totient : ℝ)) ≤ _
  by_cases h : (2 : ℕ) ^ i * 2 ^ j ≤ X
  · rw [typeIIRectCost, ite_eq_left h]
    refine
      le_trans ?_
        (div_le_div_of_nonneg_right
          (maximal_rect_mean hD (Nat.pow_pos (by decide)) (dyadicPart Q k)
            (fun q hq ↦ hQ q (Finset.mem_filter.mp hq).1) (fun _ hq ↦ (dyadic_upper hq).le)
            (dyadicPart S i) (dyadicPart T j) (fun _ hm ↦ hS (Finset.mem_filter.mp hm).1)
            (fun _ hn ↦ hT (Finset.mem_filter.mp hn).1)
            (fun _ hm ↦ Finset.mem_range.mpr (dyadic_upper hm))
            (fun _ hn ↦ Finset.mem_range.mpr (dyadic_upper hn)) a c y
            (fun q hq ↦ hy q (Finset.mem_filter.mp hq).1))
          (Nat.cast_nonneg _))
    change _ ≤ (∑ q ∈ dyadicPart Q k, (q : ℝ) / q.totient * P q) / ((2 ^ k : ℕ) : ℝ)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq₀ : 0 < q := (hQ q (Finset.mem_filter.mp hq).1).pos
    have hqℝ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
    have hP : 0 ≤ (q : ℝ) / q.totient * P q :=
      mul_nonneg (div_nonneg hqℝ.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have he : ((q : ℝ) / q.totient * P q) / q = P q / q.totient := by
      simp only [div_eq_mul_inv]
      calc
        _ = ((q : ℝ) * (q : ℝ)⁻¹) * (P q * (q.totient : ℝ)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hqℝ.ne', one_mul]
    rw [← he]
    exact
      div_le_div_of_nonneg_left hP (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
        (Nat.cast_le.mpr (dyadic_lower hq hq₀))
  · rw [typeIIRectCost, ite_eq_right h]
    refine (Finset.sum_eq_zero fun q hq ↦ ?_).le
    have hp : P q = 0 :=
      Finset.sum_eq_zero fun χ hχ ↦ by
        rw [trunc_rect_zero (hy q (Finset.mem_filter.mp hq).1 χ hχ).2 hS hT (lt_of_not_ge h),
          norm_zero]
    rw [hp, zero_div]

/-- Bound the totient-normalized maximal bilinear mean by the sum of explicit block costs.
Partition the two supports inside each character sum and apply the triangle inequality.
Partition the conductors before using the rectangular bound, keeping only occupied indices. -/
public theorem maximal_dyadic_mean {D X : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D)
    (Q S T : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) (hS : S ⊆ Finset.Icc 1 X) (hT : T ⊆ Finset.Icc 1 X)
    (a c : ℕ → ℂ) (y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hy : ∀ q ∈ Q, ∀ χ ∈ primitiveCharacters q, 0 < y q χ ∧ y q χ ≤ X) :
    (∑ q ∈ Q,
        (∑ χ ∈ primitiveCharacters q,
            ‖truncRect S T (fun m ↦ a m * χ m) (fun n ↦ c n * χ n) (y q χ)‖) /
          (q.totient : ℝ)) ≤
      ∑ k ∈ Q.image Nat.log2,
        ∑ i ∈ S.image Nat.log2, ∑ j ∈ T.image Nat.log2, typeIIRectCost D X S T a c k i j := by
  let I := S.image Nat.log2
  let J := T.image Nat.log2
  let P (i j q : ℕ) :=
    ∑ χ ∈ primitiveCharacters q,
      ‖truncRect (dyadicPart S i) (dyadicPart T j) (fun m ↦ a m * χ m) (fun n ↦ c n * χ n) (y q χ)‖
  have hsep (q : ℕ) :
    (∑ χ ∈ primitiveCharacters q, ‖truncRect S T (fun m ↦ a m * χ m) (fun n ↦ c n * χ n) (y q χ)‖) ≤
      ∑ i ∈ I, ∑ j ∈ J, P i j q := by
    calc
      _ ≤
          ∑ χ ∈ primitiveCharacters q,
            ∑ i ∈ I,
              ∑ j ∈ J,
                ‖truncRect (dyadicPart S i) (dyadicPart T j) (fun m ↦ a m * χ m) (fun n ↦ c n * χ n)
                    (y q χ)‖ :=
        by
        apply Finset.sum_le_sum
        intro χ _
        rw [trunc_rect_dyadic S T]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  calc
    _ ≤ ∑ q ∈ Q, (∑ i ∈ I, ∑ j ∈ J, P i j q) / (q.totient : ℝ) :=
      Finset.sum_le_sum fun q _ ↦ div_le_div_of_nonneg_right (hsep q) (Nat.cast_nonneg _)
    _ = ∑ k ∈ Q.image Nat.log2, ∑ i ∈ I, ∑ j ∈ J, ∑ q ∈ dyadicPart Q k, P i j q / (q.totient : ℝ) :=
      by
      rw [sum_dyadic Q]
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [Finset.sum_div]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ _ := by
      exact
        Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ normalized_block_le hD Q S T hQ hS hT a c y hy k i j

/-- On the positive outer support, the retained inner indices satisfy `n ≤ y / m`. -/
private theorem filtered_hyperbola {U X y m : ℕ} (hy : y ≤ X) (hm : 0 < m) :
    (Finset.Ioc U X).filter (fun n ↦ m * n ≤ y) = Finset.Ioc U (y / m) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, mul_comm m n, ← Nat.le_div_iff_mul_le hm]
  have h := (Nat.div_le_self y m).trans hy
  exact ⟨fun hn ↦ ⟨hn.1.1, hn.2⟩, fun hn ↦ ⟨⟨hn.1, hn.2.trans h⟩, hn.2⟩⟩

/-- Rewrite the truncated rectangle as Vaughan's hyperbola sum when `y ≤ X`.
Above `y` the inner interval is empty. -/
private theorem trunc_rect_hyperbola {U V X y : ℕ} (hy : y ≤ X) (a c : ℕ → ℂ) :
    truncRect (Finset.Ioc V X) (Finset.Ioc U X) a c y =
      ∑ m ∈ Finset.Ioc V y, a m * ∑ n ∈ Finset.Ioc U (y / m), c n := by
  calc
    _ = ∑ m ∈ Finset.Ioc V X, a m * ∑ n ∈ (Finset.Ioc U X).filter (fun n ↦ m * n ≤ y), c n := by
      simp only [truncRect, Finset.sum_filter, Finset.mul_sum, ite_mul, mul_ite, one_mul, zero_mul,
        mul_zero]
    _ = ∑ m ∈ Finset.Ioc V X, a m * ∑ n ∈ Finset.Ioc U (y / m), c n := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [filtered_hyperbola hy (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hm).1)]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right hy)
      intro m hm hmy
      have hm' : y < m :=
        lt_of_not_ge fun h ↦ hmy (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1, h⟩)
      rw [Nat.div_eq_of_lt hm', Finset.Ioc_eq_empty (not_lt_of_ge (Nat.zero_le U)),
        Finset.sum_empty, mul_zero]

/-- Bound the full Type II term in Vaughan's identity by the sum of dyadic costs.
Each primitive character can have a different positive endpoint at most `X`.
The hyperbola identity supplies the exact rectangle input to the maximal estimate. -/
public theorem vaughanII_mean_dyadic {D X U V : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) (y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hy : ∀ q ∈ Q, ∀ χ ∈ primitiveCharacters q, 0 < y q χ ∧ y q χ ≤ X) :
    (∑ q ∈ Q,
        (∑ χ ∈ primitiveCharacters q,
            ‖∑ d ∈ Finset.Ioc V (y q χ),
                ((ArithmeticFunction.vonMangoldt d : ℂ) * χ d) *
                  ∑ m ∈ Finset.Ioc U (y q χ / d), (Arithmetic.vaughanTypeII U m : ℂ) * χ m‖) /
          (q.totient : ℝ)) ≤
      ∑ k ∈ Q.image Nat.log2,
        ∑ i ∈ (Finset.Ioc V X).image Nat.log2,
          ∑ j ∈ (Finset.Ioc U X).image Nat.log2,
            typeIIRectCost D X (Finset.Ioc V X) (Finset.Ioc U X)
              (fun d ↦ (ArithmeticFunction.vonMangoldt d : ℂ))
              (fun m ↦ (Arithmetic.vaughanTypeII U m : ℂ)) k i j := by
  have h (C : ℕ) : Finset.Ioc C X ⊆ Finset.Icc 1 X := fun n hn ↦
    Finset.mem_Icc.mpr ⟨(Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1), (Finset.mem_Ioc.mp hn).2⟩
  refine le_trans (le_of_eq ?_) (maximal_dyadic_mean hD Q _ _ hQ (h V) (h U) _ _ y hy)
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [trunc_rect_hyperbola (hy q hq χ hχ).2]

/-- A dyadic part of a positive support lies within the prefix ending at its upper endpoint. -/
private theorem dyadic_pos_prefix {C X i : ℕ} :
    dyadicPart (Finset.Ioc C X) i ⊆ Finset.Ioc 0 (2 ^ (i + 1)) := by
  intro n hn
  exact
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.pos, (dyadic_upper hn).le⟩

/-- Bound a Type II block cost explicitly using the Mangoldt and Möbius coefficient moments.
The Mangoldt coefficient agrees with its tail on the outer support. The inner moment uses
the harmonic bound through `U`, so it applies whenever `U ≥ 1`. -/
public theorem vaughanII_cost_le {D X U V : ℕ} [NeZero D] (hU : 1 ≤ U) (k i j : ℕ) :
    let M : ℕ := 2 ^ (i + 1)
    let N : ℕ := 2 ^ (j + 1)
    let R : ℕ := 2 ^ (k + 1)
    typeIIRectCost D X (Finset.Ioc V X) (Finset.Ioc U X)
        (fun d ↦ (ArithmeticFunction.vonMangoldt d : ℂ))
        (fun m ↦ (Arithmetic.vaughanTypeII U m : ℂ)) k i j ≤
      (2 + Real.log D) *
          Real.sqrt
            (((2 * (M : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ((Real.log 4 + 4) * M * Real.log M)) *
              ((2 * (N : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ((N : ℝ) * (1 + Real.log U) ^ 3))) /
        (2 ^ k : ℝ) := by
  intro M N R
  have hM :
    (∑ d ∈ dyadicPart (Finset.Ioc V X) i, ‖(ArithmeticFunction.vonMangoldt d : ℂ)‖ ^ 2) ≤
      (Real.log 4 + 4) * M * Real.log M := by
    refine
      le_trans (le_of_eq ?_)
        (le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg (dyadic_pos_prefix (C := V) (X := X) (i := i))
            (fun _ _ _ ↦ sq_nonneg _))
          (Arithmetic.vaughan_mangoldt_tail_second_moment V M))
    apply Finset.sum_congr rfl
    intro d hd
    have hdV := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
    change
      ‖(ArithmeticFunction.vonMangoldt d : ℂ)‖ ^ 2 =
        (ArithmeticFunction.vonMangoldt d -
            (if d ≤ V then ArithmeticFunction.vonMangoldt d else 0)) ^
          2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ite_eq_right (not_le_of_gt hdV), sub_zero]
  have hN :
    (∑ m ∈ dyadicPart (Finset.Ioc U X) j, ‖(Arithmetic.vaughanTypeII U m : ℂ)‖ ^ 2) ≤
      (N : ℝ) * (1 + Real.log U) ^ 3 := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    refine
      ((Finset.sum_le_sum_of_subset_of_nonneg dyadic_pos_prefix (fun _ _ _ ↦ sq_nonneg _)).trans
            (Arithmetic.vaughan_typeII_second_moment hU N)).trans
        ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hh : (∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / l) ≤ 1 + Real.log U := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
        harmonic_le_one_add_log U
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _)) hh 3
  have hpow : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hpow]
  by_cases h : 2 ^ i * 2 ^ j ≤ X
  · rw [typeIIRectCost, ite_eq_left h]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (by norm_num only) (Real.log_natCast_nonneg _))
    apply Real.sqrt_le_sqrt
    have hL (P : ℕ) : 0 ≤ 2 * (P : ℝ) + 3 * ((R * R : ℕ) : ℝ) :=
      add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
    exact
      mul_le_mul (mul_le_mul_of_nonneg_left hM (hL M)) (mul_le_mul_of_nonneg_left hN (hL N))
        (mul_nonneg (hL N) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (hL M) (hM.trans' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  · rw [typeIIRectCost, ite_eq_right h]
    exact
      div_nonneg
        (mul_nonneg (add_nonneg (by norm_num only) (Real.log_natCast_nonneg _))
          (Real.sqrt_nonneg _))
        (Nat.cast_nonneg _)

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
