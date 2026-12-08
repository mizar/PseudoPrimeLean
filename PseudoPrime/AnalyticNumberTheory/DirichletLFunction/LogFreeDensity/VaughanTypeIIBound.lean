/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.VaughanTypeIIDyadic

/-! # Quantitative bounds on Vaughan's Type II mean -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- Expand the square of the large sieve factor and bound its three terms by
the square of the sum of their separate upper bounds. -/
private theorem rect_sqrt_le {M N R : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 ≤ R) :
    Real.sqrt ((2 * M + 3 * R ^ 2) * M * ((2 * N + 3 * R ^ 2) * N)) ≤
      2 * (M * N) + 3 * R * Real.sqrt (M * N * (M + N)) + 3 * R ^ 2 * Real.sqrt (M * N) := by
  let a := 2 * (M * N)
  let b := 3 * R * Real.sqrt (M * N * (M + N))
  let c := 3 * R ^ 2 * Real.sqrt (M * N)
  have ha : 0 ≤ a := mul_nonneg (by norm_num only) (mul_nonneg hM hN)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num only) hR) (Real.sqrt_nonneg _)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg R)) (Real.sqrt_nonneg _)
  have h := mul_nonneg (mul_nonneg (sq_nonneg R) (mul_nonneg hM hN)) (add_nonneg hM hN)
  apply Real.sqrt_le_iff.mpr ⟨add_nonneg (add_nonneg ha hb) hc, ?_⟩
  have he : b ^ 2 = 9 * R ^ 2 * (M * N * (M + N)) := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hM hN) (add_nonneg hM hN))]
    ring
  have hf : c ^ 2 = 9 * R ^ 4 * (M * N) := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM hN)]
    ring
  have hg : (2 * M + 3 * R ^ 2) * M * ((2 * N + 3 * R ^ 2) * N) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [he, hf]
    dsimp only [a]
    nlinarith only [h]
  exact hg.trans (by nlinarith only [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc])

/-- Bound the normalized large sieve factor for a contributing rectangle.
The product constraint bounds `M * N`, the lower supports bound `M + N`, and
the conductor range bounds `R` and its reciprocal. -/
private theorem rect_quot_le {X M N R P Q W : ℝ} (hX : 0 ≤ X) (hP : 0 < P) (hPR : P ≤ R)
    (hRQ : R ≤ 2 * Q) (hW : 0 < W) (hWM : W ≤ M) (hWN : W ≤ N) (hMN : M * N ≤ 4 * X) :
    Real.sqrt ((2 * M + 3 * R ^ 2) * M * ((2 * N + 3 * R ^ 2) * N)) / (R / 2) ≤
      16 * X / P + 36 * X / Real.sqrt W + 24 * Q * Real.sqrt X := by
  have hR := hP.trans_le hPR
  have hM := hW.le.trans hWM
  have hN := hW.le.trans hWN
  have hR₂ : 0 < R / 2 := div_pos hR (by norm_num only)
  have hh : M + N ≤ 8 * X / W := by
    apply (le_div_iff₀ hW).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hWM hN, mul_le_mul_of_nonneg_right hWN hM, hMN]
  have hcross : M * N * (M + N) ≤ (6 * X) ^ 2 / W := by
    have hprod := mul_le_mul hMN hh (add_nonneg hM hN) (mul_nonneg (by norm_num only) hX)
    apply (le_div_iff₀ hW).mpr
    rw [mul_comm _ (8 * X / W), div_mul_eq_mul_div] at hprod
    nlinarith only [(le_div_iff₀ hW).mp hprod, sq_nonneg X]
  have hs : Real.sqrt (M * N * (M + N)) ≤ 6 * X / Real.sqrt W := by
    apply (Real.sqrt_le_sqrt hcross).trans_eq
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num only) hX)]
  have ht : Real.sqrt (M * N) ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_sqrt hMN).trans_eq
    have hfour : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)]
    rw [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 4), hfour]
  refine (div_le_div_of_nonneg_right (rect_sqrt_le hM hN hR.le) hR₂.le).trans ?_
  calc
    _ = 4 * (M * N) / R + 6 * Real.sqrt (M * N * (M + N)) + 6 * R * Real.sqrt (M * N) := by
      apply (div_eq_iff hR₂.ne').mpr
      have hcancel : (4 * (M * N) / R) * (R / 2) = 2 * (M * N) := by
        rw [← mul_div_assoc, div_mul_cancel₀ _ hR.ne']
        ring
      rw [add_mul, add_mul, hcancel]
      ring
    _ ≤ _ := by
      have h₁ : 4 * (M * N) / R ≤ 16 * X / P := by
        refine
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMN (by norm_num only))
                hR.le).trans
            ?_
        rw [show (4 : ℝ) * (4 * X) = 16 * X by ring]
        exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) hX) hP hPR
      have h₂ := mul_le_mul_of_nonneg_left hs (by norm_num only : (0 : ℝ) ≤ 6)
      have h₃ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRQ (by norm_num only : (0 : ℝ) ≤ 6)) ht
          (Real.sqrt_nonneg _)
          ((mul_nonneg (by norm_num only) hR.le).trans
            (mul_le_mul_of_nonneg_left hRQ (by norm_num only)))
      exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

/-- The common logarithmic factor in the Type II block bounds.
It combines the Fourier loss at modulus `D` and the two coefficient moment bounds
on the supports up to `X`. -/
@[expose]
public noncomputable def typeIILogLoss (D X : ℕ) : ℝ :=
  (2 + Real.log D) * Real.sqrt ((Real.log 4 + 4) * Real.log (2 * (X : ℝ)) * (1 + Real.log X) ^ 3)

/-- Move the logarithmic coefficient losses to the common endpoint `X` and
separate them from the polynomial factor of the rectangular estimate. -/
private theorem cost_product_le {X U M N R : ℕ} (hU : U ≤ X) (hM : (M : ℝ) ≤ 2 * (X : ℝ))
    (hM₀ : 0 < M) :
    ((2 * (M : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ((Real.log 4 + 4) * M * Real.log M)) *
        ((2 * (N : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ((N : ℝ) * (1 + Real.log U) ^ 3)) ≤
      ((2 * (M : ℝ) + 3 * (R : ℝ) ^ 2) * M * ((2 * (N : ℝ) + 3 * (R : ℝ) ^ 2) * N)) *
        ((Real.log 4 + 4) * Real.log (2 * (X : ℝ)) * (1 + Real.log X) ^ 3) := by
  have hm := Real.log_le_log (Nat.cast_pos.mpr hM₀) hM
  have hu := Real.log_natCast_nonneg U
  have hU' : (1 + Real.log (U : ℝ)) ^ 3 ≤ (1 + Real.log (X : ℝ)) ^ 3 := by
    by_cases hu₀ : U = 0
    · subst U
      simp only [Nat.cast_zero, Real.log_zero, add_zero, one_pow]
      exact one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg X))
    · exact
        pow_le_pow_left₀ (add_nonneg zero_le_one hu)
          (add_le_add_right
            (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu₀)) (Nat.cast_le.mpr hU)) _)
          3
  have hL : 0 ≤ Real.log 4 + 4 := add_nonneg (Real.log_nonneg (by norm_num only)) (by norm_num only)
  rw [Nat.cast_mul, pow_two]
  calc
    _ =
        ((2 * (M : ℝ) + 3 * ((R : ℝ) * R)) * M * ((2 * (N : ℝ) + 3 * ((R : ℝ) * R)) * N)) *
          ((Real.log 4 + 4) * Real.log M * (1 + Real.log U) ^ 3) :=
      by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      · exact
          mul_le_mul (mul_le_mul_of_nonneg_left hm hL) hU'
            (pow_nonneg (add_nonneg zero_le_one hu) _)
            (mul_nonneg hL ((Real.log_natCast_nonneg M).trans hm))
      · exact
          mul_nonneg
            (mul_nonneg
              (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
                (mul_nonneg (by norm_num only)
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
              (Nat.cast_nonneg _))
            (mul_nonneg
              (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
                (mul_nonneg (by norm_num only)
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
              (Nat.cast_nonneg _))

/-- Bound the cost uniformly on occupied blocks. For a contributing block the
product of the two upper endpoints is at most `4 * X`. The occupied blocks supply
the lower bounds on the conductor and on the two variables. -/
private theorem vaughanII_uniform_cost {D X U V P Q W : ℕ} [NeZero D] (hP : 0 < P) (hW : 0 < W)
    (hWU : W ≤ U) (hWV : W ≤ V) {S : Finset ℕ} (hS : ∀ q ∈ S, P ≤ q ∧ q ≤ Q) {k i j : ℕ}
    (hk : k ∈ S.image Nat.log2) (hi : i ∈ (Finset.Ioc V X).image Nat.log2)
    (hj : j ∈ (Finset.Ioc U X).image Nat.log2) :
    typeIIRectCost D X (Finset.Ioc V X) (Finset.Ioc U X)
        (fun d ↦ (ArithmeticFunction.vonMangoldt d : ℂ))
        (fun m ↦ (Arithmetic.vaughanTypeII U m : ℂ)) k i j ≤
      typeIILogLoss D X *
        (16 * (X : ℝ) / P + 36 * (X : ℝ) / Real.sqrt W + 24 * (Q : ℝ) * Real.sqrt X) := by
  obtain ⟨q, hq, hqk⟩ := Finset.mem_image.mp hk
  obtain ⟨m, hm, hmi⟩ := Finset.mem_image.mp hi
  obtain ⟨n, hn, hnj⟩ := Finset.mem_image.mp hj
  let M : ℕ := 2 ^ (i + 1)
  let N : ℕ := 2 ^ (j + 1)
  let R : ℕ := 2 ^ (k + 1)
  have hq₀ := hP.trans_le (hS q hq).1
  have hm₀ := (Finset.mem_Ioc.mp hm).1.pos
  have hqpart : q ∈ dyadicPart S k := Finset.mem_filter.mpr ⟨hq, hqk⟩
  have hmpart : m ∈ dyadicPart (Finset.Ioc V X) i := Finset.mem_filter.mpr ⟨hm, hmi⟩
  have hnpart : n ∈ dyadicPart (Finset.Ioc U X) j := Finset.mem_filter.mpr ⟨hn, hnj⟩
  have hPR : (P : ℝ) ≤ R := Nat.cast_le.mpr (((hS q hq).1.trans_lt (dyadic_upper hqpart)).le)
  have hRQ : (R : ℝ) ≤ 2 * (Q : ℝ) := by
    have h := Nat.mul_le_mul_left 2 ((dyadic_lower hqpart hq₀).trans (hS q hq).2)
    dsimp only [R]
    rw [pow_succ, mul_comm _ (2 : ℕ)]
    exact_mod_cast h
  have hMX : (M : ℝ) ≤ 2 * (X : ℝ) := by
    have h := Nat.mul_le_mul_left 2 ((dyadic_lower hmpart hm₀).trans (Finset.mem_Ioc.mp hm).2)
    dsimp only [M]
    rw [pow_succ, mul_comm _ (2 : ℕ)]
    exact_mod_cast h
  have hWM : (W : ℝ) ≤ M :=
    Nat.cast_le.mpr ((hWV.trans (Finset.mem_Ioc.mp hm).1.le).trans (dyadic_upper hmpart).le)
  have hWN : (W : ℝ) ≤ N :=
    Nat.cast_le.mpr ((hWU.trans (Finset.mem_Ioc.mp hn).1.le).trans (dyadic_upper hnpart).le)
  have hU : U ≤ X := (Finset.mem_Ioc.mp hn).1.le.trans (Finset.mem_Ioc.mp hn).2
  let L := (Real.log 4 + 4) * Real.log (2 * (X : ℝ)) * (1 + Real.log X) ^ 3
  have hD₀ : 0 ≤ 2 + Real.log D := add_nonneg (by norm_num only) (Real.log_natCast_nonneg _)
  have hK : 0 ≤ (2 + Real.log D) * Real.sqrt L := mul_nonneg hD₀ (Real.sqrt_nonneg _)
  by_cases hgate : 2 ^ i * 2 ^ j ≤ X
  · have hMN : (M : ℝ) * N ≤ 4 * X := by
      have hc : (((2 ^ i * 2 ^ j : ℕ) : ℝ)) ≤ X := Nat.cast_le.mpr hgate
      push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
      dsimp only [M, N]
      push_cast only [Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ, pow_succ]
      nlinarith only [hc]
    have hR : (R : ℝ) / 2 = (2 : ℝ) ^ k := by
      dsimp only [R]
      push_cast only [Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num only : (2 : ℝ) ≠ 0)]
    have hR₀ : 0 ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num only) _
    have hE :=
      Real.sqrt_le_sqrt (cost_product_le (R := R) (N := N) hU hMX (Nat.pow_pos (by decide)))
    refine (vaughanII_cost_le (D := D) (X := X) (V := V) (hW.trans_le hWU) k i j).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hD₀) hR₀).trans ?_
    let A := (2 * (M : ℝ) + 3 * (R : ℝ) ^ 2) * M * ((2 * (N : ℝ) + 3 * (R : ℝ) ^ 2) * N)
    change (2 + Real.log D) * Real.sqrt (A * L) / (2 : ℝ) ^ k ≤ _
    rw [← hR,
      Real.sqrt_mul' _
        (show 0 ≤ L from
          mul_nonneg
            (mul_nonneg (add_nonneg (Real.log_nonneg (by norm_num only)) (by norm_num only))
              (Real.log_nonneg
                (one_le_mul_of_one_le_of_one_le (by norm_num only)
                  (Nat.one_le_cast.mpr
                    ((Finset.mem_Ioc.mp hm).1.pos.trans_le (Finset.mem_Ioc.mp hm).2)))))
            (pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) _))]
    change _ ≤ (2 + Real.log D) * Real.sqrt L * _
    have he :
      (2 + Real.log D) * (Real.sqrt A * Real.sqrt L) / ((R : ℝ) / 2) =
        ((2 + Real.log D) * Real.sqrt L) * (Real.sqrt A / ((R : ℝ) / 2)) := by
      ring
    rw [he]
    exact
      mul_le_mul_of_nonneg_left
        (rect_quot_le (Nat.cast_nonneg _) (Nat.cast_pos.mpr hP) hPR hRQ (Nat.cast_pos.mpr hW) hWM
          hWN hMN)
        hK
  · rw [typeIIRectCost, ite_eq_right hgate]
    exact
      mul_nonneg hK
        (add_nonneg
          (add_nonneg
            (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))
          (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))

/-- Bound the full totient-normalized Type II mean up to the common endpoint `X`.
Each primitive character can have its own positive cutoff at most `X`. The
conductors lie in `[P,Q]` and the two variable cutoffs are at least `W > 0`.
Multiply the common block estimate by the three dyadic index counts. -/
public theorem vaughanII_mean_bound {D X U V P Q W : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D)
    (hP : 0 < P) (hW : 0 < W) (hWU : W ≤ U) (hWV : W ≤ V) (S : Finset ℕ)
    (hS : ∀ q ∈ S, 1 < q ∧ P ≤ q ∧ q ≤ Q) (y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hy : ∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, 0 < y q χ ∧ y q χ ≤ X) :
    (∑ q ∈ S,
        (∑ χ ∈ primitiveCharacters q,
            ‖∑ d ∈ Finset.Ioc V (y q χ),
                ((ArithmeticFunction.vonMangoldt d : ℂ) * χ d) *
                  ∑ m ∈ Finset.Ioc U (y q χ / d), (Arithmetic.vaughanTypeII U m : ℂ) * χ m‖) /
          (q.totient : ℝ)) ≤
      ((Q.log2 : ℝ) + 1) * ((X.log2 : ℝ) + 1) ^ 2 * typeIILogLoss D X *
        (16 * (X : ℝ) / P + 36 * (X : ℝ) / Real.sqrt W + 24 * (Q : ℝ) * Real.sqrt X) := by
  let K := S.image Nat.log2
  let I := (Finset.Ioc V X).image Nat.log2
  let J := (Finset.Ioc U X).image Nat.log2
  let B := 16 * (X : ℝ) / P + 36 * (X : ℝ) / Real.sqrt W + 24 * (Q : ℝ) * Real.sqrt X
  have hK : (K.card : ℝ) ≤ (Q.log2 : ℝ) + 1 := by
    exact_mod_cast
      dyadic_index_card_le S (fun q hq ↦ Finset.mem_Icc.mpr ⟨(hS q hq).1.le, (hS q hq).2.2⟩)
  have hI (u : ℕ) : (((Finset.Ioc u X).image Nat.log2).card : ℝ) ≤ (X.log2 : ℝ) + 1 := by
    exact_mod_cast
      dyadic_index_card_le (Finset.Ioc u X)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hm).1.pos, (Finset.mem_Ioc.mp hm).2⟩)
  have hL₀ : 0 ≤ typeIILogLoss D X :=
    mul_nonneg (add_nonneg (by norm_num only) (Real.log_natCast_nonneg _)) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B :=
    add_nonneg
      (add_nonneg
        (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  refine (vaughanII_mean_dyadic hD S (fun q hq ↦ (hS q hq).1) y hy).trans ?_
  calc
    _ ≤ ∑ k ∈ K, ∑ i ∈ I, ∑ j ∈ J, typeIILogLoss D X * B :=
      Finset.sum_le_sum fun _ hk ↦
        Finset.sum_le_sum fun _ hi ↦
          Finset.sum_le_sum fun _ hj ↦
            vaughanII_uniform_cost hP hW hWU hWV (fun q hq ↦ (hS q hq).2) hk hi hj
    _ = (K.card : ℝ) * ((I.card : ℝ) * J.card) * (typeIILogLoss D X * B) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hX₀ : 0 ≤ (X.log2 : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
      have hIJ := mul_le_mul (hI V) (hI U) (Nat.cast_nonneg _) hX₀
      have hKIJ :=
        mul_le_mul hK hIJ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      exact (mul_le_mul_of_nonneg_right hKIJ (mul_nonneg hL₀ hB)).trans_eq (by ring)

/-- At the Larsen power cutoffs bound the variable and upper conductor terms
by a multiple of `X^(11/12)`, keeping the reciprocal lower conductor term explicit. -/
private theorem typeII_shape_power {x P Q W : ℝ} (hx : 1 ≤ x) (hW : 0 < W)
    (hWX : x ^ (1 / 6 : ℝ) / 2 ≤ W) (hQX : Q ≤ x ^ (2 / 5 : ℝ)) :
    16 * x / P + 36 * x / Real.sqrt W + 24 * Q * Real.sqrt x ≤
      16 * x / P + 96 * x ^ (11 / 12 : ℝ) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hs : x ^ (1 / 12 : ℝ) / 2 ≤ Real.sqrt W := by
    have h₁ := Real.sqrt_le_sqrt hWX
    rw [Real.sqrt_div (Real.rpow_nonneg hx₀.le _), Real.sqrt_eq_rpow (x ^ (1 / 6 : ℝ)), ←
      Real.rpow_mul hx₀.le, show (1 / 6 : ℝ) * (1 / 2) = 1 / 12 by norm_num only] at h₁
    have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩
    exact
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hx₀.le _) (Real.sqrt_pos.2 (by norm_num only))
            h₂).trans
        h₁
  have hmid : 36 * x / Real.sqrt W ≤ 72 * x ^ (11 / 12 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hW)).mpr
    refine
      le_trans ?_
        (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num only) (Real.rpow_nonneg hx₀.le _)))
    rw [← mul_div_assoc, mul_assoc (72 : ℝ), ← Real.rpow_add hx₀,
      show (11 / 12 : ℝ) + 1 / 12 = 1 by norm_num only, Real.rpow_one]
    ring_nf
    exact le_rfl
  have htail : 24 * Q * Real.sqrt x ≤ 24 * x ^ (11 / 12 : ℝ) := by
    rw [mul_assoc, Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num only)
    refine (mul_le_mul_of_nonneg_right hQX (Real.rpow_nonneg hx₀.le _)).trans ?_
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num only)
  exact (add_le_add (add_le_add_right hmid (16 * x / P)) htail).trans_eq (by ring)

/-- Quantify the Type II mean at the Larsen power cutoffs. If the conductor cap is
at most `X^(2/5)` and both variable cutoffs are at least `X^(1/6)/2`, the mean is
bounded by `16*X/P + 96*X^(11/12)` times the logarithmic and dyadic count factors.
Here `P > 0` is the conductor lower bound. -/
public theorem vaughanII_mean_power {D X U V P Q W : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D)
    (hX : 1 ≤ X) (hP : 0 < P) (hW : 0 < W) (hWU : W ≤ U) (hWV : W ≤ V)
    (hWX : (X : ℝ) ^ (1 / 6 : ℝ) / 2 ≤ W) (hQX : (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ)) (S : Finset ℕ)
    (hS : ∀ q ∈ S, 1 < q ∧ P ≤ q ∧ q ≤ Q) (y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hy : ∀ q ∈ S, ∀ χ ∈ primitiveCharacters q, 0 < y q χ ∧ y q χ ≤ X) :
    (∑ q ∈ S,
        (∑ χ ∈ primitiveCharacters q,
            ‖∑ d ∈ Finset.Ioc V (y q χ),
                ((ArithmeticFunction.vonMangoldt d : ℂ) * χ d) *
                  ∑ m ∈ Finset.Ioc U (y q χ / d), (Arithmetic.vaughanTypeII U m : ℂ) * χ m‖) /
          (q.totient : ℝ)) ≤
      ((Q.log2 : ℝ) + 1) * ((X.log2 : ℝ) + 1) ^ 2 * typeIILogLoss D X *
        (16 * (X : ℝ) / P + 96 * (X : ℝ) ^ (11 / 12 : ℝ)) := by
  refine (vaughanII_mean_bound hD hP hW hWU hWV S hS y hy).trans ?_
  apply mul_le_mul_of_nonneg_left
  · exact typeII_shape_power (Nat.one_le_cast.mpr hX) (Nat.cast_pos.mpr hW) hWX hQX
  · exact
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (sq_nonneg _))
        (mul_nonneg (add_nonneg (by norm_num only) (Real.log_natCast_nonneg _))
          (Real.sqrt_nonneg _))

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
