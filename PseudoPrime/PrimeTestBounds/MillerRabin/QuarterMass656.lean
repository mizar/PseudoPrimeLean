/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterZetaMass656
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMainTail656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCosineSeries656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCosineSplit656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCosineXi656

/-! # Unshifted symmetric zero mass for the section 132 kernel -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The pair of unshifted symmetric profiles, divided by the square root
of a natural index, equals the section 132 Abel density. -/
theorem quarter_mass_weight_eq_656 {n : ℕ} (hn : 0 < n) :
    (quarterSymmetricProfile656 n + quarterSymmetricProfile656 n) / Real.sqrt n =
      eulerDensity656 n := by
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [symmetric_profile_value hn₀, abs_of_nonneg (Real.log_natCast_nonneg n), Real.sqrt_eq_rpow,
    eulerDensity656, quarterAuxProfile656]
  have he :
    Real.exp (-(11 / 10) * Real.log n) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(8 / 5) : ℝ) := by
    rw [Real.rpow_def_of_pos hn₀, Real.rpow_def_of_pos hn₀, ← Real.exp_sub]
    congr 1
    ring
  rw [show ∀ A P S : ℝ, (A * P / 2 + A * P / 2) / S = A / S * P from fun A P S ↦ by
      rw [← add_div, ← add_mul, mul_div_assoc, div_mul_eq_mul_div]
      ring,
    he]
  ring

/-- For cutoffs in the certified Abel range, the unshifted Euler deficit of
three characters with trace in [-1,3] is at most four times the signed tail.
Compare the nonnegative series at every index above the cutoff. -/
theorem quarter_mass_tail_cap_656 {p q s : ℕ} (a : DirichletCharacter ℂ p)
    (b : DirichletCharacter ℂ q) (c : DirichletCharacter ℂ s) (hRH : RiemannHypothesis) {X : ℝ}
    (hX : 103684 ≤ X) (hu : X ≤ 1000000)
    (ht : ∀ n : ℕ, (a n).re + (b n).re + (c n).re ∈ Set.Icc (-1) 3) :
    quarterCosineTail656 a b c X 0 ≤ 4 * signedTail656 X := by
  let N := { n : ℕ // ⌊X⌋₊ < n }
  let W := fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n * eulerDensity656 n
  let F := fun k : N ↦
    (3 - ((a k.val).re + (b k.val).re + (c k.val).re)) *
      (ArithmeticFunction.vonMangoldt k.val / Real.sqrt k.val *
        (quarterSymmetricProfile656 k.val + quarterSymmetricProfile656 k.val))
  have hF (k : N) : 0 ≤ F k ∧ F k ≤ 4 * W k.val := by
    have hpos : (0 : ℝ) < k.val := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.property)
    have hp : 0 ≤ quarterSymmetricProfile656 (k.val : ℝ) := by
      rw [symmetric_profile_value hpos]
      unfold quarterAuxProfile656
      exact
        div_nonneg
          (mul_nonneg (Real.exp_pos _).le
            (add_nonneg
              (add_nonneg (by norm_num only) (mul_nonneg (by norm_num only) (abs_nonneg _)))
              (mul_nonneg (by norm_num only) (sq_nonneg _))))
          (by norm_num only)
    have hα := sub_nonneg.mpr (ht k.val).2
    have hα' : 3 - ((a k.val).re + (b k.val).re + (c k.val).re) ≤ 4 := by
      linarith only [(ht k.val).1]
    have he :=
      congrArg (ArithmeticFunction.vonMangoldt k.val * ·)
        (quarter_mass_weight_eq_656 (Nat.zero_lt_of_lt k.property))
    rw [← mul_div_assoc, ← div_mul_eq_mul_div] at he
    exact
      ⟨mul_nonneg hα
          (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
            (add_nonneg hp hp)),
        (mul_le_mul hα' he.le
          (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
            (add_nonneg hp hp))
          (by norm_num only))⟩
  have hW : Summable W := euler_density_summable_656
  have hWR : Summable (fun k : N ↦ 4 * W k.val) := (hW.subtype _).mul_left 4
  have hFS := Summable.of_nonneg_of_le (fun k ↦ (hF k).1) (fun k ↦ (hF k).2) hWR
  have hsum := hFS.tsum_le_tsum (fun k ↦ (hF k).2) hWR
  rw [tsum_mul_left] at hsum
  let S := Finset.Ioc 0 ⌊X⌋₊
  let e := fun k : N ↦
    (⟨k.val, fun h ↦ (not_lt_of_ge (Finset.mem_Ioc.mp h).2) k.property⟩ : { n : ℕ // n ∉ S })
  have hi : Function.Injective e := fun _ _ h ↦
    Subtype.ext (congrArg (fun k : { n : ℕ // n ∉ S } ↦ k.val) h)
  have hs : (∑' k : N, W k.val) ≤ ∑' k : { n : ℕ // n ∉ S }, W k.val :=
    Summable.tsum_le_tsum_of_inj e hi
      (fun k _ ↦ by
        change 0 ≤ W k.val
        by_cases hk : k.val = 0
        · simp only [W, hk, ArithmeticFunction.map_zero, zero_mul, le_refl]
        · have hlog := Real.log_natCast_nonneg k.val
          unfold W eulerDensity656
          exact
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (add_nonneg (add_nonneg (by norm_num only) (mul_nonneg (by norm_num only) hlog))
                  (mul_nonneg (by norm_num only) (sq_nonneg _)))))
      (fun _ ↦ le_rfl) (hW.subtype _) (hW.subtype _)
  have hsplit := hW.sum_add_tsum_subtype_compl S
  have hbound := signed_tail_upper_656 hRH ((by norm_num only : (2701 : ℝ) ≤ 103684).trans hX) hu
  simp only [quarterCosineTail656, abs_zero, Real.exp_zero, inv_one, div_one]
  change (∑' k : N, F k) ≤ _
  have hcap : (∑' k : N, W k.val) ≤ signedTail656 X := by
    change (∑' n, W n) - (∑ n ∈ S, W n) ≤ _ at hbound
    exact hs.trans ((le_of_eq (eq_sub_of_add_eq' hsplit)).trans hbound)
  exact hsum.trans (mul_le_mul_of_nonneg_left hcap (by norm_num only))

/-- Under RH and prime agreement up to an admissible cutoff, the three
unshifted symmetric zero masses are bounded by the conductor, the certified
residue saving and the common Abel tail. -/
theorem quarter_even_mass_upper_656 {p q s : ℕ} [NeZero p] [NeZero q] [NeZero s]
    {a : DirichletCharacter ℂ p} {b : DirichletCharacter ℂ q} {c : DirichletCharacter ℂ s}
    (ha : a.IsPrimitive ∧ a ≠ 1 ∧ a⁻¹ = a ∧ a.Even) (hb : b.IsPrimitive ∧ b ≠ 1 ∧ b⁻¹ = b ∧ b.Even)
    (hc : c.IsPrimitive ∧ c ≠ 1 ∧ c⁻¹ = c ∧ c.Even) (hRH : RiemannHypothesis) {X r : ℝ}
    (hl : 103684 ≤ X) (hu : X ≤ 1000000) (hL : Real.log p + Real.log q + Real.log s = 4 * r)
    (ht : ∀ n : ℕ, (a n).re + (b n).re + (c n).re ∈ Set.Icc (-1) 3)
    (hpa : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ X → a n = 1)
    (hpb : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ X → b n = 1)
    (hpc : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ X → c n = 1) :
    quarterCosineContour656 a 0 + quarterCosineContour656 b 0 + quarterCosineContour656 c 0 ≤
      3 / 4 * r - 10.9219669 + 4 * signedTail656 X := by
  have h := quarter_three_cosine_split_656 ha hb hc (by linarith only [hl] : 0 ≤ X) 0 hpa hpb hpc
  simp only [abs_zero, hL] at h
  rw [h]
  have htail := quarter_mass_tail_cap_656 a b c hRH hl hu ht
  have hxi := (abs_le.mp (quarter_xi_cosine_abs_656 hRH (b := 0) le_rfl)).2
  have hres := quarter_cosine_pole_pair_656 0
  have hprofile : quarterSymmetricProfile656 1 = 3 / 16 := by
    rw [symmetric_profile_value zero_lt_one]
    norm_num only [Real.log_one, abs_zero, mul_zero, Real.exp_zero, one_mul, quarterAuxProfile656,
      add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  dsimp only [quarterCosineCore656] at *
  simp only [abs_zero, Real.exp_zero, inv_one, hprofile] at hres ⊢
  simp only [neg_zero, zero_div, Real.exp_zero] at hres
  linarith only [htail, hxi, hres]

/-- On radii 322 through 328, substitute the bound for the three unshifted
symmetric zero masses into the main comparison. The conductor and the
explicit signed Euler tail are now independent of the three characters. -/
theorem quarter_forward_mass_gain_656 {p q s : ℕ} [NeZero p] [NeZero q] [NeZero s]
    {a : DirichletCharacter ℂ p} {b : DirichletCharacter ℂ q} {c : DirichletCharacter ℂ s}
    (ha : a.IsPrimitive ∧ a ≠ 1 ∧ a⁻¹ = a ∧ a.Even) (hb : b.IsPrimitive ∧ b ≠ 1 ∧ b⁻¹ = b ∧ b.Even)
    (hc : c.IsPrimitive ∧ c ≠ 1 ∧ c⁻¹ = c ∧ c.Even) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s)
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {r : ℝ} (hr : r ∈ Set.Icc 322 328)
    (hL : Real.log p + Real.log q + Real.log s = 4 * r)
    (ht : ∀ n : ℕ, (a n).re + (b n).re + (c n).re ∈ Set.Icc (-1) 3)
    (hpa : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ r ^ 2 → a n = 1)
    (hpb : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ r ^ 2 → b n = 1)
    (hpc : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ r ^ 2 → c n = 1) :
    let x := r ^ 2
    (∑' n, quarterKernel656.summand a x n).re + (∑' n, quarterKernel656.summand b x n).re +
        (∑' n, quarterKernel656.summand c x n).re +
        quarterAuxTheta656 r +
        quarterAuxNegPole656 / r +
        14.592123988 +
        0.00022760 * r +
        (quarterMainEuler656 a x + quarterMainEuler656 b x + quarterMainEuler656 c x) ≤
      3 / 4 * r + 4 * signedTail656 x + 4 * r * (quarterKernel656.transform x⁻¹).re +
        3 * (quarterLevelGamma656 x).re := by
  intro x
  have h₁ : 103684 ≤ x :=
    (by norm_num only : (103684 : ℝ) ≤ 322 ^ 2).trans (pow_le_pow_left₀ (by norm_num only) hr.1 2)
  have h₂ : x ≤ 1000000 :=
    (pow_le_pow_left₀ ((by norm_num only : (0 : ℝ) ≤ 322).trans hr.1) hr.2 2).trans
      (by norm_num only)
  have hM := quarter_even_mass_upper_656 ha hb hc hG.riemann h₁ h₂ hL ht hpa hpb hpc
  have h := quarter_forward_main_gain_656 ha hb hc hp hq hs hG hr hL ht hpa hpb hpc
  dsimp only [x] at hM h ⊢
  linarith only [h, hM]

/-- At the unshifted scale, the principal reflected sum minus the three
character sums is bounded by the six Abel moments. Prime agreement
through the squared radius cancels the common prefix. -/
theorem quarter_main_reflect_cap_656 {p q s : ℕ} [NeZero p] [NeZero q] [NeZero s]
    (a : DirichletCharacter ℂ p) (b : DirichletCharacter ℂ q) (c : DirichletCharacter ℂ s)
    (hRH : RiemannHypothesis) {r : ℝ} (hr : 322 ≤ r) {B : ℕ} (hB : 103684 ≤ (B : ℝ))
    (hU : (B : ℝ) ≤ 1000000) (hBr : (B : ℝ) ≤ r ^ 2)
    (ht : ∀ n : ℕ, (a n).re + (b n).re + (c n).re ∈ Set.Icc (-1) 3)
    (hpa : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ r ^ 2 → a n = 1)
    (hpb : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ r ^ 2 → b n = 1)
    (hpc : ∀ n : ℕ, n.Prime → (n : ℝ) ≤ r ^ 2 → c n = 1) :
    3 * quarterMainEuler656 (1 : DirichletCharacter ℂ 1) (r ^ 2) -
        (quarterMainEuler656 a (r ^ 2) + quarterMainEuler656 b (r ^ 2) +
          quarterMainEuler656 c (r ^ 2)) ≤
      quarterAuxReflectCap656 r (-(21 / 8)) B := by
  let α := fun n : ℕ ↦ 3 - ((a n).re + (b n).re + (c n).re)
  have hr₁ : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ 322).trans hr
  have hx : 1 ≤ r ^ 2 * Real.exp (-(21 / 8 + -(21 / 8))) := by
    simp only [add_neg_cancel, neg_zero, Real.exp_zero, mul_one]
    exact one_le_pow₀ hr₁
  have he := quarter_shift_euler_deficit_656 a b c (zero_lt_one.trans_le hr₁) (h := -(21 / 8)) hx
  simp only [add_neg_cancel, neg_zero, Real.exp_zero, mul_one] at he
  rw [he]
  refine quarter_aux_reflect_tail_cap_656 hRH hB hU α ?_ ?_ (zero_lt_one.trans_le hr₁) ?_
  · intro n
    exact
      ⟨sub_nonneg.mpr (ht n).2, by
        dsimp only [α]; linarith only [(ht n).1]⟩
  · intro n hn hΛ
    have hn' : (n : ℝ) ≤ B := Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2
    have hin := hn'.trans hBr
    simp only [α,
      AnalyticNumberTheory.Arithmetic.character_apply_one_of_mangoldt_ne_zero a hpa hin hΛ,
      AnalyticNumberTheory.Arithmetic.character_apply_one_of_mangoldt_ne_zero b hpb hin hΛ,
      AnalyticNumberTheory.Arithmetic.character_apply_one_of_mangoldt_ne_zero c hpc hin hΛ,
      Complex.one_re]
    norm_num only
  · linarith only [Real.log_nonneg hr₁]

/-- At positive scale, the three-character forward deficit is a single
series with coefficient three minus the real trace. The principal weight
contains the full support of the Mellin kernel. -/
theorem quarter_forward_trace_deficit_656 {p q s : ℕ} [NeZero p] [NeZero q] [NeZero s]
    (a : DirichletCharacter ℂ p) (b : DirichletCharacter ℂ q) (c : DirichletCharacter ℂ s) {x : ℝ}
    (hx : 0 < x) :
    3 * (∑' n, quarterKernel656.summand (1 : DirichletCharacter ℂ 1) x n).re -
        ((∑' n, quarterKernel656.summand a x n).re + (∑' n, quarterKernel656.summand b x n).re +
          (∑' n, quarterKernel656.summand c x n).re) =
      ∑' n : ℕ,
        (3 - ((a n).re + (b n).re + (c n).re)) *
          (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) x n).re := by
  let ψ := (1 : DirichletCharacter ℂ 1)
  have h {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :=
    Complex.hasSum_re
      (LLS.PaperStatements.MellinKernel.summable_summand quarterKernel656 χ hx).hasSum
  rw [← (((h ψ).mul_left 3).sub (((h a).add (h b)).add (h c))).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp only [hn, LLS.PaperStatements.MellinKernel.summand, ite_true, Complex.zero_re, mul_zero,
      add_zero, sub_zero]
  have h₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hw : (quarterKernel656.transform ((n : ℝ) / x)).im = 0 := by
    rw [quarterKernel656, LLS.PaperStatements.rationalPole_transform _ _ _ _ (div_pos h₀ hx),
      Complex.ofReal_im]
  have hf :
    ∀ {m : ℕ} (χ : DirichletCharacter ℂ m),
      (quarterKernel656.summand χ x n).re = (χ n).re * (quarterKernel656.summand ψ x n).re := by
    intro m χ
    simp only [LLS.PaperStatements.MellinKernel.summand, ite_eq_right hn, ψ,
      MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1)), Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hw, mul_one, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  rw [hf a, hf b, hf c]
  ring

/-- For a positive radius, the two main half-point residues are respectively
an inverse-radius term and a linear term. Evaluate the existing shifted residue
identities at displacement minus the kernel shift. -/
private theorem main_poles_656 {r : ℝ} (hr : 0 < r) :
    let P := fun t : ℝ ↦ (quarterKernel656.function (t : ℂ) * ((r ^ 2 : ℝ) : ℂ) ^ (t : ℂ)).re
    P (-1 / 2) = ((11 / 10 : ℝ) ^ 5 / (3 / 5) ^ 6) * Real.exp (-(21 / 16)) / r ∧
      P (1 / 2) = ((11 / 10 : ℝ) ^ 5 / (8 / 5) ^ 6) * Real.exp (21 / 16) * r := by
  intro P
  have hm := quarter_shifted_neg_pole_656 hr (-(21 / 8))
  have hp := quarter_shifted_half_pole_656 hr (-(21 / 8))
  norm_num only [add_neg_cancel, neg_zero, Real.exp_zero, mul_one, neg_neg] at hm hp
  constructor
  · dsimp only [P]
    rw [neg_div, hm]
    ring_nf
  · dsimp only [P]
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hp]
    ring_nf

end PseudoPrime.PrimeTestBounds.MillerRabin
