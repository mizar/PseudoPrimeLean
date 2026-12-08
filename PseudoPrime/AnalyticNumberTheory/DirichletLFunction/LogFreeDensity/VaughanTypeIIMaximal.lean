/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.VaughanTypeII
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FixedLevelZeroDetection

/-! # A maximal rectangular large sieve bound for Vaughan's Type II term -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- If the prefix ends before the modulus, reindex its Fourier coefficient by the
integers from zero through the endpoint and express it as a finite geometric sum. -/
private theorem prefix_fourier_range {D : ℕ} [NeZero D] {t : ℕ} (ht : t < D) (b : ZMod D) :
    prefixFourier t b = (D : ℂ)⁻¹ * ∑ j ∈ Finset.range (t + 1), (ZMod.stdAddChar (-b)) ^ j := by
  rw [prefixFourier, ZMod.dft_apply]
  congr 1
  change (∑ j : ZMod D, ZMod.stdAddChar (-(j * b)) • (if j.val ≤ t then (1 : ℂ) else 0)) = _
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · exact fun j _ k _ h ↦ ZMod.val_injective D h
  · intro j hj
    have hjt := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hval : (j : ZMod D).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hjt.trans_lt ht)]
    exact
      ⟨(j : ZMod D),
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            rw [hval]; exact hjt⟩,
        hval⟩
  · intro j _
    calc
      _ = ZMod.stdAddChar (-((j.val : ZMod D) * b)) :=
        congrArg (fun k ↦ ZMod.stdAddChar (-(k * b))) (ZMod.natCast_zmod_val j).symm
      _ = _ := by rw [neg_mul_eq_mul_neg, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- A nonnegative majorant for the normalized Fourier coefficients of any cyclic
prefix. The constant term accounts for frequency zero. At other frequencies the
two reciprocals measure the distances to the ends of a period. -/
@[expose]
public noncomputable def prefixMajorant {D : ℕ} (b : ZMod D) : ℝ :=
  (if b = 0 then 1 else 0) + ((1 / (b.val : ℝ)) + 1 / ((-b).val : ℝ)) / 2

/-- Bound each Fourier coefficient of a cyclic prefix uniformly in its endpoint.
At frequency zero use the length of the prefix. Otherwise bound the geometric
sum by the reciprocal chord length and then by the harmonic majorant. -/
public theorem prefix_fourier_le {D : ℕ} [NeZero D] {t : ℕ} (ht : t < D) (b : ZMod D) :
    ‖prefixFourier t b‖ ≤ prefixMajorant b := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  rw [prefix_fourier_range ht, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hb : b = 0
  · subst b
    simp only [neg_zero, AddChar.map_zero_eq_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Complex.norm_natCast, prefixMajorant, ite_true, ZMod.val_zero,
      Nat.cast_zero, div_zero, zero_div, add_zero]
    rw [inv_mul_eq_div]
    exact (div_le_one hD).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt ht))
  · have hb' : -b ≠ 0 := neg_ne_zero.mpr hb
    let z := ZMod.stdAddChar (-b)
    have hz : ‖z‖ = 1 := Circle.norm_coe _
    have hd : z ≠ 1 := fun h ↦
      hb' (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm))
    have hg : ‖∑ j ∈ Finset.range (t + 1), z ^ j‖ ≤ 2 / ‖z - 1‖ := by
      apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hd))).mpr
      rw [← norm_mul, geom_sum_mul]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_pow, hz, one_pow, norm_one]
      norm_num only
    refine
      (mul_le_mul_of_nonneg_left (hg.trans (reciprocal_chord_harmonic_le hb'))
            (inv_nonneg.mpr hD.le)).trans_eq
        ?_
    let : NeZero (-b) := ⟨hb'⟩
    have hv : (D : ℝ) - (-b).val = b.val := by
      rw [← Nat.cast_sub (-b).val_lt.le, ← ZMod.val_neg_of_ne_zero (-b), neg_neg]
    rw [prefixMajorant, ite_eq_right hb, zero_add, hv, div_eq_mul_inv (D : ℝ) 2, ← mul_assoc, ←
      mul_assoc, inv_mul_cancel₀ hD.ne', one_mul, div_eq_mul_inv]
    ring

/-- The sum of the common majorant is at most `2 + log D` for a positive modulus.
Negation permutes the frequencies, so both reciprocal sums use the same harmonic bound. -/
public theorem prefix_majorant_sum {D : ℕ} [NeZero D] :
    (∑ b : ZMod D, prefixMajorant b) ≤ 2 + Real.log D := by
  classical
  let f (b : ZMod D) := 1 / (b.val : ℝ)
  have hsum : (∑ b : ZMod D, f b) ≤ ∑ j ∈ Finset.range D, 1 / (j : ℝ) := by
    apply Finset.sum_le_sum_of_injOn ZMod.val (ZMod.val_injective D).injOn
    · intro j hj
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr b.val_lt
    · exact fun _ _ ↦ le_rfl
    · exact fun _ _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hn := Equiv.sum_comp (Equiv.neg (ZMod D)) f
  change (∑ b : ZMod D, f (-b)) = ∑ b : ZMod D, f b at hn
  have hh : (∑ j ∈ Finset.range D, (1 : ℝ) / j) ≤ 1 + Real.log D := by
    have h : (∑ j ∈ Finset.Icc 1 D, (1 : ℝ) / j) ≤ 1 + Real.log D := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
        harmonic_le_one_add_log D
    apply le_trans _ h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (NeZero.pos D) : 0 ∈ Finset.range D)]
    simp only [Nat.cast_zero, div_zero, add_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hi₀, hiD⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi₀, (Finset.mem_range.mp hiD).le⟩
    · exact fun _ _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _)
  change (∑ b : ZMod D, ((if b = 0 then 1 else 0) + (f b + f (-b)) / 2)) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hn]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith only [hsum.trans hh]

/-- Bound the weighted primitive-character mean of a product-truncated bilinear sum.
The two supports consist of positive integers up to `X` and are bounded by `M` and
`N`, respectively. Each character has its own positive cutoff at most `X`.
Fourier inversion and the common coefficient majorant reduce the estimate to the
rectangular large sieve with the two original coefficient energies. -/
public theorem maximal_rect_mean {D X R M N : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D) (hR : 0 < R)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) (hQR : ∀ q ∈ Q, q ≤ R) (S T : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 X) (hT : T ⊆ Finset.Icc 1 X) (hSM : S ⊆ Finset.range M)
    (hTN : T ⊆ Finset.range N) (a c : ℕ → ℂ) (y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hy : ∀ q ∈ Q, ∀ χ ∈ primitiveCharacters q, 0 < y q χ ∧ y q χ ≤ X) :
    (∑ q ∈ Q,
        (q : ℝ) / q.totient *
          ∑ χ ∈ primitiveCharacters q,
            ‖∑ m ∈ S,
                ∑ n ∈ T, (if m * n ≤ y q χ then (1 : ℂ) else 0) * ((a m * χ m) * (c n * χ n))‖) ≤
      (2 + Real.log D) *
        Real.sqrt
          (((2 * (M : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ∑ m ∈ S, ‖a m‖ ^ 2) *
            ((2 * (N : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ∑ n ∈ T, ‖c n‖ ^ 2)) := by
  let A (b : ZMod D) (m : ℕ) := a m * ZMod.stdAddChar ((logCutoffIndex X m : ZMod D) * b)
  let B (b : ZMod D) (n : ℕ) := c n * ZMod.stdAddChar ((logCutoffIndex X n : ZMod D) * b)
  let P (b : ZMod D) (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    (∑ m ∈ S, A b m * χ m) * (∑ n ∈ T, B b n * χ n)
  let w (q : ℕ) : ℝ := (q : ℝ) / q.totient
  let E :=
    (((2 * (M : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ∑ m ∈ S, ‖a m‖ ^ 2) *
      ((2 * (N : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ∑ n ∈ T, ‖c n‖ ^ 2))
  have hw (q : ℕ) : 0 ≤ w q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hphase (k : ZMod D) : ‖ZMod.stdAddChar k‖ = 1 := Circle.norm_coe _
  have hnorm (b : ZMod D) (m : ℕ) : ‖A b m‖ = ‖a m‖ := by
    rw [show ‖A b m‖ = ‖a m‖ * ‖ZMod.stdAddChar ((logCutoffIndex X m : ZMod D) * b)‖ from
        norm_mul _ _,
      hphase, mul_one]
  have hnorm' (b : ZMod D) (n : ℕ) : ‖B b n‖ = ‖c n‖ := by
    rw [show ‖B b n‖ = ‖c n‖ * ‖ZMod.stdAddChar ((logCutoffIndex X n : ZMod D) * b)‖ from
        norm_mul _ _,
      hphase, mul_one]
  have hr (b : ZMod D) : (∑ q ∈ Q, w q * ∑ χ ∈ primitiveCharacters q, ‖P b q χ‖) ≤ Real.sqrt E := by
    have hh := rect_mean_sq Q hQ hR hQR M N S T hSM hTN (A b) (B b)
    simp only [hnorm, hnorm'] at hh
    have hp : 0 ≤ ∑ q ∈ Q, w q * ∑ χ ∈ primitiveCharacters q, ‖P b q χ‖ :=
      Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    exact (Real.sqrt_sq hp).symm.le.trans (Real.sqrt_le_sqrt hh)
  have hpt (q : ℕ) (hq : q ∈ Q) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ primitiveCharacters q) :
    ‖∑ m ∈ S, ∑ n ∈ T, (if m * n ≤ y q χ then (1 : ℂ) else 0) * ((a m * χ m) * (c n * χ n))‖ ≤
      ∑ b : ZMod D, prefixMajorant b * ‖P b q χ‖ := by
    obtain ⟨hy₀, hyX⟩ := hy q hq χ hχ
    have ht : logCutoffIndex X (y q χ) < D :=
      (Nat.le_add_right _ _).trans_lt
        ((log_index_add_lt hy₀ Nat.zero_lt_one hyX ((Nat.succ_le_of_lt hy₀).trans hyX)).trans_le hD)
    rw [bilinear_cutoff_dft hD hy₀ hyX S T hS hT (fun m ↦ a m * χ m) (fun n ↦ c n * χ n)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul]
    have hp : 0 ≤ ‖P b q χ‖ := norm_nonneg _
    convert mul_le_mul_of_nonneg_right (prefix_fourier_le ht b) hp using 3;
    simp only [P, A, B, mul_right_comm _ (χ _) (ZMod.stdAddChar _)]
  have hn (b : ZMod D) : 0 ≤ prefixMajorant b :=
    (norm_nonneg (prefixFourier 0 b)).trans (prefix_fourier_le (NeZero.pos D) b)
  calc
    _ ≤ ∑ q ∈ Q, w q * ∑ χ ∈ primitiveCharacters q, ∑ b : ZMod D, prefixMajorant b * ‖P b q χ‖ := by
      exact
        Finset.sum_le_sum fun q hq ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ hχ ↦ hpt q hq χ hχ) (hw q)
    _ = ∑ b : ZMod D, prefixMajorant b * (∑ q ∈ Q, w q * ∑ χ ∈ primitiveCharacters q, ‖P b q χ‖) :=
      by
      simp_rw [Finset.mul_sum, Finset.sum_comm (s := primitiveCharacters _) (t := Finset.univ),
        Finset.sum_comm (s := Q) (t := Finset.univ), mul_left_comm (w _) (prefixMajorant _)]
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hr b) (hn b)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right prefix_majorant_sum (Real.sqrt_nonneg _)

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
