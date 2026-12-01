/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionTheta

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedZeroPole
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilyUniformHalfScale

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LocalZeroComparison
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroFreeLogSquared

/-! # A quantitative conductor-four error from progression estimates -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Zero is not a unit modulo four, since zero and four are not coprime. -/
private theorem four_zero_not_unit : ¬IsUnit (0 : ZMod 4) := fun h =>
  (by decide : ¬Nat.Coprime 0 4) ((ZMod.isUnit_iff_coprime 0 4).mp h)

/-- A nonprincipal character modulo four takes the value minus one at three.
Squaring gives one, and the positive sign would make the character principal. -/
private theorem conductor_four_at_three {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) :
    χ (3 : ZMod 4) = -1 := by
  have hthree : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
  have htwo : ¬IsUnit (2 : ZMod 4) := fun h =>
    (by decide : ¬Nat.Coprime 2 4) ((ZMod.isUnit_iff_coprime 2 4).mp h)
  have hsq : χ (3 : ZMod 4) * χ (3 : ZMod 4) = 1 := by
    rw [← map_mul, show (3 : ZMod 4) * 3 = 1 by decide, map_one]
  have hnot : χ (3 : ZMod 4) ≠ 1 := by
    intro h
    apply hne
    apply MulChar.ext'
    intro a
    rw [← ZMod.natCast_zmod_val a]
    have ha : a.val < 4 := ZMod.val_lt a
    interval_cases a.val
    · rw [Nat.cast_zero, χ.map_nonunit four_zero_not_unit,
        (1 : DirichletCharacter ℂ 4).map_nonunit four_zero_not_unit]
    · simp only [Nat.cast_one, map_one]
    · exact (χ.map_nonunit htwo).trans ((1 : DirichletCharacter ℂ 4).map_nonunit htwo).symm
    · exact h.trans (MulChar.one_apply hthree).symm
  have hfactor : (χ (3 : ZMod 4) - 1) * (χ (3 : ZMod 4) + 1) = 0 := by linear_combination hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hnot))

/-- The partial sums of the nonprincipal character modulo four are one
on residues one and two and zero on residues zero and three. -/
theorem conductor_four_partial_sum {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, χ k) = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  have hperiod (j r : ℕ) : (∑ k ∈ Finset.Icc 1 (r + 4 * j), χ k) = ∑ k ∈ Finset.Icc 1 r, χ k := by
    induction j with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, DirichletLFunction.character_sum_periodic hne, ih]
  have hsum := hperiod (n / 4) (n % 4)
  rw [Nat.mod_add_div] at hsum
  rw [hsum]
  have htwo : ¬IsUnit (2 : ZMod 4) := fun h ↦
    (by decide : ¬Nat.Coprime 2 4) ((ZMod.isUnit_iff_coprime 2 4).mp h)
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases n % 4
  · rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
      ite_eq_right (by decide : ¬(0 = 1 ∨ 0 = 2))]
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, map_one, true_or, ite_true]
  · have he : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [he]
    simp only [Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      Nat.cast_one, map_one, Nat.cast_ofNat, χ.map_nonunit htwo, add_zero]
    rfl
  · have he : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [he]
    simp only [Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton, Nat.cast_one,
      map_one, Nat.cast_ofNat, χ.map_nonunit htwo, conductor_four_at_three hne, zero_add,
      add_neg_cancel]
    rfl

/-- Truncating the conductor-four Dirichlet series at a positive multiple
of four leaves a tail bounded by `‖s‖ * (M+1)^(-Re s) / Re s`.
The partial sum vanishes up to the next integer and is bounded by one thereafter. -/
theorem conductor_four_series_tail {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) {M : ℕ} (hM : 0 < M) (hM₄ : M % 4 = 0) :
    ‖χ.LFunction s - ∑ k ∈ Finset.Icc 1 M, χ k * (k : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((M : ℝ) + 1) ^ (-s.re) / s.re := by
  let f := fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k
  have hM₁ : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hs₀ : s ≠ 0 := fun he ↦ by
    rw [he, Complex.zero_re] at hs; exact (lt_irrefl _ hs)
  have hsum : (∑ k ∈ Finset.Icc 1 M, χ k) = 0 := by
    rw [conductor_four_partial_sum hne, hM₄]
    exact ite_eq_right (by decide : ¬(0 = 1 ∨ 0 = 2))
  rw [DirichletLFunction.L_eq_mul_abelIntegral_of_re_pos (by decide : 1 < 4) hne hs,
    DirichletLFunction.sum_charCpow_eq_sub_integral (by decide : 1 < 4) hs₀ M, hsum, zero_mul,
    zero_add, ← mul_sub]
  have hsplit :
    (∫ t in Set.Ioc (1 : ℝ) M, f t) + ∫ t in Set.Ioi (M : ℝ), f t =
      ∫ t in Set.Ioi (1 : ℝ), f t := by
    have hi := DirichletLFunction.integrableOn_charCpow_partialSum hne hs
    rw [←
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set (fun _ h ↦ h.1)) (hi.mono_set (Set.Ioi_subset_Ioi hM₁)),
      Set.Ioc_union_Ioi_eq_Ioi hM₁]
  change ‖s * ((∫ t in Set.Ioi (1 : ℝ), f t) - ∫ t in Set.Ioc (1 : ℝ) M, f t)‖ ≤ _
  rw [← hsplit, add_sub_cancel_left, norm_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let A : ℝ := (M : ℝ) + 1
  have hMA : (M : ℝ) ≤ A := le_add_of_nonneg_right zero_le_one
  have hA : 1 ≤ A := hM₁.trans hMA
  have hzero : ∫ t in Set.Ioc (M : ℝ) A, f t = 0 := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℂ))
        (fun t ht ↦ ?_),
      MeasureTheory.integral_zero]
    have ht₀ : 0 ≤ t := zero_le_one.trans (hM₁.trans ht.1.le)
    have hf : ⌊t⌋₊ = M := (Nat.floor_eq_iff ht₀).mpr ⟨ht.1.le, ht.2⟩
    simp only [f, hf, hsum, mul_zero]
  have hmove : (∫ t in Set.Ioi (M : ℝ), f t) = ∫ t in Set.Ioi A, f t := by
    have hi := DirichletLFunction.integrableOn_charCpow_partialSum hne hs
    rw [← Set.Ioc_union_Ioi_eq_Ioi hMA,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set (fun _ ht ↦ hM₁.trans_lt ht.1)) (hi.mono_set (Set.Ioi_subset_Ioi hA)),
      hzero, zero_add]
  rw [hmove]
  have hint : ∫ t in Set.Ioi A, t ^ (-(s.re + 1)) = A ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith only [hs]) (zero_lt_one.trans_le hA)]
    rw [show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq]
  rw [← hint]
  refine
    (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ norm_nonneg (f t))
        (integrableOn_Ioi_rpow_of_lt (by linarith only [hs]) (zero_lt_one.trans_le hA)) ?_)
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := (zero_lt_one.trans_le hA).trans ht
  rw [show ‖f t‖ = ‖(t : ℂ) ^ (-s - 1)‖ * ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ by exact norm_mul _ _,
    Complex.norm_cpow_eq_rpow_re_of_pos ht₀, Complex.sub_re, Complex.neg_re, Complex.one_re,
    show -s.re - 1 = -(s.re + 1) by ring, conductor_four_partial_sum hne]
  split
  · rw [norm_one, mul_one]
  · rw [norm_zero, mul_zero]
    exact Real.rpow_nonneg ht₀.le _

/-- In the rectangle `15/16 ≤ Re s ≤ 1`, `|Im s| ≤ 4`, the first two
odd terms and the Abel tail show the conductor-four L-function is nonzero. -/
theorem conductor_four_L_ne_zero_low {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) {s : ℂ}
    (hs : 15 / 16 ≤ s.re) (hs₁ : s.re ≤ 1) (ht : |s.im| ≤ 4) : χ.LFunction s ≠ 0 := by
  have hs₀ : 0 < s.re := (by norm_num only : (0 : ℝ) < 15 / 16).trans_le hs
  have hep : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have htwo : ¬IsUnit (2 : ZMod 4) := fun h ↦
    (by decide : ¬Nat.Coprime 2 4) ((ZMod.isUnit_iff_coprime 2 4).mp h)
  have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 4, χ k * (k : ℂ) ^ (-s)) = 1 - (3 : ℂ) ^ (-s) := by
    rw [hep]
    simp only [Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : 3 ∉ ({4} : Finset ℕ)), Finset.sum_singleton, Nat.cast_one,
      map_one, Complex.one_cpow, mul_one, Nat.cast_ofNat, χ.map_nonunit htwo,
      conductor_four_at_three hne, show (4 : ZMod 4) = 0 by decide,
      χ.map_nonunit four_zero_not_unit, zero_mul, add_zero, zero_add, neg_one_mul, sub_eq_add_neg]
  have hpow (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hn : a ^ (-(15 : ℤ)) ≤ b ^ (16 : ℕ)) :
    a ^ (-s.re) ≤ b := by
    refine (Real.rpow_le_rpow_of_exponent_le ha (neg_le_neg hs)).trans ?_
    apply
      (Real.rpow_le_rpow_iff (Real.rpow_nonneg (zero_le_one.trans ha) _) hb
          (by norm_num only : (0 : ℝ) < 16)).mp
    rw [← Real.rpow_mul (zero_le_one.trans ha),
      show -(15 / 16 : ℝ) * 16 = ((-15 : ℤ) : ℝ) by norm_num only [Int.cast_neg, Int.cast_ofNat],
      Real.rpow_intCast, ← Nat.cast_ofNat (R := ℝ) (n := 16), Real.rpow_natCast]
    exact hn
  have h₃ : ‖(3 : ℂ) ^ (-s)‖ ≤ 2 / 5 := by
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num only),
      Complex.neg_re]
    exact hpow 3 (2 / 5) (by norm_num only) (by norm_num only) (by norm_num only [zpow_neg])
  have h₅ : (5 : ℝ) ^ (-s.re) ≤ 9 / 40 :=
    hpow 5 (9 / 40) (by norm_num only) (by norm_num only) (by norm_num only [zpow_neg])
  have hsNorm {v B : ℝ} (hv : |s.im| ≤ v) (hB : 0 ≤ B) (hcap : 1 + v ^ 2 ≤ B ^ 2) : ‖s‖ ≤ B := by
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h := pow_le_pow_left₀ hs₀.le hs₁ 2
    have hi := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hi
    nlinarith only [h, hi, hcap]
  have htail := conductor_four_series_tail hne hs₀ (M := 4) (by decide) (by decide)
  rw [hsum, show (↑(4 : ℕ) : ℝ) + 1 = 5 by norm_num only [Nat.cast_ofNat]] at htail
  intro hz
  rw [hz, zero_sub, norm_neg] at htail
  have hbound {B C : ℝ} (hn : ‖s‖ ≤ B) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : B * (9 / 40) ≤ C * (15 / 16)) : ‖1 - (3 : ℂ) ^ (-s)‖ ≤ C := by
    apply htail.trans
    apply (div_le_iff₀ hs₀).mpr
    exact
      (mul_le_mul hn h₅ (Real.rpow_nonneg (by norm_num only) _) hB).trans
        (hc.trans (mul_le_mul_of_nonneg_left hs hC))
  by_cases ht' : |s.im| ≤ 3 / 2
  · have h :=
      hbound (hsNorm ht' (by norm_num only : (0 : ℝ) ≤ 2) (by norm_num only)) (by norm_num only)
        (by norm_num only : (0 : ℝ) ≤ 12 / 25) (by norm_num only)
    have hn := norm_sub_le (1 - (3 : ℂ) ^ (-s)) (-((3 : ℂ) ^ (-s)))
    rw [sub_neg_eq_add, sub_add_cancel, norm_one, norm_neg] at hn
    linarith only [hn, h₃, h]
  · have h :=
      hbound (hsNorm ht (by norm_num only : (0 : ℝ) ≤ 33 / 8) (by norm_num only)) (by norm_num only)
        (by norm_num only : (0 : ℝ) ≤ 99 / 100) (by norm_num only)
    have hlog₀ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num only)
    have hangle₁ := mul_le_mul_of_nonneg_right (le_of_not_ge ht') hlog₀
    have hangle₂ := mul_le_mul_of_nonneg_right ht hlog₀
    have hcos :=
      Real.cos_nonpos_of_pi_div_two_le_of_le
        (show Real.pi / 2 ≤ |s.im| * Real.log 3 by
          linarith only [hangle₁, Real.log_three_gt_d9, Real.pi_lt_d2])
        (show |s.im| * Real.log 3 ≤ Real.pi + Real.pi / 2 by
          linarith only [hangle₂, Real.log_three_lt_d9, Real.pi_gt_three])
    have hre : ((3 : ℂ) ^ (-s)).re ≤ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num only : (3 : ℂ) ≠ 0), ← Complex.ofReal_ofNat, ←
        Complex.ofReal_log (by norm_num only : (0 : ℝ) ≤ 3), Complex.exp_re]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, zero_mul,
        add_zero, mul_neg, Real.cos_neg, mul_comm (Real.log 3) s.im]
      exact
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (by rwa [← Real.cos_abs (s.im * Real.log 3), abs_mul, abs_of_nonneg hlog₀])
    have hn := Complex.re_le_norm (1 - (3 : ℂ) ^ (-s))
    rw [Complex.sub_re, Complex.one_re] at hn
    linarith only [h, hn, hre]

/-- Every completed conductor-four zero of absolute ordinate at most four
lies to the left of real part fifteen sixteenths. The ordinary L-function is
nonzero in the right-hand rectangle by its two-term Abel approximation. -/
theorem conductor_four_gap_low {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) {ρ : ℂ}
    (hz : χ.completedLFunction ρ = 0) (ht : |ρ.im| ≤ 4) : ρ.re < 15 / 16 := by
  by_contra! hr
  have h₁ := DirichletLFunction.completedLFunction_zero_re_lt_one hne hz
  apply conductor_four_L_ne_zero_low hne hr h₁.le ht
  rw [DirichletLFunction.L_eq_completed_div_gammaFactor χ ρ (Or.inr (by decide)), hz, zero_div]

/-- Every value of a nonprincipal character modulo four has zero imaginary part.
The two nonunits vanish, and the two units take values one and minus one. -/
theorem conductor_four_im_zero {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) (n : ℕ) :
    (χ n).im = 0 := by
  have htwo : ¬IsUnit (2 : ZMod 4) := fun h =>
    (by decide : ¬Nat.Coprime 2 4) ((ZMod.isUnit_iff_coprime 2 4).mp h)
  rw [← ZMod.natCast_mod n 4]
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases n % 4
  · simp only [Nat.cast_zero, χ.map_nonunit four_zero_not_unit, Complex.zero_im]
  · simp only [Nat.cast_one, map_one, Complex.one_im]
  · simp only [Nat.cast_ofNat, χ.map_nonunit htwo, Complex.zero_im]
  · simp only [Nat.cast_ofNat, conductor_four_at_three hne, Complex.neg_im, Complex.one_im,
      neg_zero]

/-- The three-four-one Euler inequality for the nonprincipal character modulo
four compares its logarithmic derivative at height `t` with zeta at zero
and twice that height. -/
theorem conductor_four_trig {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤
      -3 * (logDeriv riemannZeta (σ : ℂ)).re -
        4 * (logDeriv χ.LFunction ((σ : ℂ) + t * Complex.I)).re -
        (logDeriv riemannZeta ((σ : ℂ) + (2 * t) * Complex.I)).re := by
  exact DirichletLFunction.three_four_one_real_twist χ (conductor_four_im_zero hne) hσ t

/-- At the height of a completed zero modulo four, the reciprocal gap is
controlled by the two zeta logarithmic derivatives and explicit errors. -/
theorem conductor_four_pole_budget {χ : DirichletCharacter ℂ 4} (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) (h₂ : σ ≤ 2) {ρ : ℂ} (hρ : χ.completedLFunction ρ = 0) :
    4 / (σ - ρ.re) ≤
      -3 * (logDeriv riemannZeta (σ : ℂ)).re -
          (logDeriv riemannZeta ((σ : ℂ) + (2 * ρ.im) * Complex.I)).re +
        4 * (Real.log 4 + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log (2 * |ρ.im| + 2) + 1)) := by
  exact
    DirichletLFunction.real_character_pole_budget (by decide) hp hne (conductor_four_im_zero hne) hσ
      h₂ hρ

/-- For completed zeros modulo four with ordinate at least four, bound the
doubled-height zeta term by the square of the height logarithm. -/
theorem conductor_four_pole_high {χ : DirichletCharacter ℂ 4} (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) (h₂ : σ ≤ 2) {ρ : ℂ} (hρ : χ.completedLFunction ρ = 0) (ht : 4 ≤ ρ.im) :
    4 / (σ - ρ.re) ≤
      -3 * (logDeriv riemannZeta (σ : ℂ)).re +
        RiemannZeta.qMinusOneZetaLogDerivConst * Real.log (2 * ρ.im + 2) ^ 2 +
        4 * (Real.log 4 + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log (2 * ρ.im + 2) + 1)) := by
  have hz := conductor_four_pole_budget hp hne hσ h₂ hρ
  have ht' := RiemannZeta.neg_logDeriv_le_log_sq (by linarith only [ht] : 8 ≤ 2 * ρ.im) hσ h₂
  rw [abs_of_nonneg ((by norm_num only : (0 : ℝ) ≤ 4).trans ht)] at hz
  norm_num only [Complex.ofReal_mul, Complex.ofReal_ofNat] at ht'
  linarith only [hz, ht']

/-- At a positive ordinate between four and `T`, a conductor-four zero
satisfies the reciprocal-pole gap once the real zeta term at `1+1/u`
and the explicit height-dependent errors fit the pole budget. -/
theorem conductor_four_gap_high {χ : DirichletCharacter ℂ 4} (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {ρ : ℂ} (hz : χ.completedLFunction ρ = 0) {T u E : ℝ} (hρ : 4 ≤ ρ.im) (hT : ρ.im ≤ T)
    (hu : 1 ≤ u) (hreal : -(logDeriv riemannZeta ((1 + 1 / u : ℝ) : ℂ)).re ≤ u + E)
    (hbudget :
      3 * E + RiemannZeta.qMinusOneZetaLogDerivConst * Real.log (2 * T + 2) ^ 2 +
          4 * (Real.log 4 + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log (2 * T + 2) + 1)) ≤
        u / 4) :
    ρ.re ≤ 1 - 1 / (8 * u) := by
  have hu₀ := zero_lt_one.trans_le hu
  have hi := one_div_pos.mpr hu₀
  have hi₁ := one_div_le_one_div_of_le zero_lt_one hu
  have hs : 1 < 1 + 1 / u := lt_add_of_pos_right 1 hi
  have hs₂ : 1 + 1 / u ≤ 2 := by linarith only [hi₁]
  have h := conductor_four_pole_high hp hne hs hs₂ hz hρ
  have ha : (1 : ℝ) ≤ 2 * ρ.im + 2 := by linarith only [hρ]
  have hl :=
    Real.log_le_log (zero_lt_one.trans_le ha) (show 2 * ρ.im + 2 ≤ 2 * T + 2 by linarith only [hT])
  have hsq := pow_le_pow_left₀ (Real.log_nonneg ha) hl 2
  have hc : 0 ≤ RiemannZeta.qMinusOneZetaLogDerivConst := by
    exact RiemannZeta.qMinusOneZetaLogDerivConst_nonneg
  apply
    RiemannZeta.re_le_of_reciprocal_pole_budget hu₀
      (DirichletLFunction.completedLFunction_zero_re_lt_one hne hz).le hbudget
  linarith only [h, hreal, hl, mul_le_mul_of_nonneg_left hsq hc]

/-- The reciprocal scale absorbs the real-axis pole error and all
vertical errors for conductor-four zeros up to absolute height `T`. -/
noncomputable def conductorFourPoleScale (T : ℝ) : ℝ :=
  max 64
    (4 *
      (3 * 64 + RiemannZeta.qMinusOneZetaLogDerivConst * Real.log (2 * T + 2) ^ 2 +
        4 * (Real.log 4 + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log (2 * T + 2) + 1))))

/-- The explicit reciprocal scale gives a common real-part bound for
conductor-four zeros with absolute ordinate between four and `T`.
Conjugation passes negative ordinates to the inverse character. -/
theorem conductor_four_high_gap {T : ℝ} (χ : DirichletCharacter ℂ 4) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (ρ : ℂ) (hz : χ.completedLFunction ρ = 0) (ha : 4 ≤ |ρ.im|) (ht : |ρ.im| ≤ T) :
    ρ.re ≤ 1 - 1 / (8 * conductorFourPoleScale T) := by
  have hu : 64 ≤ conductorFourPoleScale T := le_max_left _ _
  have hb :=
    le_max_right (64 : ℝ)
      (4 *
        (3 * 64 + RiemannZeta.qMinusOneZetaLogDerivConst * Real.log (2 * T + 2) ^ 2 +
          4 * (Real.log 4 + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log (2 * T + 2) + 1))))
  have hpos (ψ : DirichletCharacter ℂ 4) (hprim : ψ.IsPrimitive) (hn : ψ ≠ 1) (z : ℂ)
    (hzero : ψ.completedLFunction z = 0) (hlo : 4 ≤ z.im) (hhi : z.im ≤ T) :
    z.re ≤ 1 - 1 / (8 * conductorFourPoleScale T) :=
    conductor_four_gap_high hprim hn hzero hlo hhi ((by norm_num only : (1 : ℝ) ≤ 64).trans hu)
      (RiemannZeta.neg_real_logDeriv_le_pole hu)
      ((le_div_iff₀ (by norm_num only : (0 : ℝ) < 4)).mpr ((mul_comm _ (4 : ℝ)).trans_le hb))
  by_cases hi : 0 ≤ ρ.im
  · rw [abs_of_nonneg hi] at ha ht
    exact hpos χ hp hne ρ hz ha ht
  · rw [abs_of_neg (lt_of_not_ge hi)] at ha ht
    have hconj := DirichletLFunction.completed_conj χ ρ
    rw [hz, map_zero] at hconj
    exact
      hpos χ⁻¹ (DirichletLFunction.character_isPrimitive_inv hp) (inv_ne_one.mpr hne)
        ((starRingEnd ℂ) ρ) hconj.symm ha ht

/-- An integer bin index whose inverse-square tail fits the per-character
allowance obtained from the family error target `ε`. -/
noncomputable def conductorFourTailHeight (ε : ℝ) : ℕ :=
  max 2
    ⌈(1872 * DirichletLFunction.localMultiplicityCoeff /
          (ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1))) ^
        2⌉₊

/-- For a reciprocal family budget 1/m, the chosen conductor-four tail height
is bounded by an integer square. The two characters split the family budget into thirds. -/
theorem conductor_four_tail_height_le (m : ℕ) (hm : 0 < m) :
    conductorFourTailHeight (1 / (m : ℝ)) ≤ (17252352 * m) ^ 2 := by
  have hc : Fintype.card (DirichletCharacter ℂ 4) = 2 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  have hl : Real.log 4 ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hK : DirichletLFunction.localMultiplicityCoeff ≤ 3072 := by
    norm_num only [DirichletLFunction.localMultiplicityCoeff,
      DirichletLFunction.LogFreeDensity.genusMassCenter,
      DirichletLFunction.LogFreeDensity.genusMassShift,
      abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 109)]
    linarith only [hl]
  have hm' := (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  unfold conductorFourTailHeight
  rw [hc]
  apply max_le
  · exact
      (by decide : 2 ≤ 17252352 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hm) 2)
  · apply Nat.ceil_le.mpr
    push_cast
    apply
      pow_le_pow_left₀
        (div_nonneg (mul_nonneg (by norm_num only) DirichletLFunction.localMultiplicity_at.1.le)
          (by positivity))
    rw [div_div_eq_mul_div, div_div_eq_mul_div, div_one]
    nlinarith only [mul_le_mul_of_nonneg_right hK hm'.le]

/-- At the integer cutoff for budget 1/m, the explicit inverse-square tail
majorant for each conductor-four character is at most 1/(18m). -/
theorem conductor_four_tail_at_integer (m : ℕ) (hm : 0 < m) :
    let H := (17252352 * m) ^ 2
    let K := DirichletLFunction.localMultiplicityCoeff
    12 * K * Real.log 4 / ((H - 1 : ℕ) : ℝ) + 96 * K * (Real.log ((H + 3 : ℕ) : ℝ) + 2) / (H + 3) ≤
      1 / (18 * (m : ℝ)) := by
  intro H K
  let δ := (1 / (m : ℝ)) / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)
  have hδ : 0 < δ :=
    div_pos (one_div_pos.mpr (Nat.cast_pos.mpr hm))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have hH := conductor_four_tail_height_le m hm
  have hc := (le_max_right 2 ⌈(1872 * K / δ) ^ 2⌉₊).trans hH
  have ht :=
    DirichletLFunction.conductor4_tail_le_of_height ((le_max_left _ _).trans hH) hδ
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hc.trans (Nat.le_add_right H 3))))
  have hcard : Fintype.card (DirichletCharacter ℂ 4) = 2 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  apply ht.trans_eq
  dsimp only [δ]
  rw [hcard, div_div, div_div]
  congr 1
  norm_num only [Nat.cast_ofNat]
  ring

/-- A reciprocal family allowance admits a conductor-four starting point with
integer bin height and explicit per-character allowance 1/(3m). The gap at that
height bounds the low zeros, and the inverse-square tail supplies the rest. -/
theorem conductor_four_budget_at_integer (m : ℕ) (hm : 0 < m) :
    let H := (17252352 * m) ^ 2
    let g := 1 / (8 * conductorFourPoleScale ((H + 1 : ℕ) : ℝ))
    let M := DirichletLFunction.conductor4_mass_bound g
    DirichletLFunction.InducedConductorFourBudget (1 / (m : ℝ))
      (max 4
        (DirichletLFunction.fixedHalfErrorCutoff (1 / (3 * (m : ℝ))) g M (2 * Real.log 2 * M)
          DirichletLFunction.halfRemainderCoeff)) := by
  intro H g M
  have hm' := (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  have hcard : Fintype.card (DirichletCharacter ℂ 4) = 2 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  have hδ :
    (1 / (m : ℝ)) / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1) = 1 / (3 * (m : ℝ)) := by
    rw [hcard, div_div]; norm_num only [Nat.cast_ofNat]; ring
  have hscale : 64 ≤ conductorFourPoleScale ((H + 1 : ℕ) : ℝ) := le_max_left _ _
  have hp : 0 < 8 * conductorFourPoleScale ((H + 1 : ℕ) : ℝ) := by linarith only [hscale]
  have hg : g ≤ 1 / 16 := (div_le_iff₀ hp).mpr (by linarith only [hscale])
  rw [← hδ]
  apply
    DirichletLFunction.inducedConductor4_halfSum_at_bin (H := H) (one_div_pos.mpr hm')
      (one_div_pos.mpr hp) (hg.trans (by norm_num only))
      ((le_max_left _ _).trans (conductor_four_tail_height_le m hm))
  · apply (conductor_four_tail_at_integer m hm).trans_eq
    rw [hδ, div_div]
    congr 1
    ring
  · intro χ hprim hne ρ hz ht
    by_cases h : |ρ.im| ≤ 4
    · linarith only [conductor_four_gap_low hne hz h, hg]
    · exact conductor_four_high_gap χ hprim hne ρ hz (le_of_not_ge h) ht

/-- The common zero gap up to the chosen tail height. It combines the
bounded-ordinate estimate with the explicit reciprocal pole scale. -/
noncomputable def conductorFourZeroGap (ε : ℝ) : ℝ :=
  min (1 / 16) (1 / (8 * conductorFourPoleScale ((conductorFourTailHeight ε + 1 : ℕ) : ℝ)))

/-- An unconditional starting point for the induced conductor-four error.
Allocate the family allowance across the characters and apply the explicit
half-scale cutoff with the total mass and correction derived from the gap. -/
noncomputable def conductorFourCutoff (ε : ℝ) : ℝ :=
  let g := conductorFourZeroGap ε
  let M := DirichletLFunction.conductor4_mass_bound g
  max 4
    (DirichletLFunction.fixedHalfErrorCutoff (ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1))
      g M (2 * Real.log 2 * M) DirichletLFunction.halfRemainderCoeff)

/-- For every positive target error, the explicit cutoff supplies the
induced conductor-four budget, including the level-change correction. -/
theorem conductor_four_budget_at_cutoff {ε : ℝ} (hε : 0 < ε) :
    DirichletLFunction.InducedConductorFourBudget ε (conductorFourCutoff ε) := by
  let δ := ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  let H := conductorFourTailHeight ε
  have hH : 2 ≤ H := le_max_left _ _
  have hheight : (1872 * DirichletLFunction.localMultiplicityCoeff / δ) ^ 2 ≤ ((H + 3 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (Nat.le_add_right H 3)))
  let u := conductorFourPoleScale ((H + 1 : ℕ) : ℝ)
  have hu : 1 ≤ u := (by norm_num only : (1 : ℝ) ≤ 64).trans (le_max_left _ _)
  have hu₈ : 0 < 8 * u := mul_pos (by norm_num only) (zero_lt_one.trans_le hu)
  let g := conductorFourZeroGap ε
  have hg : 0 < g := lt_min (by norm_num only) (one_div_pos.mpr hu₈)
  have hg₁ : g ≤ 1 := (min_le_left _ _).trans (by norm_num only)
  apply
    DirichletLFunction.inducedConductor4_halfSum_at_bin hε hg hg₁ hH
      (DirichletLFunction.conductor4_tail_le_of_height hH hδ hheight)
  intro χ hp hne ρ hz hρ
  by_cases h : |ρ.im| ≤ 4
  · have hlo := conductor_four_gap_low hne hz h
    have hleft : g ≤ 1 / 16 := min_le_left _ _
    linarith only [hlo, hleft]
  · exact
      (conductor_four_high_gap χ hp hne ρ hz (le_of_not_ge h) hρ).trans
        (sub_le_sub_left (min_le_right _ _) _)

/-- A specified conductor-four budget supplies the uniform half-scale estimate
with the same scalar absorption threshold. -/
theorem uniformHalf_of_four_budget {ε Y : ℝ} (hε : 0 < ε)
    (hfour : DirichletLFunction.InducedConductorFourBudget (ε / 3) Y) :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let C := DirichletLFunction.halfRemainderCoeff
    let K := DirichletLFunction.localMultiplicityCoeff
    let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
    let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K K (ε / 3)
    1 ≤ b ∧ DirichletLFunction.LogFreeDensity.UniformHalfScaleBudget ε b (max R (max 4 Y)) := by
  obtain ⟨hA, hB, hC, hK, hT, hfull⟩ :=
    DirichletLFunction.LogFreeDensity.halfFamily_of_conductorFour_explicit
  have hδ : 0 < ε / 3 := div_pos hε (by norm_num only)
  have hf := hfull _ hδ _ hfour
  have hs :=
    DirichletLFunction.LogFreeDensity.scalarHalfScale_of_full (le_max_left _ _) hC.le hK.le hT.le hf
  exact
    DirichletLFunction.LogFreeDensity.uniformHalf_explicit_of_scalar hA hB hC.le hK.le hT.le hε hs

/-- The explicit conductor-four cutoff supplies the uniform half-scale budget
with the existing density exponent and scalar remainder absorption threshold. -/
theorem uniformHalf_at_four_cutoff {ε : ℝ} (hε : 0 < ε) :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let C := DirichletLFunction.halfRemainderCoeff
    let K := DirichletLFunction.localMultiplicityCoeff
    let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
    let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K K (ε / 3)
    1 ≤ b ∧
      DirichletLFunction.LogFreeDensity.UniformHalfScaleBudget ε b
        (max R (max 4 (conductorFourCutoff (ε / 3)))) := by
  exact
    uniformHalf_of_four_budget hε (conductor_four_budget_at_cutoff (div_pos hε (by norm_num only)))

/-- The unweighted Mangoldt sum of a nonprincipal character modulo four is the
difference of the two odd residue-class sums. Compute the character on the
four residues and expand the two filters. -/
theorem conductor_four_mangoldt_eq_sub {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) (x : ℝ) :
    Arithmetic.characterMangoldtSum x χ =
      ((psiInProgression x 4 1 - psiInProgression x 4 3 : ℝ) : ℂ) := by
  have htwo : ¬IsUnit (2 : ZMod 4) := fun h =>
    (by decide : ¬Nat.Coprime 2 4) ((ZMod.isUnit_iff_coprime 2 4).mp h)
  rw [Arithmetic.characterMangoldtSum, Complex.ofReal_sub]
  simp only [psiInProgression, Complex.ofReal_sum, Finset.sum_filter, ← Finset.sum_sub_distrib,
    Nat.reduceMod]
  apply Finset.sum_congr rfl
  intro n _
  rw [← ZMod.natCast_mod n 4]
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases n % 4
  · norm_num only [Nat.cast_zero, χ.map_nonunit four_zero_not_unit, mul_zero, ite_false,
      Complex.ofReal_zero, sub_zero]
  · norm_num only [Nat.cast_one, map_one, mul_one, ite_true, ite_false, Complex.ofReal_zero,
      sub_zero]
  · norm_num only [Nat.cast_ofNat, χ.map_nonunit htwo, mul_zero, ite_false, Complex.ofReal_zero,
      sub_zero]
  · norm_num only [Nat.cast_ofNat, conductor_four_at_three hne, mul_neg, mul_one, ite_true,
      ite_false, Complex.ofReal_zero, zero_sub]

/-- The progression error `A * y / log y` for both odd residues implies a
log-weighted conductor-four error of at most `ε * x`. The half-scale integral
cancels the scale in the progression bound and gives the displayed threshold. -/
theorem conductor_four_halfSum_of_psi {X A ε : ℝ} (hX : 1 < X) (hA : 0 ≤ A) (hε : 0 < ε)
    (hψ : ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A * y / Real.log y)
    {x : ℝ} (hx : 2 * max X (Real.exp (A / ε)) ≤ x) {χ : DirichletCharacter ℂ 4} (hne : χ ≠ 1) :
    ‖Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
      ε * x := by
  have hmax : max X (Real.exp (A / ε)) ≤ x / 2 := by linarith only [hx]
  have hxX := (le_max_left X (Real.exp (A / ε))).trans hmax
  have hx₁ := hX.trans_le hxX
  have hpoint :
    ∀ t ∈ Set.Icc (x / 2) x, ‖Arithmetic.characterMangoldtSum t χ‖ ≤ (2 * A) * t / Real.log t := by
    intro t ht
    have htX := hxX.trans ht.1
    rw [conductor_four_mangoldt_eq_sub hne, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = |(psiInProgression t 4 1 - t / 2) - (psiInProgression t 4 3 - t / 2)| := by ring_nf
      _ ≤ |psiInProgression t 4 1 - t / 2| + |psiInProgression t 4 3 - t / 2| := abs_sub _ _
      _ ≤ _ := by
        have hsum := add_le_add (hψ t htX 1 (Or.inl rfl)) (hψ t htX 3 (Or.inr rfl))
        rw [mul_assoc, mul_div_assoc, two_mul]
        exact hsum
  have hlog :=
    Real.log_le_log (Real.exp_pos (A / ε)) ((le_max_right X (Real.exp (A / ε))).trans hmax)
  rw [Real.log_exp] at hlog
  have hle := (div_le_iff₀ hε).mp hlog
  apply
    (Arithmetic.character_half_log_le_of_mangoldt χ hx₁ (mul_nonneg (by norm_num only) hA)
        hpoint).trans
  apply (div_le_iff₀ (Real.log_pos hx₁)).mpr
  have hx₀ : 0 ≤ x := by linarith only [hx₁]
  have h := mul_le_mul_of_nonneg_right hle hx₀
  nlinarith only [h]

/-- Bounds for the two odd residue classes modulo four supply an explicit
threshold for every induced conductor-four family. Allocate a third of the
target linear error to each primitive label and apply the level-change bound. -/
theorem induced_conductor_four_of_psi {X A ε : ℝ} (hX : 1 < X) (hA : 0 ≤ A) (hε : 0 < ε)
    (hψ : ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A * y / Real.log y) :
    ∀ (q : ℕ) [NeZero q],
      ∀ S : Finset (DirichletCharacter ℂ q),
        (∀ χ ∈ S, χ ≠ 1) →
          (∀ χ ∈ S, χ.conductor = 4) →
          ∀ x : ℝ,
            2 * max X (Real.exp (A / (ε / 3))) ≤ x →
              (∑ χ ∈ S,
                  ‖Arithmetic.characterLogWeightedSum x χ -
                      Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
                ε * x + (S.card : ℝ) * ((q.primeFactors.card : ℝ) * (Real.log x) ^ 2) := by
  have htwo : 2 ≤ 2 * max X (Real.exp (A / (ε / 3))) := by
    have h := le_max_left X (Real.exp (A / (ε / 3)))
    linarith only [h, hX]
  have hcard : Fintype.card (DirichletCharacter ℂ 4) = 2 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  apply DirichletLFunction.inducedConductor4_halfSum_at hε htwo
  intro x hx χ _ hne
  rw [hcard]
  norm_num only [Nat.cast_ofNat]
  exact conductor_four_halfSum_of_psi hX hA (div_pos hε (by norm_num only)) hψ hx hne

/-- Explicit bounds on the two odd progression sums supply the conductor-four
threshold of the full nonprincipal-character family estimate. The other
primitive conductors use the existing density and remainder constants. -/
theorem halfFamily_of_four_psi_explicit {X A₄ : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
      let C := DirichletLFunction.halfRemainderCoeff
      let K := DirichletLFunction.localMultiplicityCoeff
      let T := DirichletLFunction.localMultiplicityCoeff
      0 < A ∧
      0 < B ∧
      0 < C ∧
      0 < K ∧
      0 < T ∧
      ∀ ε : ℝ,
        0 < ε →
          DirichletLFunction.LogFreeDensity.FullHalfScaleBudget A B C K T ε
            (max 4 (2 * max X (Real.exp (A₄ / (ε / 3))))) := by
  obtain ⟨hApos, hB, hC, hK, hT, hbudget⟩ :=
    DirichletLFunction.LogFreeDensity.halfFamily_of_conductorFour_explicit
  exact
    ⟨hApos, hB, hC, hK, hT, fun ε hε => hbudget ε hε _ (induced_conductor_four_of_psi hX hA hε hψ)⟩

/-- Explicit bounds on the two odd progression sums supply the conductor-four
threshold of the full nonprincipal-character family estimate. The other
primitive conductors use the existing density and remainder constants. -/
theorem halfFamily_of_four_psi_at {X A₄ : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    ∃ A B : ℝ,
      let C := DirichletLFunction.halfRemainderCoeff
      let K := DirichletLFunction.localMultiplicityCoeff
      let T := DirichletLFunction.localMultiplicityCoeff
      0 < A ∧
        0 < B ∧
        0 < C ∧
        0 < K ∧
        0 < T ∧
        ∀ ε : ℝ,
          0 < ε →
            DirichletLFunction.LogFreeDensity.FullHalfScaleBudget A B C K T ε
              (max 4 (2 * max X (Real.exp (A₄ / (ε / 3))))) := by
  obtain ⟨hA, hB, hC, hK, hT, hbound⟩ := halfFamily_of_four_psi_explicit hX hA hψ
  exact ⟨_, _, hA, hB, hC, hK, hT, hbound⟩

/-- Explicit bounds on the two odd progression sums supply the conductor-four
threshold of the full nonprincipal-character family estimate. The other
primitive conductors use the existing density and remainder constants. -/
theorem halfFamily_of_four_psi {X A₄ : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    ∃ A B C K T : ℝ,
      0 < A ∧
        0 < B ∧
        0 < C ∧
        0 < K ∧
        0 < T ∧
        ∀ ε : ℝ,
          0 < ε →
            DirichletLFunction.LogFreeDensity.FullHalfScaleBudget A B C K T ε
              (max 4 (2 * max X (Real.exp (A₄ / (ε / 3))))) := by
  obtain ⟨A, B, hA, hB, hC, hK, hT, hbound⟩ := halfFamily_of_four_psi_at hX hA hψ
  exact ⟨A, B, _, _, _, hA, hB, hC, hK, hT, hbound⟩

/-- Obtain polynomial half-scale control with an explicit exponent and height
threshold in terms of the density and remainder constants and the two
conductor-four progression bounds. -/
theorem uniformHalf_of_four_psi_explicit {X A₄ ε : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄) (hε : 0 < ε)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
      let C := DirichletLFunction.halfRemainderCoeff
      let K := DirichletLFunction.localMultiplicityCoeff
      let T := DirichletLFunction.localMultiplicityCoeff
      0 < A ∧
      0 < B ∧
        0 < C ∧
          0 < K ∧
            0 < T ∧
              let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
              let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
              let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K T (ε / 3)
              1 ≤ b ∧
                DirichletLFunction.LogFreeDensity.UniformHalfScaleBudget ε b
                  (max R (2 * max X (Real.exp (A₄ / ((ε / 3) / 3))))) := by
  obtain ⟨hApos, hB, hC, hK, hT, hfull⟩ := halfFamily_of_four_psi_explicit hX hA hψ
  have hf := hfull (ε / 3) (div_pos hε (by norm_num only))
  have hs :=
    DirichletLFunction.LogFreeDensity.scalarHalfScale_of_full (le_max_left _ _) hC.le hK.le hT.le hf
  obtain ⟨hb, h⟩ :=
    DirichletLFunction.LogFreeDensity.uniformHalf_explicit_of_scalar hApos hB hC.le hK.le hT.le hε
      hs
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let C := DirichletLFunction.halfRemainderCoeff
  let K := DirichletLFunction.localMultiplicityCoeff
  let T := DirichletLFunction.localMultiplicityCoeff
  have hR :
    4 ≤
      DirichletLFunction.remainderAbsorptionThreshold
        ((1 - DirichletLFunction.LogFreeDensity.halfScaleStrip A) / 2) C K T (ε / 3) :=
    le_max_left _ _
  rw [← max_assoc, max_eq_left hR] at h
  exact ⟨hApos, hB, hC, hK, hT, hb, h⟩

/-- Obtain polynomial half-scale control with an explicit exponent and height
threshold in terms of the density and remainder constants and the two
conductor-four progression bounds. -/
theorem uniformHalf_of_four_psi_at {X A₄ ε : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄) (hε : 0 < ε)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    ∃ A B : ℝ,
      let C := DirichletLFunction.halfRemainderCoeff
      let K := DirichletLFunction.localMultiplicityCoeff
      let T := DirichletLFunction.localMultiplicityCoeff
      0 < A ∧
        0 < B ∧
          0 < C ∧
            0 < K ∧
              0 < T ∧
                let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
                let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
                let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K T (ε / 3)
                1 ≤ b ∧
                  DirichletLFunction.LogFreeDensity.UniformHalfScaleBudget ε b
                    (max R (2 * max X (Real.exp (A₄ / ((ε / 3) / 3))))) := by
  obtain ⟨hA, hB, hC, hK, hT, hb, hbound⟩ := uniformHalf_of_four_psi_explicit hX hA hε hψ
  exact ⟨_, _, hA, hB, hC, hK, hT, hb, hbound⟩

/-- Obtain polynomial half-scale control with an explicit exponent and height
threshold in terms of the density and remainder constants and the two
conductor-four progression bounds. -/
theorem uniformHalf_of_four_psi {X A₄ ε : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄) (hε : 0 < ε)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    ∃ A B C K T : ℝ,
      0 < A ∧
        0 < B ∧
          0 < C ∧
            0 < K ∧
              0 < T ∧
                let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
                let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
                let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K T (ε / 3)
                1 ≤ b ∧
                  DirichletLFunction.LogFreeDensity.UniformHalfScaleBudget ε b
                    (max R (2 * max X (Real.exp (A₄ / ((ε / 3) / 3))))) := by
  obtain ⟨A, B, hApos, hB, hC, hK, hT, hb, hbound⟩ := uniformHalf_of_four_psi_at hX hA hε hψ
  exact ⟨A, B, _, _, _, hApos, hB, hC, hK, hT, hb, hbound⟩

end PseudoPrime.AnalyticNumberTheory.AGP
