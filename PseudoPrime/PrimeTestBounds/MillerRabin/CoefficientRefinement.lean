/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientSteps
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStair679
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGapClosure
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFiniteEndpoints
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131EulerTail
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite quadratic cutoffs below the Gaussian Miller–Rabin envelope -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, a prime base rejecting any odd composite greater than one through
the logarithmic endpoint U is found by testing prime bases up to max(2, c (log n)^2).
This proposition records the contract of one finite quadratic bound. -/
@[expose]
public def MRPrefixBound (c U : ℚ) : Prop :=
  ∀ {n : ℕ},
    1 < n →
      Odd n →
      ¬n.Prime →
      AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
      Real.log n ≤ (U : ℝ) → HasRejectingPrime n (max 2 ((c : ℝ) * Real.log n ^ 2))

/-- The exact rational coefficient obtained by squaring half the multiplier
of a compressed Gaussian cell. The coefficients increase across the prefix. -/
public def mrCompressedCoefficient (i : Fin 166) : ℚ :=
  (((rowAt i).scaleNum : ℚ) / (rowAt i).scaleDen / 2) ^ 2

/-- The inclusive right endpoint for the coefficient from the indexed compressed cell. -/
public def mrCompressedEndpoint (i : Fin 166) : ℚ :=
  ((rowAt i).rightNum : ℚ) / (rowAt i).rightDen

/-- The rational left endpoint underlying the real-valued cell interface. -/
private def compressedLeftRat (i : Fin 166) : ℚ :=
  ((rowAt i).leftNum : ℚ) / (rowAt i).leftDen

/-- The stored rational coefficients are nondecreasing, by checking adjacent rows only. -/
private theorem compressed_coeff_mono : Monotone mrCompressedCoefficient :=
  Fin.monotone_iff_le_succ.mpr (by decide +kernel)

/-- The real cell boundaries inherit the order of the rational left endpoints. -/
private theorem compressed_left_mono : Monotone gaussianCompressedLeft := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hm : ∀ j : Fin 165, compressedLeftRat j.castSucc ≤ compressedLeftRat j.succ := by
    decide +kernel
  simpa only [compressedLeftRat, Rat.cast_div, Rat.cast_natCast, gaussianCompressedLeft] using
    (Rat.cast_le (K := ℝ)).mpr (hm i)

/-- Recover the existing real-valued squared multiplier from the public rational coefficient. -/
private theorem compressed_coeff_cast (i : Fin 166) :
    (mrCompressedCoefficient i : ℝ) = (gaussianCompressedScale i / 2) ^ 2 := by
  simp only [mrCompressedCoefficient, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    gaussianCompressedScale]

/-- The real endpoint of a cell is the cast of its public rational endpoint. -/
private theorem compressed_end_cast (i : Fin 166) :
    (mrCompressedEndpoint i : ℝ) = gaussianCompressedRight i := by
  simp only [mrCompressedEndpoint, Rat.cast_div, Rat.cast_natCast, gaussianCompressedRight]

/-- If a cell starts strictly before the end of row i, it has index at most i.
The equality of adjacent endpoints handles equality at a join. -/
private theorem compressed_index_le {i j : Fin 166}
    (h : gaussianCompressedLeft j < gaussianCompressedRight i) : j ≤ i := by
  apply le_of_not_gt
  intro hj
  have hi : i.val < 165 := Nat.lt_of_succ_lt_succ (lt_of_le_of_lt (Nat.succ_le_of_lt hj) j.isLt)
  let k : Fin 165 := ⟨i.val, hi⟩
  have hjoin : gaussianCompressedRight i = gaussianCompressedLeft k.succ := compressed_join i.val hi
  exact (not_lt_of_ge (hjoin.trans_le (compressed_left_mono (Nat.succ_le_of_lt hj)))) h

/-- The first coefficient is above one quarter, so every compressed coefficient
can be used for the small and nonuniform cases. -/
private theorem compressed_quarter_le (i : Fin 166) : (1 / 4 : ℝ) ≤ mrCompressedCoefficient i := by
  have h : (1 / 4 : ℚ) ≤ mrCompressedCoefficient 0 := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    (Rat.cast_le (K := ℝ)).mpr (h.trans (compressed_coeff_mono (Fin.zero_le i)))

/-- For uniform triples, the certificate for the actual cell is bounded by
the coefficient of any cell whose right endpoint still covers the input. -/
private theorem compressed_uniform_witness (i : Fin 166) {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 679.09025 < Real.log n) (hU : Real.log n ≤ (mrCompressedEndpoint i : ℝ)) :
    HasRejectingPrime n ((mrCompressedCoefficient i : ℝ) * Real.log n ^ 2) := by
  have hlast : ∀ j : Fin 166, mrCompressedEndpoint j ≤ 9055 / 4 := by decide +kernel
  have hu' : (mrCompressedEndpoint i : ℝ) ≤ 9055 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hlast i)
  apply
    uniform_gaussian_cells hn ho hu hGRH
      ((by norm_num only : (2657 / 4 : ℝ) ≤ 679.09025).trans_lt hL) (hU.trans hu')
  intro j hj
  have hj' := compressed_index_le (hj.trans_le (hU.trans_eq (compressed_end_cast i)))
  rw [show gaussianCompressedScale j * Real.log n / 2 = gaussianCompressedScale j / 2 * Real.log n
      by ring,
    mul_pow, ← compressed_coeff_cast]
  exact
    mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr (compressed_coeff_mono hj'))
      (sq_nonneg _)

/-- Extend a quadratic witness for the uniform case above the quarter-bound range
to every odd composite through the specified logarithmic endpoint. -/
private theorem prefix_of_uniform {c U : ℚ} (hq : (1 / 4 : ℝ) ≤ c)
    (hw :
      ∀ {n : ℕ},
        1 < n →
          Odd n →
          UniformKorseltTriple n →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          679.09025 < Real.log n →
          Real.log n ≤ (U : ℝ) → HasRejectingPrime n ((c : ℝ) * Real.log n ^ 2)) :
    MRPrefixBound c U := by
  intro n hn ho hc hGRH hU
  have hq' := max_le_max_left (2 : ℝ) (mul_le_mul_of_nonneg_right hq (sq_nonneg (Real.log n)))
  by_cases hL : Real.log n ≤ 679.09025
  · exact (quarter_witness_to67909025 hn ho hc hGRH hL).mono hq'
  by_cases hu : UniformKorseltTriple n
  · exact (hw hn ho hu hGRH (lt_of_not_ge hL) hU).mono (le_max_right _ _)
  exact (quarter_nonuniform_witness hn ho hc hu hGRH).mono hq'

/-- Each compressed coefficient witnesses primality testing through its inclusive endpoint
under GRH. Monotonicity certifies a prefix of cells using one coefficient. -/
public theorem mr_compressed_prefix (i : Fin 166) :
    MRPrefixBound (mrCompressedCoefficient i) (mrCompressedEndpoint i) :=
  prefix_of_uniform (compressed_quarter_le i) (compressed_uniform_witness i)

/-- Beyond log 663, the normalized Gaussian cutoff is strictly increasing.
The reciprocal logarithm strictly decreases while the exponential factor stays positive. -/
private theorem gaussian_ratio_strict :
    StrictMonoOn (fun L : ℝ ↦ gaussianWitnessCutoff L / L ^ 2) (Set.Ici 663) := by
  intro a ha b hb hab
  have ha₀ : 0 < a := (by norm_num only : (0 : ℝ) < 663).trans_le ha
  have ratio {L : ℝ} (hL : 663 ≤ L) :
    gaussianWitnessCutoff L / L ^ 2 =
      9090 / 33659 - 53 / 4 * (Real.exp (-(L / 11000) ^ 2) / L) := by
    have hpos : 0 < L := (by norm_num only : (0 : ℝ) < 663).trans_le hL
    rw [gaussianCutoff_eq_quadratic hL]
    field_simp [hpos.ne']
  change gaussianWitnessCutoff a / a ^ 2 < gaussianWitnessCutoff b / b ^ 2
  rw [ratio ha, ratio hb]
  have he :=
    Real.exp_le_exp.mpr
      (neg_le_neg
        (pow_le_pow_left₀ (div_nonneg ha₀.le (by norm_num only))
          (div_le_div_of_nonneg_right hab.le (by norm_num only : (0 : ℝ) ≤ 11000)) 2))
  have hd := div_lt_div_of_pos_left (Real.exp_pos (-(b / 11000) ^ 2)) ha₀ hab
  have h := hd.trans_le (div_le_div_of_nonneg_right he ha₀.le)
  linarith only [h]

/-- A strict ratio comparison implies a strict comparison of the full cutoffs,
since the quarter-square cutoff exceeds two on the range in question. -/
private theorem cutoff_lt_of_ratio {c L : ℝ} (hL : 663 ≤ L) (hc : 1 / 4 ≤ c)
    (h : c < gaussianWitnessCutoff L / L ^ 2) : max 2 (c * L ^ 2) < gaussianWitnessCutoff L := by
  have hpos : 0 < L := (by norm_num only : (0 : ℝ) < 663).trans_le hL
  have hp := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 663) hL 2
  have htwo : (2 : ℝ) ≤ (1 / 4) * L ^ 2 := by linarith only [hp]
  rw [max_eq_right (htwo.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg L)))]
  exact (lt_div_iff₀ (sq_pos_of_pos hpos)).mp h

/-- At a join, use the cell ending at the join, so the selected cell begins strictly
before the logarithm. This preserves strict improvement even at the joins. -/
private theorem compressed_cover_strict {L : ℝ} (hL : 663 < L) (k : ℕ) (hk : k < 166)
    (hR : L ≤ gaussianCompressedRight ⟨k, hk⟩) :
    ∃ i, gaussianCompressedLeft i < L ∧ L ≤ gaussianCompressedRight i := by
  induction k with
  | zero =>
    refine ⟨⟨0, hk⟩, ?_, hR⟩
    change ((663 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < L
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hL
  | succ k ih =>
    have hk' : k < 165 := Nat.lt_of_succ_lt_succ hk
    by_cases h : L ≤ gaussianCompressedRight ⟨k, hk'.trans (by decide +kernel)⟩
    · exact ih _ h
    · exact ⟨⟨k + 1, hk⟩, (compressed_join k hk') ▸ lt_of_not_ge h, hR⟩

/-- The compressed bound is strictly better than the Gaussian cutoff after the left
endpoint of its cell. The original cell certificate is evaluated at that left endpoint. -/
private theorem compressed_cutoff_lt {L : ℝ} {i : Fin 166} (hL : gaussianCompressedLeft i < L) :
    max 2 ((mrCompressedCoefficient i : ℝ) * L ^ 2) < gaussianWitnessCutoff L := by
  let A := gaussianCompressedLeft i
  have hm : rowAt i ∈ rows := List.get_mem rows _
  have hv := of_decide_eq_true (List.all_eq_true.mp rows_valid _ hm)
  have hA : 663 ≤ A := by
    change (663 : ℝ) ≤ (rowAt i).leftNum / ((rowAt i).leftDen : ℝ)
    exact (le_div_iff₀ (Nat.cast_pos.mpr hv.1)).mpr (by exact_mod_cast hv.2.2.2.1)
  have hpos : 0 < A := (by norm_num only : (0 : ℝ) < 663).trans_le hA
  have hcut := gaussian_compressed_cutoff i (le_refl A)
  rw [show gaussianCompressedScale i * A / 2 = gaussianCompressedScale i / 2 * A by ring, mul_pow, ←
    compressed_coeff_cast] at hcut
  have h₁ := (le_div_iff₀ (sq_pos_of_pos hpos)).mpr hcut
  exact
    cutoff_lt_of_ratio (hA.trans hL.le) (compressed_quarter_le i)
      (h₁.trans_lt (gaussian_ratio_strict hA (hA.trans hL.le) hL))

/-- A rational Taylor lower bound for exp((A/11000)^2).
The bound uses nine nonnegative terms and is valid for all real A. -/
private def gaussianTaylor (A : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, ((A / 11000) ^ 2) ^ j / j.factorial

/-- A positive rational Gaussian comparison at a left endpoint transfers to the
real ratio at that endpoint. -/
private theorem ratio_lt_of_rational {c A : ℚ} (hc : c < 9090 / 33659) (hA : 663 ≤ A)
    (h : 53 / 4 < (9090 / 33659 - c) * A * gaussianTaylor A) :
    (c : ℝ) < gaussianWitnessCutoff (A : ℝ) / (A : ℝ) ^ 2 := by
  have hA' : 663 ≤ (A : ℝ) := (Rat.cast_le (K := ℝ)).mpr hA
  have hA₀ : 0 < (A : ℝ) := (by norm_num only : (0 : ℝ) < 663).trans_le hA'
  have hc' : (c : ℝ) < 9090 / 33659 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hc
  have h' : (53 / 4 : ℝ) < (9090 / 33659 - (c : ℝ)) * (A : ℝ) * (gaussianTaylor A : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_mul] using
      (Rat.cast_lt (K := ℝ)).mpr h
  let x := ((A : ℝ) / 11000) ^ 2
  have he : (gaussianTaylor A : ℝ) ≤ Real.exp x := by
    simpa only [gaussianTaylor, Rat.cast_sum, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_natCast, x] using Real.sum_le_exp_of_nonneg (sq_nonneg ((A : ℝ) / 11000)) 9
  have hd :=
    (div_lt_iff₀ (Real.exp_pos x)).mpr
      (h'.trans_le (mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hc'.le) hA₀.le)))
  rw [div_eq_mul_inv, ← Real.exp_neg] at hd
  apply (lt_div_iff₀ (sq_pos_of_pos hA₀)).mpr
  rw [gaussianCutoff_eq_quadratic hA']
  have hm := mul_lt_mul_of_pos_left hd hA₀
  change
    (A : ℝ) * (53 / 4 * Real.exp (-(((A : ℝ) / 11000) ^ 2))) <
      (A : ℝ) * ((9090 / 33659 - (c : ℝ)) * (A : ℝ)) at hm
  nlinarith only [hm]

/-- The chosen joins for K131's two affine radii. A join belongs to the interval
on its left. The split at 8000 is the change of the certified affine radius. -/
private def affineKnot (i : Fin 48) : ℚ :=
  ![2263.75, 2266.75, 2270, 2273.5, 2277.5, 2281.75, 2286.5, 2291.75, 2297.5, 2303.75, 2310.5, 2318,
      2326.25, 2335.25, 2345.25, 2356.25, 2368.25, 2381.5, 2396.25, 2412.5, 2430.5, 2450.5, 2472.75,
      2497.75, 2525.5, 2556.75, 2592, 2631.75, 2677, 2728.75, 2788.25, 2857, 2937.25, 3031.75,
      3144.25, 3280.25, 3447.5, 3658, 3930.5, 4297.25, 4818.5, 5621.5, 7032.25, 8000, 8515.75,
      9727.75, 13345.5, 14000]
    i

/-- The inclusive logarithmic endpoint for the indexed affine coefficient. -/
public def mrAffineEndpoint (i : Fin 47) : ℚ :=
  affineKnot i.succ

/-- The intercept of the K131 radius at this endpoint. -/
private def affineIntercept (U : ℚ) : ℚ :=
  if U ≤ 8000 then 123 / 10 else 8

/-- The rational squared normalized K131 radius at the right endpoint of a step. -/
public def mrAffineCoefficient (i : Fin 47) : ℚ :=
  (519674 / 1000000 - affineIntercept (mrAffineEndpoint i) / mrAffineEndpoint i) ^ 2

/-- The rational checks give the bounds and strict comparison at the left side
of each affine step. They also give a common lower bound for the coefficients. -/
private theorem affine_checked :
    ∀ i : Fin 47,
      let A := affineKnot i.castSucc
      let U := mrAffineEndpoint i
      let c := mrAffineCoefficient i
      2263.75 ≤ A ∧
        A ≤ U ∧
        U ≤ 14000 ∧
        0.2644434 ≤ c ∧ c ≤ 0.27 ∧ 53 / 4 < (9090 / 33659 - c) * A * gaussianTaylor A := by
  decide +kernel

/-- The normalized affine radius grows with the logarithm and decreases with its
intercept, so the endpoint coefficient bounds all preceding admitted radii. -/
private theorem affine_radius_le {L U d b : ℝ} (hL : 9055 / 4 ≤ L) (hU : L ≤ U) (hb : 0 ≤ b)
    (hbd : b ≤ d) (hd : d ≤ 123 / 10) :
    (519674 / 1000000 * L - d) ^ 2 ≤ (519674 / 1000000 - b / U) ^ 2 * L ^ 2 := by
  have hL₀ : 0 < L := (by norm_num only : (0 : ℝ) < 9055 / 4).trans_le hL
  have hquot := (div_le_div_of_nonneg_left hb hL₀ hU).trans (div_le_div_of_nonneg_right hbd hL₀.le)
  have hnonneg : 0 ≤ 519674 / 1000000 - d / L := by
    have h :=
      (div_le_div_of_nonneg_right hd hL₀.le).trans
        (div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 123 / 10)
          (by norm_num only : (0 : ℝ) < 9055 / 4) hL)
    linarith only [h]
  rw [show (519674 / 1000000 : ℝ) * L - d = (519674 / 1000000 - d / L) * L by
      rw [sub_mul, div_mul_cancel₀ _ hL₀.ne'],
    mul_pow]
  exact
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg (sub_le_sub_left hquot _) 2) (sq_nonneg _)

/-- Cast the rational affine coefficient to the real radius comparison. -/
private theorem affine_coeff_cast (i : Fin 47) :
    (mrAffineCoefficient i : ℝ) =
      (519674 / 1000000 - (affineIntercept (mrAffineEndpoint i) : ℝ) / (mrAffineEndpoint i : ℝ)) ^
        2 := by
  simp only [mrAffineCoefficient, Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]

/-- Across the first affine range, either certified intercept at the eventual endpoint
fits below the intercept used by the bridge. -/
private theorem affine_bridge_le (i : Fin 47) {L : ℝ} (hL : 9055 / 4 ≤ L)
    (hU : L ≤ (mrAffineEndpoint i : ℝ)) :
    gaussianBridgeScale L ^ 2 ≤ (mrAffineCoefficient i : ℝ) * L ^ 2 := by
  rw [gaussianBridgeScale, affine_coeff_cast]
  apply affine_radius_le hL hU _ _ (le_refl _)
  · unfold affineIntercept
    split <;> norm_num only [Rat.cast_div, Rat.cast_ofNat]
  · unfold affineIntercept
    split <;> norm_num only [Rat.cast_div, Rat.cast_ofNat]

/-- Past 8000, the eventual endpoint uses the tail intercept and the tail radius
fits below the endpoint coefficient. -/
private theorem affine_tail_le (i : Fin 47) {L : ℝ} (hL : 8000 < L)
    (hU : L ≤ (mrAffineEndpoint i : ℝ)) :
    gaussianK131TailScale L ^ 2 ≤ (mrAffineCoefficient i : ℝ) * L ^ 2 := by
  have he : (8000 : ℚ) < mrAffineEndpoint i := (Rat.cast_lt (K := ℝ)).mp (hL.trans_le hU)
  rw [gaussianK131TailScale, affine_coeff_cast, affineIntercept, ite_eq_right (not_le.mpr he),
    Rat.cast_ofNat]
  exact
    affine_radius_le ((by norm_num only : (9055 / 4 : ℝ) ≤ 8000).trans hL.le) hU (by norm_num only)
      le_rfl (by norm_num only)

/-- The affine coefficients dominate the final compressed coefficient and all affine
radii used before their endpoints. -/
private theorem affine_uniform_witness (i : Fin 47) {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : 679.09025 < Real.log n) (hU : Real.log n ≤ (mrAffineEndpoint i : ℝ)) :
    HasRejectingPrime n ((mrAffineCoefficient i : ℝ) * Real.log n ^ 2) := by
  by_cases hb : Real.log n ≤ 9055 / 4
  · have hEnd : mrCompressedEndpoint 165 = 9055 / 4 := by decide +kernel
    have hBase : mrCompressedCoefficient 165 ≤ 0.2644434 := by decide +kernel
    have hU' : Real.log n ≤ (mrCompressedEndpoint 165 : ℝ) := by
      simpa only [hEnd, Rat.cast_div, Rat.cast_ofNat] using hb
    exact
      (compressed_uniform_witness 165 hn ho hu hGRH hL hU').mono
        (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K := ℝ)).mpr (hBase.trans (affine_checked i).2.2.2.1)) (sq_nonneg _))
  by_cases ht : Real.log n ≤ 8000
  · have hl := (lt_of_not_ge hb).le
    exact (uniform_k131_gaussian_witness hn ho hu hGRH ⟨hl, ht⟩).mono (affine_bridge_le i hl hU)
  have hU' : Real.log n ≤ 42410 :=
    hU.trans (((Rat.cast_le (K := ℝ)).mpr (affine_checked i).2.2.1).trans (by norm_num only))
  have hl := lt_of_not_ge ht
  exact (uniform_k131_tail_affine_witness hn ho hu hGRH ⟨hl.le, hU'⟩).mono (affine_tail_le i hl hU)

/-- Under GRH, each affine coefficient gives a prime witness through the corresponding
inclusive endpoint, including all earlier compressed and affine intervals. -/
public theorem mr_affine_prefix (i : Fin 47) :
    MRPrefixBound (mrAffineCoefficient i) (mrAffineEndpoint i) := by
  have hq : (1 / 4 : ℚ) ≤ 0.2644434 := by decide +kernel
  have hq' : (1 / 4 : ℝ) ≤ mrAffineCoefficient i := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (hq.trans (affine_checked i).2.2.2.1)
  exact
    @prefix_of_uniform (mrAffineCoefficient i) (mrAffineEndpoint i) hq' (affine_uniform_witness i)

/-- Find the interval ending at or after L using the first upper endpoint
that contains it. No monotonicity assumption is required for this endpoint argument. -/
private theorem adjacent_cover {m : ℕ} (edge : Fin (m + 1) → ℝ) {L : ℝ} (hL : edge 0 < L)
    (k : Fin (m + 1)) (hU : L ≤ edge k) : ∃ i : Fin m, edge i.castSucc < L ∧ L ≤ edge i.succ := by
  induction k using Fin.induction with
  | zero => exact (not_lt_of_ge hU hL).elim
  | succ i ih =>
    by_cases hi : L ≤ edge i.castSucc
    · exact ih hi
    · exact ⟨i, lt_of_not_ge hi, hU⟩

/-- The affine step is already below Gaussian at its left endpoint, and monotonicity
of the Gaussian ratio keeps it below throughout the interval. -/
private theorem affine_cutoff_lt (i : Fin 47) {L : ℝ} (hL : (affineKnot i.castSucc : ℝ) ≤ L) :
    max 2 ((mrAffineCoefficient i : ℝ) * L ^ 2) < gaussianWitnessCutoff L := by
  have h := affine_checked i
  have hA : (663 : ℚ) ≤ affineKnot i.castSucc := (by decide +kernel : (663 : ℚ) ≤ 2263.75).trans h.1
  have hc : mrAffineCoefficient i < 9090 / 33659 := h.2.2.2.2.1.trans_lt (by decide +kernel)
  have hr := ratio_lt_of_rational hc hA h.2.2.2.2.2
  have hA' : 663 ≤ (affineKnot i.castSucc : ℝ) := (Rat.cast_le (K := ℝ)).mpr hA
  have hq : (1 / 4 : ℝ) ≤ mrAffineCoefficient i := by
    have hq' : (1 / 4 : ℚ) ≤ 0.2644434 := by decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (hq'.trans h.2.2.2.1)
  exact
    cutoff_lt_of_ratio (hA'.trans hL) hq
      (hr.trans_le (gaussianCutoff_ratio_mono hA' (hA'.trans hL) hL))

/-- Transfer a checked strict comparison at a rational left endpoint to every later
logarithm, using the increasing Gaussian ratio. -/
private theorem cutoff_lt_after {A c : ℚ} {L : ℝ} (hL : (A : ℝ) ≤ L) (hA : 663 ≤ A) (hq : 1 / 4 ≤ c)
    (hc : c < 9090 / 33659) (h : 53 / 4 < (9090 / 33659 - c) * A * gaussianTaylor A) :
    max 2 ((c : ℝ) * L ^ 2) < gaussianWitnessCutoff L := by
  have hA' : 663 ≤ (A : ℝ) := (Rat.cast_le (K := ℝ)).mpr hA
  have hq' : (1 / 4 : ℝ) ≤ (c : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq
  exact
    cutoff_lt_of_ratio (hA'.trans hL) hq'
      ((ratio_lt_of_rational hc hA h).trans_le (gaussianCutoff_ratio_mono hA' (hA'.trans hL) hL))

/-- The upper endpoint quadratics from the refined spline are strictly below Gaussian
throughout the final part of the range. A single comparison at 245354 also bounds
all smaller coefficients used there. -/
private theorem refined_cutoff_lt {c : ℚ} {L : ℝ} (hL : 245354 ≤ L) (hc : c ≤ 0.27006127589021) :
    max 2 ((c : ℝ) * L ^ 2) < gaussianWitnessCutoff L := by
  have hL' : ((245354 : ℚ) : ℝ) ≤ L := by simpa only [Rat.cast_ofNat] using hL
  have hmul := mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr hc) (sq_nonneg L)
  apply lt_of_le_of_lt (max_le_max_left (2 : ℝ) hmul)
  exact
    cutoff_lt_after (c := 0.27006127589021) hL' (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- Lift a strict quadratic witness for log at least eight to a prefix bound,
using the quarter bound for smaller inputs. -/
private theorem prefix_of_strict {c U : ℚ} (hq : (1 / 4 : ℝ) ≤ c)
    (hw :
      ∀ {n : ℕ},
        1 < n →
          Odd n →
          ¬n.Prime →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          8 ≤ Real.log n →
          Real.log n ≤ (U : ℝ) →
          ∃ p : ℕ,
            p.Prime ∧
              (p : ℝ) < (c : ℝ) * Real.log n ^ 2 ∧
              ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n)) :
    MRPrefixBound c U := by
  intro n hn ho hc hGRH hU
  by_cases hL : 8 ≤ Real.log n
  · obtain ⟨p, hp, hb, hh⟩ := hw hn ho hc hGRH hL hU
    exact ⟨p, hp, hb.le.trans (le_max_right _ _), hh⟩
  have hlo : Real.log n ≤ 679.09025 := (lt_of_not_ge hL).le.trans (by norm_num only)
  exact
    (quarter_witness_to67909025 hn ho hc hGRH hlo).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right hq (sq_nonneg _)))

/-- The upper envelope has a certified quadratic prefix strictly below the Gaussian
cutoff at every logarithm from 663 onward. At the short logarithms use the quarter bound,
the compressed cells and affine K131 radii cover the middle, and the spline bounds cover
the finite ranges above coefficient 0.27 and the remaining half-line. -/
public theorem exists_mr_prefix_lt_gaussian {L : ℝ} (hL : 663 ≤ L) :
    ∃ c U : ℚ,
      L ≤ (U : ℝ) ∧ MRPrefixBound c U ∧ max 2 ((c : ℝ) * L ^ 2) < gaussianWitnessCutoff L := by
  by_cases hq : L ≤ 679.09025
  · refine ⟨1 / 4, 679.09025, ?_, ?_, ?_⟩
    · simpa only [Rat.cast_ofScientific] using hq
    · intro n hn ho hc hGRH hU
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        quarter_witness_to67909025 hn ho hc hGRH (by simpa only [Rat.cast_ofScientific] using hU)
    · exact
        cutoff_lt_after (A := 663) (by simpa only [Rat.cast_ofNat] using hL) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases hp : L ≤ 9055 / 4
  · have he : mrCompressedEndpoint 165 = 9055 / 4 := by decide +kernel
    have hp' : L ≤ gaussianCompressedRight 165 := by
      rw [← compressed_end_cast, he, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
      exact hp
    obtain ⟨i, hi, hU⟩ :=
      compressed_cover_strict
        ((by norm_num only : (663 : ℝ) ≤ 679.09025).trans_lt (lt_of_not_ge hq)) 165
        (by decide +kernel) hp'
    exact
      ⟨mrCompressedCoefficient i, mrCompressedEndpoint i, hU.trans_eq (compressed_end_cast i).symm,
        mr_compressed_prefix i, compressed_cutoff_lt hi⟩
  by_cases ha : L ≤ 14000
  · have hFirst : affineKnot 0 = 2263.75 := by decide +kernel
    have hLast : affineKnot (Fin.last 47) = 14000 := by decide +kernel
    have hlo : ((affineKnot 0 : ℚ) : ℝ) < L := by
      rw [hFirst, Rat.cast_ofScientific]
      linarith only [lt_of_not_ge hp]
    have hhi : L ≤ (affineKnot (Fin.last 47) : ℝ) := by simpa only [hLast, Rat.cast_ofNat] using ha
    obtain ⟨i, hi, hU⟩ := adjacent_cover (fun k ↦ (affineKnot k : ℝ)) hlo (Fin.last 47) hhi
    exact
      ⟨mrAffineCoefficient i, mrAffineEndpoint i, hU, mr_affine_prefix i, affine_cutoff_lt i hi.le⟩
  by_cases h₁ : L ≤ 59637
  · refine ⟨0.269866, 59637, ?_, ?_, ?_⟩
    · simpa only [Rat.cast_ofNat] using h₁
    · intro n hn ho hc hGRH hU
      convert witness_269866_to59637 hn ho hc hGRH (by simpa only [Rat.cast_ofNat] using hU) using 1
      norm_num only [Rat.cast_ofScientific]
    · exact
        cutoff_lt_after (A := 14000) (by simpa only [Rat.cast_ofNat] using (lt_of_not_ge ha).le)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h₂ : L ≤ 245354
  · refine ⟨0.27, 245354, ?_, ?_, ?_⟩
    · simpa only [Rat.cast_ofNat] using h₂
    · intro n hn ho hc hGRH hU
      have hw := witness_2699999999_to245354 hn ho hc hGRH (by simpa only [Rat.cast_ofNat] using hU)
      rw [Rat.cast_ofScientific]
      exact
        hw.mono (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
    · exact
        cutoff_lt_after (A := 59637) (by simpa only [Rat.cast_ofNat] using (lt_of_not_ge h₁).le)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have href := (lt_of_not_ge h₂).le
  by_cases h₃ : L ≤ 67150000
  · refine ⟨0.270061, 67150000, ?_, ?_, refined_cutoff_lt href (by decide +kernel)⟩
    · simpa only [Rat.cast_ofNat] using h₃
    · refine
        prefix_of_strict (c := 0.270061) (U := 67150000) (by norm_num only [Rat.cast_ofScientific])
          ?_
      intro n hn ho hc hGRH hL hU
      rw [Rat.cast_ofScientific]
      apply refined_finite_270061 hGRH hn ho hc hL
      norm_num only [Rat.cast_ofNat] at hU ⊢
      exact hU
  by_cases h₄ : L ≤ 241000000
  · refine ⟨0.2700612, 241000000, ?_, ?_, refined_cutoff_lt href (by decide +kernel)⟩
    · simpa only [Rat.cast_ofNat] using h₄
    · refine
        prefix_of_strict (c := 0.2700612) (U := 241000000)
          (by norm_num only [Rat.cast_ofScientific]) ?_
      intro n hn ho hc hGRH hL hU
      rw [Rat.cast_ofScientific]
      apply refined_finite_2700612 hGRH hn ho hc hL
      norm_num only [Rat.cast_ofNat] at hU ⊢
      exact hU
  by_cases h₅ : L ≤ 1700000000000
  · refine ⟨0.2700612758898, 1700000000000, ?_, ?_, refined_cutoff_lt href (by decide +kernel)⟩
    · simpa only [Rat.cast_ofNat] using h₅
    · refine
        prefix_of_strict (c := 0.2700612758898) (U := 1700000000000)
          (by norm_num only [Rat.cast_ofScientific]) ?_
      intro n hn ho hc hGRH hL hU
      rw [Rat.cast_ofScientific]
      apply refined_finite_2700612758898 hGRH hn ho hc hL
      norm_num only [Rat.cast_ofNat] at hU ⊢
      exact hU
  obtain ⟨U, hU⟩ := exists_rat_gt L
  refine ⟨0.27006127589021, U, hU.le, ?_, refined_cutoff_lt href le_rfl⟩
  refine
    prefix_of_strict (c := 0.27006127589021) (U := U) (by norm_num only [Rat.cast_ofScientific]) ?_
  intro n hn ho hc hGRH hnL _
  rw [Rat.cast_ofScientific]
  exact refined_global_witness_27006127589021 hGRH hn ho hc hnL

/-- Normalize a candidate rejecting base by the squared logarithm of its input. -/
private noncomputable def witnessRatio (n p : ℕ) : ℝ :=
  (p : ℝ) / Real.log n ^ 2

/-- Bound the natural input of a quarter-prefix witness without evaluating the ceiling. -/
private theorem quarter_input_le {n : ℕ} (hn : 1 < n) (hU : Real.log n ≤ 679.09025) :
    n ≤ ⌈Real.exp (679.09025 : ℝ)⌉₊ := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have he := Real.exp_le_exp.mpr hU
  rw [Real.exp_log hp] at he
  exact Nat.cast_le.mp (he.trans (Nat.le_ceil _))

/-- A real witness at most the quarter cutoff is among the finitely many candidate bases. -/
private theorem quarter_base_le {n p : ℕ} (hn : 1 < n) (hU : Real.log n ≤ 679.09025)
    (hp : (p : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2) : p ≤ 115600 := by
  have hlog : Real.log n ≤ 680 := hU.trans (by norm_num only)
  have hsq := pow_le_pow_left₀ (Real.log_pos (Nat.one_lt_cast.mpr hn)).le hlog 2
  have hb : (p : ℝ) ≤ (115600 : ℕ) := by
    norm_num only [Nat.cast_ofNat]
    linarith only [hp, hsq]
  exact Nat.cast_le.mp hb

/-- Every ratio below one quarter in a finite set admits a common rational upper bound
strictly below one quarter. Inserting zero also covers the empty set. -/
private theorem exists_rat_cap (s : Finset ℝ) (h : ∀ x ∈ s, x < (1 / 4 : ℝ)) :
    ∃ c : ℚ, (c : ℝ) < 1 / 4 ∧ ∀ x ∈ s, x ≤ (c : ℝ) := by
  classical
  have hs : (insert 0 s).Nonempty := ⟨0, Finset.mem_insert_self 0 s⟩
  have hmax :=
    (Finset.max'_lt_iff (insert 0 s) hs).mpr fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun he ↦ he.symm ▸ (by norm_num only)) (h x)
  obtain ⟨c, hc, hq⟩ := exists_rat_btwn hmax
  exact ⟨c, hq, fun x hx ↦ ((insert 0 s).le_max' x (Finset.mem_insert_of_mem hx)).trans hc.le⟩

/-- Transcendence makes the normalized quarter-square bound on a natural base strict. -/
private theorem witness_ratio_lt_quarter {n p : ℕ} (hn : 1 < n)
    (hb : (p : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2) : witnessRatio n p < 1 / 4 := by
  have hne := rat_log_sq_ne_nat hn (c := 1 / 4) (by norm_num only) p
  have hne' : (1 / 4 : ℝ) * Real.log n ^ 2 ≠ (p : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hne
  exact
    (div_lt_iff₀ (sq_pos_of_pos (Real.log_pos (Nat.one_lt_cast.mpr hn)))).mpr
      (lt_of_le_of_ne hb hne'.symm)

/-- For the entire prefix through log 679.09025 there is a rational coefficient
strictly below one quarter. Take a rational upper bound for the finitely many candidate
witness ratios that are strictly below one quarter, without enumerating them. -/
public theorem exists_prefix_lt_quarter : ∃ c : ℚ, (c : ℝ) < 1 / 4 ∧ MRPrefixBound c 679.09025 := by
  classical
  let pairs := (Finset.range (⌈Real.exp (679.09025 : ℝ)⌉₊ + 1)).product (Finset.range (115600 + 1))
  let ratios := (pairs.image fun z ↦ witnessRatio z.1 z.2).filter (· < 1 / 4)
  obtain ⟨c, hc, hratios⟩ := exists_rat_cap ratios fun _ h ↦ (Finset.mem_filter.mp h).2
  refine ⟨c, hc, ?_⟩
  intro n hn ho hnp hGRH hU
  have hU' : Real.log n ≤ 679.09025 := by simpa only [Rat.cast_ofScientific] using hU
  obtain ⟨p, hp, hb, hf⟩ := quarter_witness_to67909025 hn ho hnp hGRH hU'
  refine ⟨p, hp, ?_, hf⟩
  rcases le_max_iff.mp hb with htwo | hquarter
  · exact htwo.trans (le_max_left _ _)
  · have hmem : (n, p) ∈ pairs :=
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (quarter_input_le hn hU')),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (quarter_base_le hn hU' hquarter))⟩
    have hr :=
      hratios _
        (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hmem, witness_ratio_lt_quarter hn hquarter⟩)
    exact
      ((div_le_iff₀ (sq_pos_of_pos (Real.log_pos (Nat.one_lt_cast.mpr hn)))).mp hr).trans
        (le_max_right _ _)

/-- At a logarithm of at least eight the quarter term exceeds both two and any smaller
quadratic coefficient, so such a coefficient improves the Gaussian cutoff. -/
private theorem cutoff_lt_gaussian_of_lt_quarter {c L : ℝ} (hc : c < 1 / 4) (hL : 8 ≤ L) :
    max 2 (c * L ^ 2) < gaussianWitnessCutoff L := by
  have hL₀ : 0 < L := (by norm_num only : (0 : ℝ) < 8).trans_le hL
  have ht : (2 : ℝ) < 1 / 4 * L ^ 2 := by
    have hz := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 8) hL 2
    linarith only [hz]
  exact
    (max_lt ht (mul_lt_mul_of_pos_right hc (sq_pos_of_pos hL₀))).trans_le
      ((le_max_left _ _).trans (le_max_right _ _))

/-- For every real log input at least eight, a rational coefficient and an inclusive
endpoint give a GRH witness cutoff strictly below the Gaussian cutoff at that input.
The uniform subquarter coefficient supplies the bounded low range. -/
public theorem exists_prefix_lt_gaussian_from_eight {L : ℝ} (hL : 8 ≤ L) :
    ∃ c U : ℚ,
      L ≤ (U : ℝ) ∧ MRPrefixBound c U ∧ max 2 ((c : ℝ) * L ^ 2) < gaussianWitnessCutoff L := by
  by_cases h : L ≤ 679.09025
  · obtain ⟨c, hc, hb⟩ := exists_prefix_lt_quarter
    exact
      ⟨c, 679.09025, by simpa only [Rat.cast_ofScientific] using h, hb,
        cutoff_lt_gaussian_of_lt_quarter hc hL⟩
  have h663 : (663 : ℝ) ≤ 679.09025 := by norm_num only
  exact exists_mr_prefix_lt_gaussian (h663.trans (le_of_not_ge h))

end PseudoPrime.PrimeTestBounds.MillerRabin
