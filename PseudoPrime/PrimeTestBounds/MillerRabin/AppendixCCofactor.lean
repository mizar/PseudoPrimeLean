/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCPairKernel
public import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltParameters
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Appendix C: cofactor consequences of the single-pair estimate -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The quotient determined by the largest Korselt divisor of an ordered
triple is positive, and its logarithm bounds the pair conductor. -/
theorem korselt_log_pair_lt {p q r : ℕ} (hp : 1 < p) (hpq : p < q) (hqr : q < r) (hr : r.Prime)
    (hdiv : r - 1 ∣ p * q * r - 1) :
    let k := (p * q - 1) / (r - 1)
    1 < k ∧ Real.log (p * q : ℝ) < (Real.log (p * q * r : ℝ) + Real.log (k : ℝ)) / 2 := by
  obtain ⟨k, hk, _, he⟩ := korselt_parameter_exists hp hpq hqr hdiv
  have hq := hp.trans hpq
  have hr1 := hq.trans hqr
  have hprod : 1 ≤ p * q := Nat.mul_pos hp.le hq.le
  have hre : k * (r - 1) + 1 = p * q := he ▸ Nat.sub_add_cancel hprod
  have hk1 : 1 < k := by
    refine lt_of_le_of_ne hk ?_
    intro h
    have heq : p * q = r := by simpa only [← h, one_mul, Nat.sub_add_cancel hr1.le] using hre.symm
    exact Nat.not_prime_of_mul_eq heq hp.ne' hq.ne' hr
  have hd : (p * q - 1) / (r - 1) = k := by
    rw [← he, Nat.mul_div_cancel _ (Nat.sub_pos_iff_lt.mpr hr1)]
  dsimp only
  rw [hd]
  refine ⟨hk1, ?_⟩
  have hs : p * q < r * k := by
    have hm : k * r = k * (r - 1) + k := by
      calc
        _ = k * ((r - 1) + 1) := congrArg (k * ·) (Nat.sub_add_cancel hr1.le).symm
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    rw [← hre, Nat.mul_comm r, hm]
    exact Nat.add_lt_add_left hk1 _
  have hpos : 0 < (p * q : ℝ) := by exact_mod_cast hprod
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hk1)
  have hnpos : 0 < (p * q * r : ℝ) := mul_pos hpos (Nat.cast_pos.mpr (zero_lt_one.trans hr1))
  have hs' : (p : ℝ) * q < (r : ℝ) * k := by exact_mod_cast hs
  have hs2 : ((p * q : ℝ) ^ 2) < (p * q * r : ℝ) * k := by
    rw [pow_two, mul_assoc (p * q : ℝ) (r : ℝ) (k : ℝ)]
    exact mul_lt_mul_of_pos_left hs' hpos
  have hl := Real.log_lt_log (sq_pos_of_pos hpos) hs2
  rw [Real.log_pow, Real.log_mul hnpos.ne' hkpos.ne', Nat.cast_ofNat] at hl
  linarith only [hl]

/-- The unnormalized error from the two single-pair estimates. The
prime-side term keeps the actual squared logarithmic cutoff. -/
@[expose]
noncomputable def pairKernelError (c L : ℝ) : ℝ :=
  50000000000 + 6000000000 * (Real.log (c * L ^ 2) + 219 / 200) ^ 2 / (8 * Real.pi)

private def pairCofactorTaylor (t : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 32, t ^ j / (j.factorial : ℚ)

private theorem pair_log_ten_le : Real.log 10 ≤ (2.302586 : ℝ) := by
  have h : (10 : ℚ) ≤ pairCofactorTaylor 2.302586 := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simp only [pairCofactorTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat] at hc
  have he := hc.trans (Real.sum_le_exp_of_nonneg (by norm_num only) 32)
  simpa only [Real.log_exp, Rat.cast_ofScientific] using
    Real.log_le_log (by norm_num only : (0 : ℝ) < 10) he

private theorem pair_log_coeff_le {c : ℝ} (hc : 0 < c) (hu : c ≤ 0.2700613) :
    Real.log c ≤ -(13 / 10 : ℝ) := by
  have h :
    pairCofactorTaylor (13 / 10) + (13 / 10 : ℚ) ^ 32 / ((32 : ℕ).factorial : ℚ) * 2 ≤
      (37 / 10 : ℚ) := by
    decide +kernel
  have hc' := (Rat.cast_le (K := ℝ)).mpr h
  simp only [pairCofactorTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul] at hc'
  have he :=
    (Analysis.exp_le_taylor_add_two_next (n := 32) (by norm_num only) (by norm_num only)).trans hc'
  have hi := (inv_le_inv₀ (by norm_num only : (0 : ℝ) < 37 / 10) (Real.exp_pos (13 / 10))).mpr he
  have hle : c ≤ Real.exp (-(13 / 10 : ℝ)) := by
    rw [Real.exp_neg]
    exact hu.trans ((by norm_num only : (0.2700613 : ℝ) ≤ (37 / 10 : ℝ)⁻¹).trans hi)
  simpa only [Real.log_exp] using Real.log_le_log hc hle

private theorem pair_log_cutoff_le {c L : ℝ} (hc : 0 < c) (hu : c ≤ 0.2700613)
    (hL : (10 : ℝ) ^ 18 ≤ L) : Real.log (c * L ^ 2) + 219 / 200 ≤ 82.7 * √(L / (10 : ℝ) ^ 18) := by
  let L₀ : ℝ := 10 ^ 18
  have hLp : 0 < L₀ := by norm_num only [L₀]
  have hL' : L₀ ≤ L := hL
  have hpos := hLp.trans_le hL'
  have hx : 0 < L / L₀ := div_pos hpos hLp
  have hr : 1 ≤ √(L / L₀) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hLp).mpr hL')
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le, Real.log_div hpos.ne' hLp.ne'] at hl
  have h0 : Real.log L₀ ≤ 18 * (2.302586 : ℝ) := by
    dsimp only [L₀]
    rw [Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left pair_log_ten_le (by norm_num only)
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hpos.ne'), Real.log_pow, Nat.cast_ofNat]
  linarith only [pair_log_coeff_le hc hu, hl, h0, hr]

/-- For all cutoffs in the Appendix C range above the entry height,
twice the error divided by the height is bounded by a fixed rational.
The logarithm grows at most like the square root of the height ratio. -/
theorem pair_kernel_error_le {c L : ℝ} (hc : 1 / 4 ≤ c) (hu : c ≤ 0.2700613)
    (hL : (10 : ℝ) ^ 18 ≤ L) : 2 * pairKernelError c L ≤ (2114587 / 628000000000 : ℝ) * L := by
  have hp : 0 < L := (by norm_num only : (0 : ℝ) < 10 ^ 18).trans_le hL
  have hcp : 0 < c := (by norm_num only : (0 : ℝ) < 1 / 4).trans_le hc
  have hX : 1 ≤ c * L ^ 2 := by
    have hL2 : (2 : ℝ) ≤ L := (by norm_num only : (2 : ℝ) ≤ 10 ^ 18).trans hL
    have hpow := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2) hL2 2
    exact
      (by norm_num only : (1 : ℝ) ≤ (1 / 4) * 2 ^ 2).trans
        (mul_le_mul hc hpow (by norm_num only) hcp.le)
  have hs : 0 ≤ Real.log (c * L ^ 2) + 219 / 200 :=
    add_nonneg (Real.log_nonneg hX) (by norm_num only)
  have hsq := pow_le_pow_left₀ hs (pair_log_cutoff_le hcp hu hL) 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg hp.le (by norm_num only))] at hsq
  have hπ : (0 : ℝ) < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  have hterm :
    (6000000000 : ℝ) * (Real.log (c * L ^ 2) + 219 / 200) ^ 2 / (8 * Real.pi) ≤
      6000000000 * ((82.7 : ℝ) ^ 2 * (L / 10 ^ 18)) / (8 * 3.14) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num only)) hπ.le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num only)
          (mul_nonneg (sq_nonneg _) (div_nonneg hp.le (by norm_num only))))
        (by norm_num only) (mul_le_mul_of_nonneg_left Real.pi_gt_d2.le (by norm_num only)))
  have hconst : (2 : ℝ) * 50000000000 ≤ (1 / 10 ^ 7) * L := by
    calc
      _ = (1 / 10 ^ 7 : ℝ) * 10 ^ 18 := by norm_num only
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num only)
  rw [pairKernelError, mul_add]
  refine (add_le_add hconst (mul_le_mul_of_nonneg_left hterm (by norm_num only))).trans_eq ?_
  ring

/-- Convert the combined analytic single-pair estimate of Appendix C
into a strict cofactor bound. The analytic inequality is the input;
the quotient, normalization and uniform error bound are proved here. -/
theorem pair_cofactor_of_estimate {n p q r : ℕ} (hn : n = p * q * r) (hp : 1 < p) (hpq : p < q)
    (hqr : q < r) (hr : r.Prime) (hdiv : r - 1 ∣ n - 1) {c η : ℝ} (hc : 1 / 4 ≤ c)
    (hu : c ≤ 0.2700613) (hL : (10 : ℝ) ^ 18 ≤ Real.log n)
    (hη : 1 + η + 2114587 / 628000000000 < 2 * 1.146099189168735 * √c)
    (hPair :
      (pairKernelMass : ℝ) * pairKernelConstant * √(c * (Real.log n) ^ 2) ≤
        (pairKernelMass : ℝ) * Real.log ((p : ℝ) * q) + pairKernelError c (Real.log n)) :
    (n : ℝ) ^ η < (((p * q - 1) / (r - 1) : ℕ) : ℝ) := by
  let L := Real.log (n : ℝ)
  let k := (p * q - 1) / (r - 1)
  let N := (pairKernelMass : ℝ)
  let D : ℝ := 2114587 / 628000000000
  have hn' : (n : ℝ) = p * q * r := by exact_mod_cast hn
  have hdiv' : r - 1 ∣ p * q * r - 1 := hn ▸ hdiv
  obtain ⟨hk, hlog⟩ := korselt_log_pair_lt hp hpq hqr hr hdiv'
  rw [← hn'] at hlog
  change Real.log (p * q : ℝ) < (L + Real.log (k : ℝ)) / 2 at hlog
  have hLp : 0 < L := (by norm_num only : (0 : ℝ) < 10 ^ 18).trans_le hL
  have hc0 : 0 ≤ c := (by norm_num only : (0 : ℝ) ≤ 1 / 4).trans hc
  have hN : 1 < N := by
    simpa only [Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr pair_kernel_mass_gt_one
  have hNp := zero_lt_one.trans hN
  have hD : 0 ≤ D := by norm_num only [D]
  have hE : 2 * pairKernelError c L ≤ D * L := pair_kernel_error_le hc hu hL
  have hDN : D * L ≤ N * (D * L) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN.le (mul_nonneg hD hLp.le)
  have hS : √(c * L ^ 2) = √c * L := by rw [Real.sqrt_mul hc0, Real.sqrt_sq hLp.le]
  change
    N * pairKernelConstant * √(c * L ^ 2) ≤ N * Real.log (p * q : ℝ) + pairKernelError c L at hPair
  rw [hS] at hPair
  have hlogN := mul_lt_mul_of_pos_left hlog hNp
  have hnorm : N * (2 * pairKernelConstant * √c * L) < N * (L + Real.log (k : ℝ) + D * L) := by
    linarith only [hPair, hlogN, hE.trans hDN]
  have hbound := (mul_lt_mul_iff_of_pos_left hNp).mp hnorm
  have hcoeff : 1 + η + D < 2 * pairKernelConstant * √c :=
    hη.trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left pair_kernel_constant_lower.le (by norm_num only))
        (Real.sqrt_nonneg _))
  have hηL : Real.log (n : ℝ) * η < Real.log (k : ℝ) := by
    change L * η < _
    linarith only [mul_lt_mul_of_pos_right hcoeff hLp, hbound]
  have hnpos : 0 < (n : ℝ) := by
    rw [hn']
    exact
      mul_pos
        (mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hp))
          (Nat.cast_pos.mpr (zero_lt_one.trans (hp.trans hpq))))
        (Nat.cast_pos.mpr hr.pos)
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hk)
  change (n : ℝ) ^ η < (k : ℝ)
  rw [Real.rpow_def_of_pos hnpos, ← Real.exp_log hkpos]
  exact Real.exp_lt_exp.mpr hηL

/-- The four coefficient and cofactor-exponent pairs in Appendix C,
listed in the order of the paper. -/
@[expose]
def pairCounterexampleCutoff (i : Fin 4) : ℚ × ℚ :=
  (#[(0.25, 0.1460958), (0.27, 0.1910578), (0.27004, 0.1911460), (0.2700612, 0.1911928)] :
          Array (ℚ × ℚ))[i.val]?.getD
    (0, 0)

private def pairSqrtFloor (i : Fin 4) : ℚ :=
  (#[1 / 2, 0.519615242270, 0.519653730863, 0.519674128661] : Array ℚ)[i.val]?.getD 0

private theorem pair_cutoff_checked :
    ∀ i : Fin 4,
      1 / 4 ≤ (pairCounterexampleCutoff i).1 ∧
        (pairCounterexampleCutoff i).1 ≤ 0.2700613 ∧
        (pairSqrtFloor i) ^ 2 ≤ (pairCounterexampleCutoff i).1 ∧
        1 + (pairCounterexampleCutoff i).2 + 2114587 / 628000000000 <
          2 * 1.146099189168735 * pairSqrtFloor i := by
  decide +kernel

/-- All published coefficients are at least one quarter, so the analytic
support begins above the common height threshold. -/
theorem pair_cutoff_ge_quarter (i : Fin 4) :
    (1 : ℝ) / 4 ≤ ((pairCounterexampleCutoff i).1 : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr (pair_cutoff_checked i).1

/-- Each published cofactor exponent follows from the combined analytic
single-pair estimate at its corresponding cutoff. The four arithmetic
comparisons and the uniform height bound are part of the proof. -/
theorem pair_cofactor_cutoff {n p q r : ℕ} (hn : n = p * q * r) (hp : 1 < p) (hpq : p < q)
    (hqr : q < r) (hr : r.Prime) (hdiv : r - 1 ∣ n - 1) (hL : (10 : ℝ) ^ 18 ≤ Real.log n)
    (i : Fin 4)
    (hPair :
      let c := ((pairCounterexampleCutoff i).1 : ℝ)
      (pairKernelMass : ℝ) * pairKernelConstant * √(c * (Real.log n) ^ 2) ≤
        (pairKernelMass : ℝ) * Real.log ((p : ℝ) * q) + pairKernelError c (Real.log n)) :
    (n : ℝ) ^ ((pairCounterexampleCutoff i).2 : ℝ) < (((p * q - 1) / (r - 1) : ℕ) : ℝ) := by
  obtain ⟨_, hu, hs, he⟩ := pair_cutoff_checked i
  have hu' : ((pairCounterexampleCutoff i).1 : ℝ) ≤ 0.2700613 := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr hu
  apply pair_cofactor_of_estimate hn hp hpq hqr hr hdiv (pair_cutoff_ge_quarter i) hu' hL _ hPair
  have hsq : ((pairSqrtFloor i : ℚ) : ℝ) ^ 2 ≤ ((pairCounterexampleCutoff i).1 : ℝ) := by
    exact_mod_cast hs
  have hroot := Real.le_sqrt_of_sq_le hsq
  have hb := (Rat.cast_lt (K := ℝ)).mpr he
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_ofScientific] at hb
  exact hb.trans_le (mul_le_mul_of_nonneg_left hroot (by norm_num only))

end PseudoPrime.PrimeTestBounds.MillerRabin
