/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.TriangularSignedLargeIndexNumerics

/-! # Two explicit triangular coefficients and their logarithmic entrances -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For L>=1.5 trillion, the quadratic scale exceeds one, its square root lies between
L/2 and L, and its fourth root is at most L/1000000.
Rational square comparisons and the rpow identity prove the size bounds. -/
theorem triangularEarly_scale_bounds {L : ℝ} (hL : (1500000000000 : ℝ) ≤ L) :
    let x := (282924 / 1000000 : ℝ) * L ^ 2;
    1 < x ∧ L / 2 ≤ Real.sqrt x ∧ Real.sqrt x ≤ L ∧ x ^ (1 / 4 : ℝ) ≤ L / 1000000 := by
  let x := (282924 / 1000000 : ℝ) * L ^ 2
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num only) hL
  have hx : 1 < x := by
    dsimp only [x]
    nlinarith only [hL]
  have hcl : (1 / 4 : ℝ) ≤ 282924 / 1000000 := by norm_num only
  have hcu : (282924 / 1000000 : ℝ) ≤ 1 := by norm_num only
  have hcl' := mul_le_mul_of_nonneg_right hcl (sq_nonneg L)
  have hcu' := mul_le_mul_of_nonneg_right hcu (sq_nonneg L)
  have hquad : (L / 2) ^ 2 ≤ x := by
    change (L / 2) ^ 2 ≤ (282924 / 1000000 : ℝ) * L ^ 2
    nlinarith only [hcl']
  have hl : L / 2 ≤ Real.sqrt x := by
    exact
      (Real.le_sqrt (by linarith only [hLp] : (0 : ℝ) ≤ L / 2) (zero_lt_one.trans hx).le).2 hquad
  have hu : Real.sqrt x ≤ L := by
    apply (Real.sqrt_le_iff).2
    constructor
    · exact hLp.le
    · change (282924 / 1000000 : ℝ) * L ^ 2 ≤ L ^ 2
      nlinarith only [hcu']
  have ht : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    have he := Real.rpow_mul (zero_lt_one.trans hx).le (1 / 4) 2
    norm_num only [Real.rpow_two] at he
    rw [Real.sqrt_eq_rpow]
    exact he.symm
  have hpow :=
    mul_le_mul_of_nonneg_right ((by norm_num only : (1000000000000 : ℝ) ≤ 1500000000000).trans hL)
      hLp.le
  have hquarter : x ^ (1 / 4 : ℝ) ≤ L / 1000000 := by
    have hp := Real.rpow_nonneg (zero_lt_one.trans hx).le (1 / 4)
    nlinarith only [ht, hu, hpow, hp, hLp]
  exact ⟨hx, hl, hu, hquarter⟩

/-- For L>=1.5 trillion, the signed secondary cost is at most (123/1000)L
and the square-root pole correction is at most 100. Use x^(1/16)>=30 and
sqrt(x)>=(5319/10000)L, keeping the same triangular kernel and coefficient. -/
theorem triangularEarly_scale_costs {L : ℝ} (hL : (1500000000000 : ℝ) ≤ L) :
    let x := (282924 / 1000000 : ℝ) * L ^ 2;
    (165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ)) ≤ (1673 / 10000 : ℝ) * L ∧
      36 * L / (Real.sqrt x - 1) ≤ 100 := by
  let x := (282924 / 1000000 : ℝ) * L ^ 2
  have h := triangularEarly_scale_bounds hL
  change 1 < x ∧ L / 2 ≤ Real.sqrt x ∧ Real.sqrt x ≤ L ∧ x ^ (1 / 4 : ℝ) ≤ L / 1000000 at h
  have hmin : (284000 : ℝ) ≤ L := by linarith only [hL]
  have ht :=
    triangular_scale_cost_le (a := 5319 / 10000) (b := 30) (zero_lt_one.trans h.1) hmin
      (by norm_num only) (by norm_num only)
      (by
        dsimp only [x]; nlinarith only [sq_nonneg L])
      (by
        dsimp only [x]; nlinarith only [hL])
  norm_num only at ht
  have hC : 165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ) ≤ (1673 / 10000 : ℝ) * L := by
    linarith only [ht, hL]
  exact ⟨hC, triangular_root_cost_le hmin h.2.1⟩

/-- For L>=1.5 trillion, the square root of (282924/1000000)L^2 is at least
(5319/10000)L. Compare nonnegative squares using the strict rational coefficient margin. -/
theorem triangularEarly_root_lower {L : ℝ} (hL : (1500000000000 : ℝ) ≤ L) :
    (5319 / 10000 : ℝ) * L ≤ Real.sqrt ((282924 / 1000000 : ℝ) * L ^ 2) := by
  have hLp : 0 ≤ L := by linarith only [hL]
  apply
    (Real.le_sqrt (mul_nonneg (by norm_num only) hLp)
        (mul_nonneg (by norm_num only) (sq_nonneg L))).mpr
  nlinarith only [sq_nonneg L]

/-- For L>=1.5 trillion and subgroup index h>=10^12, the original alpha-18 signed
comparison has a strict gap at x=(282924/1000000)L^2. Absorb the independent cost
by the new index split and retain a positive rational leading margin.
This lowers the logarithmic entrance while preserving the cutoff coefficient. -/
theorem triangularEarly_gap {L h : ℝ} (hL : (1500000000000 : ℝ) ≤ L) (hh : 1000000000000 ≤ h) :
    let x := (282924 / 1000000 : ℝ) * L ^ 2;
    300000000 * Real.sqrt x + 1300000 * x ^ (1 / 4 : ℝ) + 602600000 +
        (h - 1) * (36 * L + 165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ)) <
      h *
        (Real.sqrt x * (68 + 4 * Real.exp (-18)) - 1456 * x ^ (1 / 4 : ℝ) -
          36 * L / (Real.sqrt x - 1)) := by
  let x := (282924 / 1000000 : ℝ) * L ^ 2
  let C := 165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ)
  have hLp : 0 < L := by linarith only [hL]
  have hhp : 0 < h := by linarith only [hh]
  have hb := triangularEarly_scale_bounds hL
  change 1 < x ∧ L / 2 ≤ Real.sqrt x ∧ Real.sqrt x ≤ L ∧ x ^ (1 / 4 : ℝ) ≤ L / 1000000 at hb
  have hc := triangularEarly_scale_costs hL
  change C ≤ (1673 / 10000 : ℝ) * L ∧ 36 * L / (Real.sqrt x - 1) ≤ 100 at hc
  have hs := triangularEarly_root_lower hL
  change (5319 / 10000 : ℝ) * L ≤ Real.sqrt x at hs
  have hn := Real.sqrt_nonneg x
  have ht := Real.rpow_nonneg (zero_lt_one.trans hb.1).le (1 / 4)
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    exact
      add_nonneg (by norm_num only)
        (mul_nonneg (mul_nonneg (by norm_num only) (by linarith only [hLp]))
          (Real.rpow_nonneg (zero_lt_one.trans hb.1).le _))
  have hC : 0 ≤ 36 * L + C := add_nonneg (mul_nonneg (by norm_num only) hLp.le) hC0
  have hpr := mul_le_mul_of_nonneg_right hh hn
  have hpt := mul_le_mul_of_nonneg_right hh ht
  have hcost0 := mul_le_mul_of_nonneg_right (by linarith only : h - 1 ≤ h) hC
  have hcost1 := mul_le_mul_of_nonneg_left (add_le_add_left hc.1 (36 * L)) hhp.le
  have hu :
    300000000 * Real.sqrt x + 1300000 * x ^ (1 / 4 : ℝ) + 602600000 + (h - 1) * (36 * L + C) ≤
      h *
        ((3 / 10000 : ℝ) * Real.sqrt x + (13 / 10000000 : ℝ) * x ^ (1 / 4 : ℝ) + 36 * L +
          (1673 / 10000) * L +
          1) := by
    nlinarith only [hpr, hpt, hcost0, hcost1, hh]
  have hE := mul_nonneg hn (Real.exp_pos (-18)).le
  have hg :
    (3 / 10000 : ℝ) * Real.sqrt x + (13 / 10000000 : ℝ) * x ^ (1 / 4 : ℝ) + 36 * L +
        (1673 / 10000) * L +
        1 <
      Real.sqrt x * (68 + 4 * Real.exp (-18)) - 1456 * x ^ (1 / 4 : ℝ) -
        36 * L / (Real.sqrt x - 1) := by
    nlinarith only [hs, hb.2.2.2, hc.2, hL, hE]
  have hfinal := hu.trans_lt (mul_lt_mul_of_pos_left hg hhp)
  simpa only [C, add_assoc] using hfinal

/-- For L>=2 trillion, the quadratic scale exceeds one, its square root lies between
L/2 and L, and its fourth root is at most L/1000000.
Rational square comparisons and the rpow identity prove the size bounds. -/
theorem triangularNext_scale_bounds {L : ℝ} (hL : (2000000000000 : ℝ) ≤ L) :
    let x := (2827 / 10000 : ℝ) * L ^ 2;
    1 < x ∧ L / 2 ≤ Real.sqrt x ∧ Real.sqrt x ≤ L ∧ x ^ (1 / 4 : ℝ) ≤ L / 1000000 := by
  let x := (2827 / 10000 : ℝ) * L ^ 2
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num only) hL
  have hx : 1 < x := by
    dsimp only [x]
    nlinarith only [hL]
  have hcl : (1 / 4 : ℝ) ≤ 2827 / 10000 := by norm_num only
  have hcu : (2827 / 10000 : ℝ) ≤ 1 := by norm_num only
  have hcl' := mul_le_mul_of_nonneg_right hcl (sq_nonneg L)
  have hcu' := mul_le_mul_of_nonneg_right hcu (sq_nonneg L)
  have hquad : (L / 2) ^ 2 ≤ x := by
    change (L / 2) ^ 2 ≤ (2827 / 10000 : ℝ) * L ^ 2
    nlinarith only [hcl']
  have hl : L / 2 ≤ Real.sqrt x := by
    exact
      (Real.le_sqrt (by linarith only [hLp] : (0 : ℝ) ≤ L / 2) (zero_lt_one.trans hx).le).2 hquad
  have hu : Real.sqrt x ≤ L := by
    apply (Real.sqrt_le_iff).2
    constructor
    · exact hLp.le
    · change (2827 / 10000 : ℝ) * L ^ 2 ≤ L ^ 2
      nlinarith only [hcu']
  have ht : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    have he := Real.rpow_mul (zero_lt_one.trans hx).le (1 / 4) 2
    norm_num only [Real.rpow_two] at he
    rw [Real.sqrt_eq_rpow]
    exact he.symm
  have hpow :=
    mul_le_mul_of_nonneg_right ((by norm_num only : (1000000000000 : ℝ) ≤ 2000000000000).trans hL)
      hLp.le
  have hquarter : x ^ (1 / 4 : ℝ) ≤ L / 1000000 := by
    have hp := Real.rpow_nonneg (zero_lt_one.trans hx).le (1 / 4)
    nlinarith only [ht, hu, hpow, hp, hLp]
  exact ⟨hx, hl, hu, hquarter⟩

/-- For L>=2 trillion, the signed secondary cost is at most (123/1000)L
and the square-root pole correction is at most 100. Use x^(1/16)>=31 and
sqrt(x)>=(5316/10000)L, keeping the same triangular kernel and coefficient. -/
theorem triangularNext_scale_costs {L : ℝ} (hL : (2000000000000 : ℝ) ≤ L) :
    let x := (2827 / 10000 : ℝ) * L ^ 2;
    (165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ)) ≤ (123 / 1000 : ℝ) * L ∧
      36 * L / (Real.sqrt x - 1) ≤ 100 := by
  let x := (2827 / 10000 : ℝ) * L ^ 2
  have h := triangularNext_scale_bounds hL
  change 1 < x ∧ L / 2 ≤ Real.sqrt x ∧ Real.sqrt x ≤ L ∧ x ^ (1 / 4 : ℝ) ≤ L / 1000000 at h
  have hmin : (284000 : ℝ) ≤ L := by linarith only [hL]
  have ht :=
    triangular_scale_cost_le (a := 5316 / 10000) (b := 31) (zero_lt_one.trans h.1) hmin
      (by norm_num only) (by norm_num only)
      (by
        dsimp only [x]; nlinarith only [sq_nonneg L])
      (by
        dsimp only [x]; nlinarith only [hL])
  norm_num only at ht
  have hC : 165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ) ≤ (123 / 1000 : ℝ) * L := by
    linarith only [ht, hL]
  exact ⟨hC, triangular_root_cost_le hmin h.2.1⟩

/-- For L>=2 trillion, the square root of (2827/10000)L^2 is at least
(5316/10000)L. Compare nonnegative squares using the strict rational coefficient margin. -/
theorem triangularNext_root_lower {L : ℝ} (hL : (2000000000000 : ℝ) ≤ L) :
    (5316 / 10000 : ℝ) * L ≤ Real.sqrt ((2827 / 10000 : ℝ) * L ^ 2) := by
  have hLp : 0 ≤ L := by linarith only [hL]
  apply
    (Real.le_sqrt (mul_nonneg (by norm_num only) hLp)
        (mul_nonneg (by norm_num only) (sq_nonneg L))).mpr
  nlinarith only [sq_nonneg L]

/-- For L>=2 trillion and subgroup index h>=10^12, the original alpha-18 signed
comparison has a strict gap at x=(2827/10000)L^2. Absorb the independent cost
by the new index split and retain a positive rational leading margin.
This lowers the logarithmic entrance while preserving the cutoff coefficient. -/
theorem triangularNext_gap {L h : ℝ} (hL : (2000000000000 : ℝ) ≤ L) (hh : 1000000000000 ≤ h) :
    let x := (2827 / 10000 : ℝ) * L ^ 2;
    300000000 * Real.sqrt x + 1300000 * x ^ (1 / 4 : ℝ) + 602600000 +
        (h - 1) * (36 * L + 165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ)) <
      h *
        (Real.sqrt x * (68 + 4 * Real.exp (-18)) - 1456 * x ^ (1 / 4 : ℝ) -
          36 * L / (Real.sqrt x - 1)) := by
  let x := (2827 / 10000 : ℝ) * L ^ 2
  let C := 165000 + 4000000000000 * (L + 284) * x ^ (-9 / 16 : ℝ)
  have hLp : 0 < L := by linarith only [hL]
  have hhp : 0 < h := by linarith only [hh]
  have hb := triangularNext_scale_bounds hL
  change 1 < x ∧ L / 2 ≤ Real.sqrt x ∧ Real.sqrt x ≤ L ∧ x ^ (1 / 4 : ℝ) ≤ L / 1000000 at hb
  have hc := triangularNext_scale_costs hL
  change C ≤ (123 / 1000 : ℝ) * L ∧ 36 * L / (Real.sqrt x - 1) ≤ 100 at hc
  have hs := triangularNext_root_lower hL
  change (5316 / 10000 : ℝ) * L ≤ Real.sqrt x at hs
  have hn := Real.sqrt_nonneg x
  have ht := Real.rpow_nonneg (zero_lt_one.trans hb.1).le (1 / 4)
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    exact
      add_nonneg (by norm_num only)
        (mul_nonneg (mul_nonneg (by norm_num only) (by linarith only [hLp]))
          (Real.rpow_nonneg (zero_lt_one.trans hb.1).le _))
  have hC : 0 ≤ 36 * L + C := add_nonneg (mul_nonneg (by norm_num only) hLp.le) hC0
  have hpr := mul_le_mul_of_nonneg_right hh hn
  have hpt := mul_le_mul_of_nonneg_right hh ht
  have hcost0 := mul_le_mul_of_nonneg_right (by linarith only : h - 1 ≤ h) hC
  have hcost1 := mul_le_mul_of_nonneg_left (add_le_add_left hc.1 (36 * L)) hhp.le
  have hu :
    300000000 * Real.sqrt x + 1300000 * x ^ (1 / 4 : ℝ) + 602600000 + (h - 1) * (36 * L + C) ≤
      h *
        ((3 / 10000 : ℝ) * Real.sqrt x + (13 / 10000000 : ℝ) * x ^ (1 / 4 : ℝ) + 36 * L +
          (123 / 1000) * L +
          1) := by
    nlinarith only [hpr, hpt, hcost0, hcost1, hh]
  have hE := mul_nonneg hn (Real.exp_pos (-18)).le
  have hg :
    (3 / 10000 : ℝ) * Real.sqrt x + (13 / 10000000 : ℝ) * x ^ (1 / 4 : ℝ) + 36 * L +
        (123 / 1000) * L +
        1 <
      Real.sqrt x * (68 + 4 * Real.exp (-18)) - 1456 * x ^ (1 / 4 : ℝ) -
        36 * L / (Real.sqrt x - 1) := by
    nlinarith only [hs, hb.2.2.2, hc.2, hL, hE]
  have hfinal := hu.trans_lt (mul_lt_mul_of_pos_left hg hhp)
  simpa only [C, add_assoc] using hfinal

end PseudoPrime.Analysis
