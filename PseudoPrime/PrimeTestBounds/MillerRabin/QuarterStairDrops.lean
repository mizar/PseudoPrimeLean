/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairGamma
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStaircaseTest
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplinePackedPages

/-! # Packed integer coefficients of the quarter staircase -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the rounded cubic heights against the digit base input bound
in short blocks of 50 cells. -/
private theorem quarter_proto_cap_check (b : Fin 7) :
    (List.range 50).all (fun i ↦ decide (quarterProto (50 * b.val + i) ≤ 7000)) = true := by
  revert b
  decide +kernel

private theorem quarter_proto_cap {i : ℕ} (hi : i < 350) : quarterProto i ≤ 7000 := by
  have h := quarter_proto_cap_check ⟨i / 50, (Nat.div_lt_iff_lt_mul (by decide : 0 < 50)).mpr hi⟩
  have hp := List.all_eq_true.mp h (i % 50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  exact of_decide_eq_true (by simpa only [Nat.div_add_mod] using hp)

private theorem quarter_height_cap (i : ℕ) : quarterHeight i ≤ 7000 := by
  unfold quarterHeight
  split
  · exact quarter_proto_cap (by assumption)
  · rename_i hi
    exact quarter_proto_cap ((Nat.sub_le_sub_left (le_of_not_gt hi) 699).trans_lt (by decide))

private theorem quarter_height_reflect {i : ℕ} (hi : i < 700) :
    quarterHeight (699 - i) = quarterHeight i := by
  have hs : 699 - (699 - i) = i := Nat.sub_sub_self (Nat.le_of_lt_succ hi)
  unfold quarterHeight
  by_cases h : i < 350
  · have hl : 350 ≤ 699 - i := Nat.le_sub_of_add_le (Nat.add_le_add_left (Nat.le_of_lt_succ h) 350)
    rw [ite_eq_left h, ite_eq_right hl.not_gt, hs]
  · have hl : 699 - i < 350 := (Nat.sub_le_sub_left (le_of_not_gt h) 699).trans_lt (by decide)
    rw [ite_eq_right h, ite_eq_left hl]

/-- The 700 heights are at most 7,000. Their products sum to less than
2^35 per coefficient, so 35 bits per digit suffice to read the exact lags. -/
private def quarterPacked : ℕ :=
  packSplineDigits (2 ^ 35) 700 (fun i ↦ (quarterHeight i).toNat)

/-- The rounded half-staircase in 14 words of 25 thirteen-bit heights.
The equality below checks this evaluation cache against the interpolant
before any coefficient can use it. -/
private def quarterPackedHeights : Array ℕ :=
  #[0x0B58577AA194389B14A2A3650D87FE3C81C84D646422E895809DE47D2050E6064A2B211F07282AC0E2,
    0x141E9EA4E266792EE94F49363F71A78A943EE14704A7F83E51E6EED873CB861B6ED54678322D84CBBF,
    0x192AC8663B71978A8C41616F063806BECDEAEEF5748B8A5B7AD4F66EB19D7DAB71578A9B53CA95B467,
    0x1989CCEE6C33819CECEDE79B3DD9F5CFD67F33F79F9CFAE7BF3CD9DCCE8670B3659A0CC665DF2BF945,
    0x1562ACCD73EC0D63CB395A9EDB770FBA15DCEF497D4C0160BF0B7885C54E32F1D790AC93E50B2B9974,
    0x10C2875C45628116B8CB470E3E121E92649EE5552D9984CCE66D33999E54FEE85B45EA48530A9E952B,
    0x0D336A9B5D1B28DB56EBB7E5C36E3D7303A0DD4EECB777BC51E72F5E7C23EADFA2FF881041220E1099,
    0x0A7A5492AAD588ADD57B2C41654B445AFADE972ABB15E6AFA580AC2261FB1718F4C9865B33559E8D13,
    0x086943DA2391408B4463A3691DC90248B24AD27E9544B4A5F93289AA4E027593DAA0450DA8C9494A61,
    0x06DE3759BE4E0E7153919CC8E8074F3AF1DB4EFA78C3CE1EB0F787CC3EE9FB8FFE810410A0CD088856,
    0x05C12E59750BBC5E82F917F0C0E61130E189CC6463D3241950CC066B33B9A10D2069C3549AD8D866D0,
    0x0503284943CA2A51B29114A4A5E53629E9514A985532AD958CAD65732BD960CB185942CE9698B5E5B8,
    0x049424B926893A4A125212A09564AF25992DC9764C0262132499A4D226B93709C24E627613C49EE4FD,
    0x046F23791BC8E047023891C48E447323A11D48EC47823C91EC8F847E2401208908487244923091C491]

/-- Pack the reflected half-table in the same 35-bit base as the direct samples. -/
private def quarterCachedWord : ℕ :=
  packSplineDigits (2 ^ 35) 700 fun i ↦
    let k := if i < 350 then i else 699 - i
    ((quarterPackedHeights[k / 25]?.getD 0) >>> (13 * (k % 25))) &&& (2 ^ 13 - 1)

/-- Compare all 700 cached digits at once with the interpolated integer heights. -/
private theorem quarter_cached_word_eq : quarterCachedWord = quarterPacked := by decide +kernel

/-- Read a lag coefficient from the square of the packed symmetric
staircase. There are no carries because each coefficient is below `2^35`. -/
private def quarterLag (k : ℕ) : ℕ :=
  if k < 700 then (quarterCachedWord ^ 2 >>> (35 * (699 - k))) &&& (2 ^ 35 - 1) else 0

private theorem quarter_lag_eq (k : ℕ) :
    (quarterLag k : ℤ) = ∑ i ∈ Finset.range (700 - k), quarterHeight i * quarterHeight (i + k) := by
  by_cases hk : k < 700
  · have h :=
      signed_conv_from_packed_prefix quarterHeight (B := 2 ^ 35) (M := 7000) (n := 699) (k :=
        699 - k) (offset := 0) ((Nat.sub_le _ _).trans_lt (by decide)) (by decide)
        (fun i _ ↦ by simpa only [add_zero] using quarter_height_nonneg i)
        (fun i _ ↦ by
          rw [add_zero, Int.toNat_le]; exact quarter_height_cap i)
    dsimp only at h
    simp only [show 699 - k - 699 = 0 from Nat.sub_eq_zero_of_le (Nat.sub_le _ _),
      min_eq_left (Nat.sub_le 699 k), add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
      sub_zero] at h
    rw [quarterLag, ite_eq_left hk, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      pow_mul, quarter_cached_word_eq, quarterPacked, pack_spline_digits_eq, ← h]
    have hrange : Finset.Icc 0 (699 - k) = Finset.range (700 - k) := by
      rw [show 700 - k = (699 - k) + 1 from Nat.sub_add_comm (m := 1) (Nat.le_of_lt_succ hk)]
      ext i
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_range, Nat.lt_succ_iff]
    rw [hrange]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i + k < 700 := Nat.lt_sub_iff_add_lt.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_sub, add_comm k i, quarter_height_reflect hlt]
  · simp only [quarterLag, ite_eq_right hk, Int.ofNat_zero, Nat.sub_eq_zero_of_le (le_of_not_gt hk),
      Finset.range_zero, Finset.sum_empty]

private theorem quarter_knot_eq_lag (k : ℕ) :
    quarterStairKnot k = (quarterLag k : ℚ) / (quarterLag 0 : ℚ) := by
  unfold quarterStairKnot
  rw [← quarter_lag_eq k]
  have h := quarter_lag_eq 0
  simp only [Nat.sub_zero, add_zero, ← pow_two] at h
  rw [← h, Int.cast_natCast, Int.cast_natCast]

/-- All comparisons use integer cross products with the common positive
origin coefficient. The same packed word supplies both adjacent lags. -/
private def quarterDropCheck : Bool :=
  let S := quarterLag 0
  decide (0 < S) &&
    decide (100000000 * ((quarterLag 0 : ℤ) - (quarterLag 1 : ℤ)) ≤ 8113 * (S : ℤ)) &&
    (List.range 14).all
      (fun b ↦
        (List.range 50).all
          (fun i ↦
            let k := 50 * b + i
            decide (1000000 * ((quarterLag k : ℤ) - (quarterLag (k + 1) : ℤ)) ≤ 5686 * (S : ℤ))))

private theorem quarter_drop_check : quarterDropCheck = true := by decide +kernel

/-- The integer lag certificate bounds every signed drop by 0.005686
and the first drop by 0.00008113. These are the two inputs to the
sharper gamma tail estimate. -/
public theorem quarter_stair_drop_bounds :
    (∀ k < 700, (quarterStairDrop k : ℝ) ≤ 0.005686) ∧ (quarterStairDrop 0 : ℝ) ≤ 0.00008113 := by
  have h := quarter_drop_check
  simp only [quarterDropCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hpos, hfirst⟩, hall⟩ := h
  have hS : (0 : ℝ) < quarterLag 0 := Nat.cast_pos.mpr hpos
  have hd (k : ℕ) :
    (quarterStairDrop k : ℝ) =
      ((quarterLag k : ℝ) - (quarterLag (k + 1) : ℝ)) / (quarterLag 0 : ℝ) := by
    simp only [quarterStairDrop, quarter_knot_eq_lag, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
      sub_div]
  constructor
  · intro k hk
    have h :=
      hall (k / 50) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 50)).mpr hk) (k % 50)
        (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at h
    rw [hd, div_le_iff₀ hS]
    have hr :
      (1000000 : ℝ) * ((quarterLag k : ℝ) - (quarterLag (k + 1) : ℝ)) ≤
        5686 * (quarterLag 0 : ℝ) := by
      exact_mod_cast h
    linarith only [hr]
  · rw [hd, div_le_iff₀ hS]
    have hr :
      (100000000 : ℝ) * ((quarterLag 0 : ℝ) - (quarterLag 1 : ℝ)) ≤ 8113 * (quarterLag 0 : ℝ) := by
      exact_mod_cast hfirst
    linarith only [hr]

/-- With the drops certified, only the first 64 weighted terms remain
as input to the gamma correction bound. -/
public theorem quarter_stair_gamma_of_sum
    (hprefix : (∑ j ∈ Finset.range 64, quarterGammaTerm j) ≤ 1.3262) :
    compactEvenGamma quarterStairTest ≤ -4.0456001979 :=
  quarter_stair_gamma_of_prefix quarter_stair_drop_bounds.1 quarter_stair_drop_bounds.2 hprefix

end PseudoPrime.PrimeTestBounds.MillerRabin
