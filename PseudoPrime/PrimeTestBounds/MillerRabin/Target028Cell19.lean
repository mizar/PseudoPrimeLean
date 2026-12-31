/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalLowerCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.Target028Scan

/-! # Uniform analytic cell 19 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational interval endpoints for cutoff 885. All proposed logarithm,
exponential, root, and weight values are checked in the kernel below. -/
def target028Cell19Rows : List (LowerRow 1000 1000000) :=
  [⟨885, 2, 9, 6090, 6095, 9418, 1415, 81248, 35345⟩,
    ⟨885, 3, 8, 5684, 5689, 8980, 1733, 125902, 35230⟩,
    ⟨885, 4, 8, 5397, 5402, 8670, 2000, 171659, 34913⟩,
    ⟨885, 5, 7, 5174, 5179, 8429, 2237, 218439, 34498⟩,
    ⟨885, 7, 7, 4837, 4842, 8065, 2646, 314351, 33654⟩,
    ⟨885, 8, 7, 4704, 4709, 7921, 2829, 363039, 33226⟩,
    ⟨885, 9, 7, 4586, 4591, 7794, 3000, 412200, 32802⟩,
    ⟨885, 27, 5, 3487, 3492, 6607, 5197, 1350878, 27146⟩,
    ⟨885, 44, 4, 2999, 3004, 6080, 6634, 2288176, 23761⟩,
    ⟨885, 61, 4, 2672, 2677, 5727, 7811, 3256833, 21290⟩,
    ⟨885, 78, 4, 2426, 2431, 5461, 8832, 4249304, 19367⟩,
    ⟨885, 95, 3, 2229, 2234, 5248, 9747, 5258023, 17798⟩,
    ⟨885, 112, 3, 2065, 2070, 5071, 10584, 6276140, 16475⟩,
    ⟨885, 129, 3, 1923, 1928, 4918, 11358, 7313743, 15341⟩,
    ⟨885, 146, 3, 1799, 1804, 4784, 12084, 8362482, 14359⟩,
    ⟨885, 163, 2, 1689, 1694, 4665, 12768, 9419248, 13496⟩,
    ⟨885, 180, 2, 1590, 1595, 4558, 13417, 10483003, 12727⟩,
    ⟨885, 197, 2, 1500, 1505, 4461, 14036, 11550806, 12034⟩,
    ⟨885, 214, 2, 1417, 1422, 4371, 14629, 12638595, 11413⟩,
    ⟨885, 231, 2, 1341, 1346, 4289, 15199, 13718637, 10844⟩,
    ⟨885, 248, 2, 1270, 1275, 4212, 15749, 14816705, 10326⟩,
    ⟨885, 265, 2, 1203, 1208, 4140, 16279, 15922851, 9844⟩,
    ⟨885, 282, 2, 1141, 1146, 4073, 16793, 17026233, 9404⟩,
    ⟨885, 299, 2, 1083, 1088, 4011, 17292, 18115270, 8991⟩,
    ⟨885, 316, 1, 1027, 1032, 3950, 17777, 19254701, 8615⟩,
    ⟨885, 333, 1, 975, 980, 3894, 18249, 20363727, 8261⟩,
    ⟨885, 350, 1, 925, 930, 3840, 18709, 21493601, 7931⟩,
    ⟨885, 367, 1, 878, 883, 3789, 19158, 22618208, 7625⟩,
    ⟨885, 384, 1, 832, 837, 3739, 19596, 23777869, 7335⟩,
    ⟨885, 401, 1, 789, 794, 3693, 20025, 24897198, 7060⟩,
    ⟨885, 418, 1, 748, 753, 3649, 20446, 26017132, 6802⟩,
    ⟨885, 435, 1, 708, 713, 3606, 20857, 27160270, 6558⟩,
    ⟨885, 452, 1, 669, 674, 3563, 21261, 28353636, 6332⟩,
    ⟨885, 469, 1, 632, 637, 3523, 21657, 29510769, 6115⟩,
    ⟨885, 486, 1, 597, 602, 3486, 22046, 30623119, 5905⟩,
    ⟨885, 503, 1, 562, 567, 3448, 22428, 31809191, 5709⟩,
    ⟨885, 520, 1, 529, 534, 3412, 22804, 32975183, 5526⟩,
    ⟨885, 537, 1, 497, 502, 3378, 23174, 34115617, 5346⟩,
    ⟨885, 554, 1, 466, 471, 3344, 23538, 35295492, 5180⟩,
    ⟨885, 571, 1, 436, 441, 3312, 23896, 36443214, 5018⟩,
    ⟨885, 588, 1, 406, 411, 3279, 24249, 37665903, 4865⟩,
    ⟨885, 605, 1, 378, 383, 3249, 24597, 38813001, 4718⟩,
    ⟨885, 622, 1, 350, 355, 3219, 24940, 39995033, 4575⟩,
    ⟨885, 639, 0, 323, 328, 3190, 25279, 41171870, 4440⟩,
    ⟨885, 656, 0, 297, 302, 3162, 25613, 42340974, 4311⟩,
    ⟨885, 673, 0, 271, 276, 3134, 25943, 43543275, 4186⟩,
    ⟨885, 690, 0, 246, 251, 3107, 26268, 44734959, 4067⟩,
    ⟨885, 707, 0, 222, 227, 3081, 26590, 45913320, 3954⟩,
    ⟨885, 724, 0, 198, 203, 3055, 26908, 47122720, 3844⟩,
    ⟨885, 741, 0, 175, 180, 3030, 27222, 48315638, 3740⟩,
    ⟨885, 758, 0, 152, 157, 3005, 27532, 49538754, 3638⟩,
    ⟨885, 775, 0, 130, 135, 2981, 27839, 50742066, 3542⟩,
    ⟨885, 792, 0, 109, 114, 2959, 28143, 51870761, 3447⟩,
    ⟨885, 809, 0, 87, 92, 2935, 28443, 53130719, 3355⟩,
    ⟨885, 826, 0, 66, 71, 2912, 28741, 54366887, 3268⟩,
    ⟨885, 843, 0, 46, 51, 2891, 29035, 55520664, 3183⟩,
    ⟨885, 860, 0, 26, 31, 2869, 29326, 56755653, 3102⟩,
    ⟨885, 877, 0, 7, 12, 2848, 29615, 57960125, 3026⟩,
    ⟨885, 885, 0, -2, 2, 2838, 29749, 58542634, 2991⟩]

-- Exact reduction checks the finite endpoint certificates.
-- Each row contains a logarithmic and an exponential fixed-point check.
/-- Every weight endpoint for this cell passes its rational certificate. -/
theorem target028_cell19_rows_check : ∀ r ∈ target028Cell19Rows, r.check = true := by decide +kernel

/-- The checked prime-power prefix retained below the cutoff. -/
def target028Cell19Prefix : Finset ℕ :=
  refinedEulerPrefixSet.filter (fun n ↦ n ≤ 885)

/-- Select the first certified weight endpoint at or above an index. -/
def target028Cell19RowFor (n : ℕ) : LowerRow 1000 1000000 :=
  (target028Cell19Rows.find? (fun r ↦ n ≤ r.b)).getD
    ⟨885, 885, 0, -2, 2, 2838, 29749, 58542634, 2991⟩

/-- Rational lower weight selected for a retained prime-power index. -/
def target028Cell19Weight (n : ℕ) : ℚ :=
  ((target028Cell19RowFor n).weight : ℚ) / 1000000

/-- One integer certificate supplies the first valid row and the rational
lower bound for cell 19. The source table and the default are unchanged. -/
private theorem cell19_checked :
    CellResult 885 refinedEulerData target028Cell19Prefix target028Cell19Rows
      ⟨885, 885, 0, -2, 2, 2838, 29749, 58542634, 2991⟩ (763 / 100) := by
  exact
    cell_result 885 refinedEulerData target028Cell19Rows
      ⟨885, 885, 0, -2, 2, 2838, 29749, 58542634, 2991⟩ (763 / 100) 7630031250033516
      (selected_eq 885) (selected_exact 885) (by decide +kernel) (by decide +kernel)

/-- Each retained prime power has a checked endpoint and a valid monotone range. -/
theorem target028_cell19_select :
    ∀ n ∈ target028Cell19Prefix,
      1 ≤ n ∧
        target028Cell19RowFor n ∈ target028Cell19Rows ∧
        n ≤ (target028Cell19RowFor n).b ∧
        (11 ≤ n ∨ n = (target028Cell19RowFor n).b) ∧ (target028Cell19RowFor n).cut = 885 := by
  exact cell19_checked.1

/-- The rational principal prefix exceeds the cell's lower endpoint. -/
theorem target028_cell19_sum_check :
    (763 / 100 : ℚ) <
      ∑ n ∈ target028Cell19Prefix,
        refinedPsiLower n (refinedEulerData n) * target028Cell19Weight n := by
  exact cell19_checked.2

set_option maxRecDepth 2000 in
-- Applying the certified prime-power prefix exceeds the default recursion depth.
/-- The actual finite principal sum exceeds the checked rational lower bound. -/
theorem target028_cell19_principal :
    (763 / 100 : ℝ) <
      ∑ n ∈ Finset.Ioc 0 ⌊(885 : ℝ)⌋₊,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 885 n).re := by
  have hl :=
    principal_lower_selected (X := 885) (by decide) (by decide) target028Cell19Prefix
      refinedEulerData target028Cell19RowFor
      (fun n hn ↦ refined_euler_prefix_check n (Finset.mem_filter.mp hn).1)
      target028_cell19_rows_check target028_cell19_select
  have hr :
    ((763 / 100 : ℚ) : ℝ) <
      ((∑ n ∈ target028Cell19Prefix,
            refinedPsiLower n (refinedEulerData n) * target028Cell19Weight n :
          ℚ) :
        ℝ) :=
    Rat.cast_lt.mpr target028_cell19_sum_check
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
  exact hr.trans_le hl

end PseudoPrime.PrimeTestBounds.MillerRabin
