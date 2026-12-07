/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualTransform
public import PseudoPrime.Analysis.DyadicIntervalCover
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualTransform
public import Mathlib.Analysis.Fourier.FourierTransform
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFourierDual
import Mathlib.Data.List.GetD
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Stepped weight from Appendix B of the refined GRH bound -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The runs in Appendix B of `MR_GRH_Gap_Closure_and_Smaller_Tails_20261205.md`.
Each pair gives a run length and an integer numerator with denominator three billion. -/
private def dualLevelRuns : List (ℕ × ℤ) := [
  (35, -1000000000), (1, 571495891), (5, 3000000000), (1, 842241443), (8, -1000000000),
  (1, -639171600), (1, 3000000000), (1, 1014245392), (5, -1000000000), (1, 881944208),
  (1, 1892940650), (1, 473420180), (1, -489470233), (1, -561982495), (1, -482186689),
  (1, -105584670), (1, 15525721), (1, 324411633), (1, 379080712), (1, 252844131),
  (1, 324994454), (1, 181935192), (1, -9973258), (1, -90951266), (1, -60628299),
  (1, 80414497), (1, 139158156), (1, 193939857), (1, 122780875), (1, -51784845),
  (1, -185179128), (1, -270094992), (1, -288815500), (1, -178799674), (1, -6642358),
  (1, 50210953), (1, 29251704), (1, 48775078), (1, 33585328), (1, -1523024),
  (1, -39305232), (1, -48425271), (1, -27608063), (1, 13736476), (1, 26274282),
  (1, 50422292), (1, 67940627), (1, 14137611), (1, 7699187), (1, -7790844),
  (1, -1739533), (1, -9992302), (1, 49521785), (1, 12402648), (1, 32777795),
  (1, 11693586), (1, -14763538), (1, -12918324), (1, -10534612), (1, 9862599),
  (1, 5016440), (1, -6529637), (1, 1058369), (1, -18816680), (1, -22524456),
  (1, -22242603), (1, -13146889), (1, -4432550), (1, 4249223), (1, 2548084),
  (1, -5577430), (1, -2173296), (1, 747989), (1, -444276), (1, 1801817),
  (1, 7998486), (1, 11825211), (1, 6214463), (1, 2188701), (1, 3091029),
  (1, 572008), (1, -2905282), (1, -2343767), (1, 1329620), (1, 5723052),
  (1, 6094989), (1, 1945184), (1, -177381), (1, -2642325), (1, -3473361),
  (1, -3878038), (1, -2262867), (1, 241728), (1, 1918891), (1, 558573),
  (1, -804044), (1, -1462871), (1, -2549135), (1, -3620216), (1, -2069738),
  (1, 429155), (1, 1446991), (1, 245970), (1, 21423), (1, 1300377),
  (1, 1726517), (1, -756375), (1, -1848750), (1, -117433), (1, 1756252),
  (1, 2544750), (1, 1975855), (1, 173377), (1, -585996), (1, -651596),
  (1, -1476991), (1, -462433), (1, 1848161), (1, 2133589), (1, -1106784),
  (1, -3098484), (1, 1090084), (1, 2055125), (1, -1640199), (1, -1535710),
  (1, -248889), (1, 907790), (1, -277367), (1, 1180509), (1, -779438),
  (1, -348668), (1, 360528), (1, -1950790), (1, -1042205), (1, 1193800),
  (1, 4346393), (1, 1073381), (1, -7911027), (1, 4604596), (1, -1517850),
  (1, 679504), (1, 710205), (1, 231438), (1, -682985), (1, 1110055),
  (1, 68847), (1, -499876), (1, -205362), (1, -1322058), (1, 225589),
  (1, 1187812), (1, 799028), (1, -588680), (1, -381242), (1, -292882),
  (1, 601078), (1, -273054), (1, -1832443), (1, 60487), (1, 2529621),
  (1, 617159), (1, -1924054), (1, -789344), (1, 1624740), (1, 641942),
  (1, -669179), (1, -2452383), (1, -692380), (1, 2554065), (1, 3452490),
  (1, -649888), (1, -4458200), (1, -137405), (1, 1776794), (1, -1061636),
  (1, 2640445), (1, 373864), (1, -692238), (1, -5219479), (1, 1237132),
  (1, 7677145), (1, 121114), (1, -7326024), (1, -1467796), (1, -219156),
  (1, 5098515), (1, 3908427), (1, 5929271), (1, -29954497), (1, 26319780),
  (1, -7237483)
]

/-- Expand the source runs into the 240 level numerators. The default
value outside this finite list is the terminal zero level. -/
private def dualLevelNumerators : List ℤ :=
  dualLevelRuns.flatMap (fun p ↦ List.replicate p.1 p.2)

private theorem dual_level_length : dualLevelNumerators.length = 240 := by
  decide +kernel

private theorem dual_level_finite_bounds :
    ∀ j : Fin 240, (-1000000000 : ℤ) ≤ dualLevelNumerators.getD j 0 ∧
      dualLevelNumerators.getD j 0 ≤ 3000000000 := by
  decide +kernel

private theorem dual_level_bounds_int (j : ℕ) :
    (-1000000000 : ℤ) ≤ dualLevelNumerators.getD j 0 ∧
      dualLevelNumerators.getD j 0 ≤ 3000000000 := by
  rcases lt_or_ge j 240 with hj | hj
  · exact dual_level_finite_bounds ⟨j, hj⟩
  rw [List.getD_eq_default _ _ (dual_level_length.symm ▸ hj)]
  exact ⟨by norm_num only, by norm_num only⟩

/-- The first level is one on the left half-line. Subsequent levels are
the rational values on successive intervals of width `3 / 100`, with
zero after the listed 240 intervals. -/
noncomputable def refinedDualLevel : ℕ → ℝ
  | 0 => 1
  | j + 1 => (dualLevelNumerators.getD j 0 : ℤ) / (3000000000 : ℝ)

/-- Each real level of the Appendix B weight lies in the EP2 interval. -/
theorem refined_dual_level_mem (j : ℕ) : refinedDualLevel j ∈ Set.Icc (-(1 / 3 : ℝ)) 1 := by
  cases j with
  | zero => exact ⟨by norm_num only [refinedDualLevel], le_rfl⟩
  | succ j =>
    obtain ⟨hl, hu⟩ := dual_level_bounds_int j
    change -(1 / 3 : ℝ) ≤ _ ∧ _ ≤ 1
    simp only [refinedDualLevel]
    have hlo : (-1000000000 : ℝ) ≤ (dualLevelNumerators.getD j 0 : ℝ) := by exact_mod_cast hl
    have hup : (dualLevelNumerators.getD j 0 : ℝ) ≤ (3000000000 : ℝ) := by exact_mod_cast hu
    exact ⟨by linarith only [hlo], by linarith only [hup]⟩

/-- The Appendix B weight vanishes after the last listed level. -/
theorem refined_dual_level_terminal (j : ℕ) (hj : 241 ≤ j) : refinedDualLevel j = 0 := by
  cases j with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hj)
  | succ j =>
    simp only [refinedDualLevel]
    rw [List.getD_eq_default _ _ (dual_level_length.symm ▸ Nat.le_of_succ_le_succ hj),
      Int.cast_zero, zero_div]

/-- The signed jump at each endpoint is the left level minus the right
level. It defines the coefficients of the stepped exponential weight. -/
noncomputable def refinedDualJump (j : ℕ) : ℝ :=
  refinedDualLevel j - refinedDualLevel (j + 1)

private def refinedDualLevelNum : ℕ → ℤ
  | 0 => 3000000000
  | j + 1 => dualLevelNumerators.getD j 0

/-- The numerator of the signed level jump at denominator three billion.
It reads the same compressed coefficients as the real stepped weight. -/
def refinedDualJumpNum (j : ℕ) : ℤ :=
  refinedDualLevelNum j - refinedDualLevelNum (j + 1)

private theorem refined_dual_level_num_cast (j : ℕ) :
    (refinedDualLevelNum j : ℝ) / 3000000000 = refinedDualLevel j := by
  cases j with
  | zero => norm_num only [refinedDualLevelNum, refinedDualLevel, Int.cast_ofNat, div_self]
  | succ j => rfl

/-- Dividing the computed numerator by three billion recovers the real
level jump that appears in the Fourier transform. -/
theorem refined_dual_jump_num_cast (j : ℕ) :
    (refinedDualJumpNum j : ℝ) / 3000000000 = refinedDualJump j := by
  rw [refinedDualJumpNum, Int.cast_sub, sub_div, refined_dual_level_num_cast,
    refined_dual_level_num_cast, refinedDualJump]

/-- A positive half-period margin for the Appendix B coefficients yields
one rescaled EP1 bound strictly below `320717 / 250000`, valid for every
admissible test function. The numerical cell checker supplies the margin. -/
theorem refined_dual_objective_of_band {δ : ℝ} (hδ : 0 < δ)
    (hBand : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / (3 / 100)),
      δ ≤ (320717 / 250000 : ℝ) ^ 2 * (1 + y ^ 2) -
        4 * dualCosineSquare 241
          (fun j ↦ refinedDualJump j * Real.exp ((j : ℝ) * (3 / 100))) (3 / 100) y) :
    ∃ B : ℝ, 0 ≤ B ∧ B < 320717 / 250000 ∧
      ∀ {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) (g : ℝ → ℝ),
        (∀ t : ℝ, (g t : ℂ) =
          ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)) →
        MeasureTheory.Integrable (steppedDualObjective g) →
        2 * (∫ t : ℝ, steppedDualObjective g t) ≤ B * ∫ x : ℝ, ‖F x‖ :=
  stepped_dual_objective_of_band (by norm_num only) (by norm_num only) hδ rfl
    refined_dual_level_terminal refined_dual_level_mem hBand

/-- The EP1 integrand in the original Fourier variable, with parameter
`A = 1/3` and the `2π` Fourier normalization. It uses the real part of
the Fourier transform and decays exponentially on the left. -/
noncomputable def refinedFourierObjective (F : ℝ → ℂ) (t : ℝ) : ℝ :=
  let u := (FourierTransform.fourier F t).re
  Real.exp (Real.pi * t) * (if t ≤ 0 then u else min u (-u / 3))

/-- Transfer one uniform bound from the rescaled variable to the
original Fourier objective. The factor `2π` is restored by scaling
the integration variable, with the sign split at zero preserved. -/
theorem refined_dual_fourier_bound {δ : ℝ} (hδ : 0 < δ)
    (hBand : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / (3 / 100)),
      δ ≤ (320717 / 250000 : ℝ) ^ 2 * (1 + y ^ 2) -
        4 * dualCosineSquare 241
          (fun j ↦ refinedDualJump j * Real.exp ((j : ℝ) * (3 / 100))) (3 / 100) y) :
    ∃ B : ℝ, 0 ≤ B ∧ B < 320717 / 250000 ∧
      ∀ {F : ℝ → ℂ}, MeasureTheory.Integrable F →
        (∀ t : ℝ, (FourierTransform.fourier F t).im = 0) →
        MeasureTheory.Integrable (refinedFourierObjective F) →
        2 * Real.pi * (∫ t : ℝ, refinedFourierObjective F t) ≤ B * ∫ x : ℝ, ‖F x‖ := by
  obtain ⟨B, hB, hBC, hBound⟩ := refined_dual_objective_of_band hδ hBand
  refine ⟨B, hB, hBC, ?_⟩
  intro F hF him hInt
  let g (t : ℝ) := (FourierTransform.fourier F (Real.pi⁻¹ * t)).re
  have hg (t : ℝ) : (g t : ℂ) =
      ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I) := by
    have hFourier := dual_fourier_eq F (Real.pi⁻¹ * t)
    rw [show Real.pi * (Real.pi⁻¹ * t) = t by
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]] at hFourier
    rw [← hFourier]
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, him]
  have hScale (t : ℝ) : steppedDualObjective g (Real.pi * t) = refinedFourierObjective F t := by
    have hArg : Real.pi⁻¹ * (Real.pi * t) = t := by
      rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    have hSign : Real.pi * t ≤ 0 ↔ t ≤ 0 :=
      ⟨fun ht ↦ nonpos_of_mul_nonpos_right ht Real.pi_pos,
        mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le⟩
    simp only [steppedDualObjective, refinedFourierObjective, g, hArg, hSign]
  have hgInt := (MeasureTheory.integrable_comp_mul_left_iff (steppedDualObjective g)
    Real.pi_ne_zero).mp (by simpa only [hScale] using hInt)
  have he := MeasureTheory.Measure.integral_comp_mul_left (steppedDualObjective g) Real.pi
  simp only [hScale, abs_of_pos (inv_pos.mpr Real.pi_pos), smul_eq_mul] at he
  rw [he, ← mul_assoc, mul_assoc (2 : ℝ), mul_inv_cancel₀ Real.pi_ne_zero, mul_one]
  exact hBound hF g hg hgInt

/-- A positive common Fourier bound below the Appendix B cap implies
the quoted lower bound on the coefficient available to the method. -/
theorem refined_dual_method_threshold {B : ℝ} (hB : 0 < B) (hC : B < 320717 / 250000) :
    (0.27005581768975627061 : ℝ) < 4 / (9 * B ^ 2) := by
  calc
    _ < 4 / (9 * (320717 / 250000 : ℝ) ^ 2) := by norm_num only
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num only)
      (mul_pos (by norm_num only) (sq_pos_of_pos hB))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le hC.le 2) (by norm_num only))

/-- The coefficients of the Appendix B cosine expansion after multiplying
the squared phase numerator by four. The numerical cell checker uses
these frequencies and coefficients on each dyadic interval. -/
noncomputable def refinedDualCosCoeff (k : ℕ) : ℝ :=
  4 * dualLagCoeff 241 (fun j ↦ refinedDualJump j * Real.exp ((j : ℝ) * (3 / 100))) k

/-- The Taylor inequality needed on one leaf: a lower bound for the
polynomial gap must leave room for the fifth-order remainder. -/
@[expose] def refinedDualTaylorCell (δ : ℝ) (p : ℚ × ℚ) : Prop :=
  let c := ((p.1 : ℝ) + (p.2 : ℝ)) / 2
  let r := ((p.2 : ℝ) - (p.1 : ℝ)) / 2
  ∀ y : ℝ, |y - c| ≤ r →
    δ + (∑ k ∈ Finset.range 241, |refinedDualCosCoeff k| *
      (|((k : ℝ) * (3 / 100))| ^ 5 * r ^ 5 / 120)) ≤
    (320717 / 250000 : ℝ) ^ 2 * (1 + y ^ 2) -
      ∑ k ∈ Finset.range 241, refinedDualCosCoeff k *
        Analysis.cosTaylorFour (((k : ℝ) * (3 / 100)) * c) (((k : ℝ) * (3 / 100)) * (y - c))

/-- One dyadic tree per unit interval covers the Appendix B verification
band. The remaining input is the checked Taylor inequality on each leaf,
including its fifth-order remainder. -/
theorem refined_dual_band_of_dyadic {δ : ℝ} (trees : Fin 105 → Analysis.DyadicPartition)
    (hCheck : ∀ (i : Fin 105) (p : ℚ × ℚ),
      p ∈ (trees i).intervals i.val (i.val + 1) → refinedDualTaylorCell δ p) :
    ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / (3 / 100)),
      δ ≤ (320717 / 250000 : ℝ) ^ 2 * (1 + y ^ 2) -
        4 * dualCosineSquare 241
          (fun j ↦ refinedDualJump j * Real.exp ((j : ℝ) * (3 / 100))) (3 / 100) y := by
  intro y hy
  have hPi : Real.pi / (3 / 100 : ℝ) ≤ 105 := by
    apply (div_le_iff₀ (by norm_num only)).mpr
    linarith only [Real.pi_lt_d4]
  obtain ⟨i, p, hp, hR⟩ := Analysis.dyadic_unit_cover trees (by decide) hy.1
    (hy.2.trans hPi)
  have hc := Analysis.cos_sum_gap_of_cell (Finset.range 241) refinedDualCosCoeff
    (fun k ↦ (k : ℝ) * (3 / 100)) hR (hCheck i p hp y hR)
  simpa only [dual_cosine_eq_lags, Finset.mul_sum, refinedDualCosCoeff, mul_assoc] using hc

/-- Preorder encodings of the 105 Appendix B trees. The low bit is the
first node, zero denotes a leaf and one denotes a split. A final one marks
the end. Reproduce them with `refined_dual_partition.py` in PseudoPrimeWork. -/
private def dualTreeCodes : List ℕ := [
  0x9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c9939327f,
  0x9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c9939327f,
  0x93264f264e4c9f2664e4c9f264e4c993e4c9c993c9939327f, 0x93264f264e327265f264e4c9e4c9c993f,
  0x9327264f1938cb27932c9f, 0x253271938c99729f, 0x91c991c659f, 0x92721c99b964f, 0x24c8f12795997,
  0x24c9c6326ce4f, 0x24c7239272ccf, 0x9326493972f, 0x93207e554f, 0x24707933597, 0x91c63267397,
  0x24c849f954f, 0x93188cbcacf, 0x24c1e32672ccf, 0x24c61c99b397, 0x24c3872b367, 0x23221caf2b97,
  0x2324393372e7, 0x223127959f2b, 0x8c3872b36733, 0x247, 0x230e48cb972ce7, 0x904395f955cb,
  0x23078c99cb3673, 0x246464cf2b3cb3, 0x924395cbcacd3, 0x955550f, 0x2540127ff, 0x9108c939f955f,
  0x2448c9339795e57, 0x81f10e57959ab, 0x80f924f2cd5cb, 0x20f0e32cd9acd, 0x2547, 0x25061c64d9b3f,
  0x943107957959f, 0x250c391972cd9f, 0x240f0793359af, 0x9003fe55557, 0x8c8c6465cb9795b,
  0x83c093f95566b, 0x882272fcaaf2b, 0x2111933e57cab3, 0x2224f2bcacd3, 0x250f, 0x22230e567caf,
  0x8718c8cb96739b, 0x2207c93966af2b, 0x9207c659ab973, 0x890e49cb3cbcad, 0x8921cae5f2ad3,
  0x20f249cb966cd3, 0x25550f, 0x904919372ff, 0x2241197e5572f, 0x91230e4d9e5e57,
  0x23241e4cd72e5b, 0x9083cabe55cb, 0x9112795e572d, 0x88c9967cacd3, 0x250f, 0x8310e57959f,
  0x903e13cab357, 0x2490e326733cb97, 0x9230793359e5b, 0x800ffcaaaab, 0x20e1c93967373,
  0x8c1e3196733673, 0x810e57f2aad, 0x81f0e566acd, 0x9553, 0x90921c9b97f, 0x90491972fcaaf,
  0x81e4632cf2cd7, 0x8c41e32cd795b, 0x211849f2acfcab, 0x81e07caacd73, 0x20f11933e566b3,
  0x88c1e559f2b5, 0x955547, 0x2500872bff, 0x903c632ce66f, 0x9103e4cd5e57, 0x21c1e3267359b,
  0x831197959f2b, 0x8c127e55673, 0x8c3872b36733, 0x8872667cacd3, 0x2550f, 0x2424632cf2bf,
  0x224127e5572f, 0x91183cab3e57, 0x90e1c3959b367, 0x21c4632cf959b, 0x2201fcaaaf2b,
  0x8c1e326cd673, 0x88724e59bcad, 0x22319339f2acd, 0x2553, 0x24481f2abf, 0x22483cab972f
]

/-- Read one tree from the low end of an encoding and return its unused bits.
The fuel bounds the depth, and a truncated branch fails to decode. -/
private def decodeDualTree : ℕ → ℕ → Option (Analysis.DyadicPartition × ℕ)
  | 0, _ => none
  | fuel + 1, code =>
    if code % 2 = 0 then some (.leaf, code / 2) else do
      let (left, afterLeft) ← decodeDualTree fuel (code / 2)
      let (right, rest) ← decodeDualTree fuel afterLeft
      some (.split left right, rest)

private theorem dual_tree_codes_valid :
    dualTreeCodes.length = 105 ∧
      ∀ i : Fin 105, (decodeDualTree 13 (dualTreeCodes.getD i 0)).map Prod.snd = some 1 := by
  decide +kernel

/-- The decoded dyadic forest for the Appendix B band. Each source code
decodes successfully and leaves precisely its terminal marker. -/
def refinedDualForest (i : Fin 105) : Analysis.DyadicPartition := by
  let src := decodeDualTree 13 (dualTreeCodes.getD i 0)
  have hv : src.map Prod.snd = some 1 := dual_tree_codes_valid.2 i
  have hs : src.isSome := by
    cases he : src with
    | none =>
      rw [he] at hv
      change (none : Option ℕ) = some 1 at hv
      nomatch hv
    | some _ => rfl
  exact (src.get hs).1

/-- The last input for the Appendix B bound is a positive margin on each
Taylor cell of the decoded forest. The covering, folding and Fourier
arguments then give a strict common bound for every admissible input. -/
theorem refined_dual_fourier_of_cells {δ : ℝ} (hδ : 0 < δ)
    (hCheck : ∀ (i : Fin 105) (p : ℚ × ℚ),
      p ∈ (refinedDualForest i).intervals i.val (i.val + 1) → refinedDualTaylorCell δ p) :
    ∃ B : ℝ, 0 ≤ B ∧ B < 320717 / 250000 ∧
      ∀ {F : ℝ → ℂ}, MeasureTheory.Integrable F →
        (∀ t : ℝ, (FourierTransform.fourier F t).im = 0) →
        MeasureTheory.Integrable (refinedFourierObjective F) →
        2 * Real.pi * (∫ t : ℝ, refinedFourierObjective F t) ≤ B * ∫ x : ℝ, ‖F x‖ :=
  refined_dual_fourier_bound hδ (refined_dual_band_of_dyadic refinedDualForest hCheck)

end PseudoPrime.PrimeTestBounds.MillerRabin
