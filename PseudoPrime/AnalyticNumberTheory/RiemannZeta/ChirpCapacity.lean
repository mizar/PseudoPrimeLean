/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpGroup
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Interpreting the two packed projections as a complex polynomial -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Interpret two integer projections at their product scale. The midpoint
weight denominator is deliberately left out until the final comparison. -/
noncomputable def chirpPair (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + p.2 * Complex.I) / 2 ^ 160

/-- The contribution at one index of a list of weighted layers agrees
with the sum of the corresponding complex coefficients. -/
private theorem point_list (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) (k : Fin 4096) (w : ℕ → ℤ)
    (js : List ℕ) :
    chirpPair (chirpPoint (js.map fun j ↦ chirpLayer (a j) (b j) c d) (js.map w) k.val) =
      (js.map fun j ↦ (w j : ℂ) * chirpOutput (a j) (b j) c d k).sum := by
  induction js with
  | nil =>
    simp only [chirpPair, chirpPoint, List.map_nil, List.zip_nil_left, List.foldr_nil,
      Int.cast_zero, zero_mul, add_zero, zero_div, List.sum_nil]
  | cons i js ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, ← ih]
    unfold chirpPair chirpPoint
    simp only [List.zip_cons_cons, List.foldr_cons, chirpLayer, chirp_product_read, chirpOutput,
      Int.cast_add, Int.cast_mul, Int.cast_sub]
    ring

/-- The signed output of the two integer projections equals the complex
sum of all eleven convolution layers in increasing Taylor order. -/
theorem chirp_point_eq (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) (k : Fin 4096) (G r : ℕ) :
    chirpPair (chirpPoint (chirpLayers a b c d 11) (chirpWeights G r) k.val) =
      ∑ j ∈ Finset.range 11, (chirpWeight G r j : ℂ) * chirpOutput (a j) (b j) c d k := by
  have h := point_list a b c d k (chirpWeight G r) ((List.range 11).map (fun i ↦ 10 - i))
  rw [← Finset.sum_range_reflect, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simpa only [chirpLayers, chirpWeights, List.map_map, Function.comp_def, Nat.reduceSub] using h

/-- The norm of the decoded pair is at most the scaled integer 1-norm.
Conversely the latter is at most twice the norm. The reverse estimate
discharges the capacity condition before using the packed mask. -/
theorem chirp_pair_bounds (p : ℤ × ℤ) :
    ‖chirpPair p‖ ≤ (↑(|p.1| + |p.2| : ℤ) : ℝ) / 2 ^ 160 ∧
      (↑(|p.1| + |p.2| : ℤ) : ℝ) / 2 ^ 160 ≤ 2 * ‖chirpPair p‖ := by
  have he : (↑(|p.1| + |p.2| : ℤ) : ℝ) / 2 ^ 160 = |(chirpPair p).re| + |(chirpPair p).im| := by
    rw [chirpPair, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow, Complex.div_ofReal_re,
      Complex.div_ofReal_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.intCast_re, Complex.intCast_im, neg_zero, add_zero, zero_add, Int.cast_add,
      Int.cast_abs, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 160 by norm_num only), add_div]
  rw [he, two_mul]
  exact
    ⟨Complex.norm_le_abs_re_add_abs_im _,
      add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)⟩

/-- The weight denominator never exceeds 21000 in the five bands.
Rounding a midpoint power therefore gives an integer of modulus ≤ 21001. -/
private theorem weight_norm {G r : ℕ} (hG : G ≤ 21000) (hr : r < 128) (j : ℕ) :
    ‖(chirpWeight G r j : ℂ)‖ ≤ 21001 := by
  have hw := chirp_weight_error G r j
  have hm := pow_le_one₀ (abs_nonneg _) (n := j) (chirp_center_le hr)
  have hu := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) G)
  rw [← abs_pow, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) G), ← abs_mul] at hu
  have hn : (G : ℝ) ≤ 21000 := by exact_mod_cast hG
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) G)] at hu
  exact
    abs_le.mpr
      ⟨by linarith only [(abs_le.mp hw).1, (abs_le.mp hu).1, hn], by
        linarith only [(abs_le.mp hw).2, (abs_le.mp hu).2, hn]⟩

/-- Exact transform coefficient at frequency k with the Fourier character
absorbed into the weight. This normalization uses the exact output chirp. -/
noncomputable def chirpTerm {m : ℕ} (f : Fin m → Fin 4096) (w z : Fin m → ℂ) (k : Fin 4096)
    (j : ℕ) : ℂ :=
  ∑ i,
    w i * (z i ^ j / j.factorial) *
      Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I)

/-- Multiplication by the exact character preserves the norm of each weight. -/
theorem chirp_char_norm (k f : Fin 4096) :
    ‖Complex.exp (2 * Real.pi * (k.val : ℂ) * f.val / 4096 * Complex.I)‖ = 1 := by
  have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * k.val * f.val / 4096)
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_ofNat] at h
  exact h

variable {m : ℕ} {f : Fin m → Fin 4096} {w z : Fin m → ℂ} {a b : ℕ → Fin 4096 → ℤ}
  {c d : Fin 4096 → ℤ}

/-- The grouped test may use the exact output rotation in its proof:
a norm bound is unchanged by this unit factor. -/
theorem chirp_exact_error (hs : ChirpInputs f w z a b c d) (k : Fin 4096) {j : ℕ} (hj : j < 11) :
    ‖chirpOutput (a j) (b j) c d k * meshChirp k.val - chirpTerm f w z k j‖ < 1 / 10 ^ 12 := by
  obtain ⟨p, he, hp⟩ := hs.columns j hj
  refine
    chirp_phase_error hs.count f p (fun i ↦ w i * (z i ^ j / j.factorial)) (a j) (b j) c d k
      (meshChirp k.val) _ (hs.realBound j hj) (hs.imagBound j hj) hs.cosBound hs.sinBound
      (chirp_degree_mass w z j hs.mass hs.residual) he hp hs.rotation ?_ ?_
  · rw [sub_self, norm_zero]
    norm_num only
  · rw [sub_self, norm_zero]
    norm_num only

/-- Every degree of a valid block has exact transform mass at most 16. -/
theorem chirp_term_norm (hs : ChirpInputs f w z a b c d) (k : Fin 4096) (j : ℕ) :
    ‖chirpTerm f w z k j‖ ≤ 16 := by
  unfold chirpTerm
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, chirp_char_norm, mul_one] using chirp_degree_mass w z j hs.mass hs.residual

/-- Each unrotated coefficient has norm at most 17 before the midpoint
weights are applied. The unit output rotation costs nothing in norm. -/
theorem chirp_output_norm (hs : ChirpInputs f w z a b c d) (k : Fin 4096) {j : ℕ} (hj : j < 11) :
    ‖chirpOutput (a j) (b j) c d k‖ ≤ 17 := by
  have h :=
    norm_le_norm_sub_add (chirpOutput (a j) (b j) c d k * meshChirp k.val) (chirpTerm f w z k j)
  rw [norm_mul, norm_meshChirp, mul_one] at h
  linarith only [h, chirp_exact_error hs k hj, chirp_term_norm hs k j]

/-- The signed capacity condition holds throughout a valid transform row
because eleven weighted terms of norm at most 17 fit below 2^198. -/
theorem chirp_point_capacity (hs : ChirpInputs f w z a b c d) {G r : ℕ} (hG : G ≤ 21000)
    (hr : r < 128) (k : Fin 4096) :
    let p := chirpPoint (chirpLayers a b c d 11) (chirpWeights G r) k.val
    |p.1| + |p.2| ≤ 2 ^ 198 := by
  intro p
  have hp : ‖chirpPair p‖ ≤ 11 * (21001 * 17) := by
    unfold p
    rw [chirp_point_eq]
    refine (norm_sum_le _ _).trans ?_
    have hu :=
      Finset.sum_le_card_nsmul (Finset.range 11)
        (fun j ↦ ‖(chirpWeight G r j : ℂ) * chirpOutput (a j) (b j) c d k‖) (21001 * 17)
        (fun j hj ↦ by
          rw [norm_mul]
          exact
            mul_le_mul (weight_norm hG hr j) (chirp_output_norm hs k (Finset.mem_range.mp hj))
              (norm_nonneg _) (by norm_num only))
    simpa only [Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] using hu
  have hu := (chirp_pair_bounds p).2
  have hi : (↑(|p.1| + |p.2| : ℤ) : ℝ) ≤ 2 ^ 198 := by
    norm_num only at hu
    linarith only [hu, hp]
  exact_mod_cast hi

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
