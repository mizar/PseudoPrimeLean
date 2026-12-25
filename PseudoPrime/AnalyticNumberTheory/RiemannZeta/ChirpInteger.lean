/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout

/-! # A sufficient integer test for one Fourier phase sample -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A residual power divided by its factorial has norm at most two.
The multiplier is at most one from the second coefficient onward. -/
private theorem residual_norm (z : ℂ) (hz : ‖z‖ ≤ 1.571) (j : ℕ) :
    ‖z ^ j / (j.factorial : ℂ)‖ ≤ 2 := by
  rw [norm_div, norm_pow, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
  induction j with
  | zero => norm_num only [pow_zero, Nat.factorial_zero, Nat.cast_one]
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, pow_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one]
      linarith only [hz]
    · have hj : (1 : ℝ) ≤ j := by exact_mod_cast h
      rw [mul_left_comm (2 : ℝ), mul_comm ((j : ℝ) + 1)]
      exact
        mul_le_mul ih (by linarith only [hz, hj]) (norm_nonneg _)
          (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))

/-- Each transform input has mass at most sixteen, from the uniform
residual norm and the common bound on the original weights. -/
theorem chirp_degree_mass {m : ℕ} (w z : Fin m → ℂ) (j : ℕ) (hw : ∑ i, ‖w i‖ ≤ 7.428)
    (hz : ∀ i, ‖z i‖ ≤ 1.571) : ∑ i, ‖w i * (z i ^ j / j.factorial)‖ ≤ 16 := by
  refine le_trans (b := (∑ i, ‖w i‖) * 2) ?_ (by linarith only [hw])
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (residual_norm _ (hz i) j) (norm_nonneg _)

/-- Read the transform exactly in complex coordinates. Its real part
is what the integer Horner evaluation actually consumes. -/
noncomputable def chirpRotated (a b c d : Fin 4096 → ℤ) (k : Fin 4096) : ℂ :=
  chirpOutput a b c d k * chirpValue (c k) (-(d k))

/-- Interpret the result after 11 - j integer steps as the Horner
suffix of the scaled real transform at degree j. -/
noncomputable def chirpSuffix (x : ℕ → ℤ) (h : ℤ) (j : ℕ) : ℝ :=
  (chirpHorner x h (11 - j) : ℝ) / 2 ^ 80

/-- One step of the integer evaluator satisfies the real recurrence
with a single unit of error, including the rotated output rounding. -/
theorem chirp_suffix_step (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) (k : Fin 4096) (h : ℤ)
    {j : ℕ} (hj : j < 11) :
    let x := fun i ↦ chirpRead (a i) (b i) c d k
    |chirpSuffix x h j -
          ((chirpRotated (a j) (b j) c d k).re + (h : ℝ) / 2048 * chirpSuffix x h (j + 1))| ≤
      1 / 2 ^ 80 := by
  dsimp only [chirpSuffix, chirpRotated]
  rw [chirp_horner_step _ _ hj, chirp_dot_eq]
  exact chirp_step_error _ _ _

/-- Numerical conditions on the eleven transform layers of a single block.
The frequency map f and complex columns w,z determine the exact coefficients.
The integer arrays a,b encode the approximate pre-rotated coefficients and
c,d encode the shared inverse chirp. The conditions apply to all output indices. -/
structure ChirpInputs {m : ℕ} (f : Fin m → Fin 4096) (w z : Fin m → ℂ) (a b : ℕ → Fin 4096 → ℤ)
    (c d : Fin 4096 → ℤ) : Prop where
  /-- Number of contributing columns admitted by the rounding budget. -/
  count : m ≤ 5500
  /-- Absolute mass bound before multiplying by residual powers. -/
  mass : ∑ i, ‖w i‖ ≤ 7.428
  /-- Uniform frequency displacement bound on the centered interval. -/
  residual : ∀ i, ‖z i‖ ≤ 1.571
  /-- Real input digits fit the signed offset. -/
  realBound : ∀ j < 11, ∀ i, |a j i| ≤ 17 * 2 ^ 80
  /-- Imaginary input digits fit the signed offset. -/
  imagBound : ∀ j < 11, ∀ i, |b j i| ≤ 17 * 2 ^ 80
  /-- Real parts of the inverse chirp fit the smaller offset. -/
  cosBound : ∀ i, |c i| ≤ 2 * 2 ^ 80
  /-- Imaginary parts of the inverse chirp fit the smaller offset. -/
  sinBound : ∀ i, |d i| ≤ 2 * 2 ^ 80
  /-- Each complex inverse chirp is accurate to one binary unit. -/
  rotation : ∀ i, ‖chirpValue (c i) (d i) - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80
  /-- Each degree groups the approximations to its chirped Taylor coefficients. -/
  columns :
    ∀ j < 11,
      ∃ p : Fin m → ℂ,
        (∀ i, ‖p i - w i * (z i ^ j / j.factorial) * meshChirp (f i).val‖ ≤ 5000000 / 2 ^ 80) ∧
          ∀ i, chirpValue (a j i) (b j i) = chirpBins f p i

/-- With the input conditions, the rotated packed convolution at each
degree meets the coefficient budget of the sample enclosure theorem. -/
theorem chirp_degree_error {m : ℕ} {f : Fin m → Fin 4096} {w z : Fin m → ℂ} {a b : ℕ → Fin 4096 → ℤ}
    {c d : Fin 4096 → ℤ} (hs : ChirpInputs f w z a b c d) (k : Fin 4096) {j : ℕ} (hj : j < 11) :
    ‖chirpRotated (a j) (b j) c d k -
          ∑ i,
            w i * (z i ^ j / j.factorial) *
              Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I)‖ <
      1 / 10 ^ 12 := by
  obtain ⟨p, he, hp⟩ := hs.columns j hj
  refine
    chirp_phase_error hs.count f p (fun i ↦ w i * (z i ^ j / j.factorial)) (a j) (b j) c d k _ _
      (hs.realBound j hj) (hs.imagBound j hj) hs.cosBound hs.sinBound
      (chirp_degree_mass w z j hs.mass hs.residual) he hp hs.rotation
      (chirp_conjugate _ _ k (hs.rotation k)) ?_
  rw [chirpRotated, sub_self, norm_zero]
  norm_num only

/-- A successful test at centered index h implies a bound in thousandths
for the true real phase sum. Output rotation, scaling and Horner rounding
are all discharged by the integer definitions. -/
theorem chirp_integer_sample {m : ℕ} {f : Fin m → Fin 4096} {w z : Fin m → ℂ}
    {a b : ℕ → Fin 4096 → ℤ} {c d : Fin 4096 → ℤ} (hs : ChirpInputs f w z a b c d) (k : Fin 4096)
    (h : ℤ) (hh : |h| ≤ 2048) (limit : ℕ)
    (hc : chirpBelow (chirpHorner (fun i ↦ chirpRead (a i) (b i) c d k) h 11) limit = true) :
    |(∑ i,
            w i * Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I) *
              Complex.exp (z i * (↑((h : ℝ) / 2048) : ℂ))).re| ≤
      limit / 1000 := by
  have ht : |(h : ℝ) / 2048| ≤ 1 := by
    have hu : |(h : ℝ)| ≤ 2048 := by exact_mod_cast hh
    rw [abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2048)]
    linarith only [hu]
  refine
    chirp_below hc
      (chirp_fourier_sample f k w z _ (fun j ↦ chirpRotated (a j) (b j) c d k)
        (chirpSuffix (fun j ↦ chirpRead (a j) (b j) c d k) h) hs.mass hs.residual ht ?_
        (fun _ hj ↦ chirp_degree_error hs k hj) (fun _ hj ↦ chirp_suffix_step a b c d k h hj))
  rw [chirpSuffix, Nat.sub_self, chirpHorner, Int.cast_zero, zero_div]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
