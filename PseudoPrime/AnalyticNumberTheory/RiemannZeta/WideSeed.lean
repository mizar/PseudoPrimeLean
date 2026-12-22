/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideCenters
public import PseudoPrime.Analysis.RationalPhaseTaylor
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters

/-! # Taylor seeds for the mesh of step 1/704 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Factor the real second-order difference as two first-order
complex differences with unit multipliers. -/
private theorem sine_factor {c : ℝ} (hc : |c| ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z + (starRingEnd ℂ) z = ↑(2 * c) ∧ z * (starRingEnd ℂ) z = 1 := by
  let z := Complex.exp (↑(Real.arccos c) * Complex.I)
  have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨z, hn, ?_, ?_⟩
  · rw [Complex.add_conj, show z.re = _ from Complex.exp_ofReal_mul_I_re (Real.arccos c),
      Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2]
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]

/-- If the first N local residuals are bounded by ε, the first difference
in the rotating coordinate grows at most linearly. -/
private theorem sine_first_error {N : ℕ} {e : ℕ → ℝ} {c ε : ℝ} {z : ℂ} (hn : ‖z‖ = 1)
    (ha : z + (starRingEnd ℂ) z = ↑(2 * c)) (hm : z * (starRingEnd ℂ) z = 1) (h0 : e 0 = 0)
    (h1 : |e 1| ≤ ε) (hr : ∀ j : ℕ, j < N → |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ ε) (k : ℕ)
    (hk : k ≤ N) : ‖(e (k + 1) : ℂ) - (starRingEnd ℂ) z * e k‖ ≤ ((k : ℝ) + 1) * ε := by
  induction k with
  | zero =>
    simpa only [h0, Nat.cast_zero, Complex.ofReal_zero, mul_zero, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, zero_add, one_mul] using h1
  | succ k ih =>
    let d := (e (k + 1) : ℂ) - (starRingEnd ℂ) z * e k
    let r := e (k + 2) - 2 * c * e (k + 1) + e k
    have he : (e (k + 2) : ℂ) - (starRingEnd ℂ) z * e (k + 1) = z * d + (r : ℂ) := by
      dsimp only [r, d]
      rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, ← ha, mul_sub, ←
        mul_assoc z ((starRingEnd ℂ) z), hm]
      ring
    rw [he, Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add (ih (Nat.le_of_succ_le hk)) (hr k hk)).trans_eq (by ring)

/-- Quadratic forward error for the sine recurrence. This holds even
when the two roots coincide, without dividing by a small sine. -/
private theorem sine_recurrence_prefix {N : ℕ} {e : ℕ → ℝ} {c ε : ℝ} (hc : |c| ≤ 1) (h0 : e 0 = 0)
    (h1 : |e 1| ≤ ε) (hr : ∀ j : ℕ, j < N → |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ ε) (k : ℕ)
    (hk : k ≤ N) : |e k| ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 * ε := by
  obtain ⟨z, hn, ha, hm⟩ := sine_factor hc
  induction k with
  | zero => rw [h0, abs_zero, Nat.cast_zero, zero_mul, zero_div, zero_mul]
  | succ k ih =>
    have h := norm_le_norm_sub_add (e (k + 1) : ℂ) ((starRingEnd ℂ) z * e k)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj, hn, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h
    rw [Nat.cast_succ]
    exact
      (h.trans
            (add_le_add (sine_first_error hn ha hm h0 h1 hr k (Nat.le_of_succ_le hk))
              (ih (Nat.le_of_succ_le hk)))).trans_eq
        (by ring)

/-- Floor rounding on the 24-place grid loses at most one unit. -/
private theorem seed_floor (q : ℚ) :
    |(⌊q * (10 : ℚ) ^ 24⌋ : ℤ) / (10 ^ 24 : ℝ) - (q : ℝ)| ≤ 1 / 10 ^ 24 := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (q * 10 ^ 24))
  have h2 := (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one (q * 10 ^ 24))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_add,
    Rat.cast_one] at h1 h2
  have hg : (0 : ℝ) < 10 ^ 24 := by norm_num only
  rw [div_sub' hg.ne', abs_div, abs_of_pos hg, div_le_div_iff_of_pos_right hg]
  apply abs_le.mpr
  constructor <;> linarith only [h1, h2]

/-- Clipping to [-1,1] never increases the distance to a true cosine. -/
private theorem seed_clip (n : ℤ) {c : ℝ} (hc : |c| ≤ 1)
    (he : |(n : ℝ) / 10 ^ 24 - c| ≤ 1 / 10 ^ 23) :
    let x : ℤ := max (-(10 ^ 24)) (min (10 ^ 24) n)
    |(x : ℝ) / 10 ^ 24| ≤ 1 ∧ |(x : ℝ) / 10 ^ 24 - c| ≤ 1 / 10 ^ 23 := by
  dsimp only
  rw [Int.cast_max, Int.cast_min, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  rcases le_total (n : ℝ) (10 ^ 24) with h | h
  · rw [min_eq_right h]
    rcases le_total (n : ℝ) (-(10 ^ 24)) with h' | h'
    · rw [max_eq_left h']
      constructor <;> apply abs_le.mpr <;> constructor <;>
        linarith only [h', (abs_le.mp he).1, (abs_le.mp hc).1]
    · rw [max_eq_right h']
      exact ⟨abs_le.mpr ⟨by linarith only [h'], by linarith only [h]⟩, he⟩
  · rw [min_eq_left h, max_eq_right (by norm_num only : -(10 ^ 24 : ℝ) ≤ 10 ^ 24)]
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [h, (abs_le.mp he).2, (abs_le.mp hc).2]

/-- These bounds keep the reduced phase below 6/5 for every center.
They also ensure that the endpoint ordinates stay below 787. -/
theorem wide_range : ∀ i : Fin 480, 14 < wideCenter i ∧ wideCenter i < 786 := by decide +kernel

/-- The exact sine column for one proposed center. -/
@[expose]
noncomputable def wideColumn (r : ℝ) (j : ℕ) : ℝ :=
  2 * Real.sin (r * (j / 704 : ℝ)) / r

/-- Addition and subtraction of the step give the exact recurrence. -/
private theorem wide_column_step (r : ℝ) (j : ℕ) :
    wideColumn r (j + 2) - 2 * Real.cos (r / 704) * wideColumn r (j + 1) + wideColumn r j = 0 := by
  let t := r * (((j + 1 : ℕ) : ℝ) / 704)
  have ha : r * (((j + 2 : ℕ) : ℝ) / 704) = t + r / 704 := by
    dsimp only [t]
    rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  have hb : r * (j / 704 : ℝ) = t - r / 704 := by
    dsimp only [t]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  unfold wideColumn
  rw [ha, hb, Real.sin_add, Real.sin_sub]
  dsimp only [t]
  ring

/-- With 23 decimal places of local accuracy each ordinate contributes
at most 2 × 10⁻¹¹ absolute error at any required grid index. -/
theorem wide_column_error {r c : ℝ} {u : ℕ → ℝ} (hr : 14 ≤ r) (hc : |c| ≤ 1)
    (hd : |c - Real.cos (r / 704)| ≤ 1 / 10 ^ 23) (h0 : u 0 = 0)
    (h1 : |u 1 - wideColumn r 1| ≤ 3 / 10 ^ 23)
    (hu : ∀ j : ℕ, j < 845504 → |u (j + 2) - 2 * c * u (j + 1) + u j| ≤ 1 / 10 ^ 23) {k : ℕ}
    (hk : k ≤ 845504) : |u k - wideColumn r k| ≤ 2 / 10 ^ 11 := by
  let e := fun j ↦ u j - wideColumn r j
  have he : e 0 = 0 := by
    simp only [e, wideColumn, h0, Nat.cast_zero, zero_div, mul_zero, Real.sin_zero, sub_zero]
  have hs (j : ℕ) : |wideColumn r j| ≤ 1 := by
    have hp : 0 < r := by linarith only [hr]
    rw [wideColumn, abs_div, abs_of_pos hp, abs_mul, abs_of_pos two_pos, div_le_iff₀ hp]
    linarith only [hr, Real.abs_sin_le_one (r * (j / 704 : ℝ))]
  have hstep (j : ℕ) (hj : j < 845504) : |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ 3 / 10 ^ 23 := by
    have h := mul_le_mul hd (hs (j + 1)) (abs_nonneg _) (by norm_num only)
    rw [← abs_mul] at h
    dsimp only [e]
    have heq := wide_column_step r j
    apply abs_le.mpr
    constructor <;>
      linarith only [heq, (abs_le.mp h).1, (abs_le.mp h).2, (abs_le.mp (hu j hj)).1,
        (abs_le.mp (hu j hj)).2]
  have he1 : |e 1| ≤ 3 / 10 ^ 23 := h1
  have h := sine_recurrence_prefix hc he he1 hstep k hk
  have hk' : (k : ℝ) ≤ 845504 := by exact_mod_cast hk
  have hb :=
    mul_le_mul hk' (add_le_add_left hk' (1 : ℝ)) (add_nonneg (Nat.cast_nonneg _) one_pos.le)
      (by norm_num only)
  exact h.trans (by linarith only [hb])

/-- A start pair encloses the cosine and first sine value on the
decimal grid; the bound on the cosine ensures stable propagation. -/
@[expose]
def WideStart (r : ℝ) (p : ℤ × ℤ) : Prop :=
  |(p.1 : ℝ) / 10 ^ 24| ≤ 1 ∧
    |(p.1 : ℝ) / 10 ^ 24 - Real.cos (r / 704)| ≤ 1 / 10 ^ 23 ∧
    |(p.2 : ℝ) / 10 ^ 24 - wideColumn r 1| ≤ 1 / 10 ^ 23

/-- Integer starts for the sine recurrence. Clip the rounded cosine
to the closed unit interval to guarantee stability. -/
def wideSeed (r : ℚ) : ℤ × ℤ :=
  let z := Analysis.rationalPhaseTaylor (r / 704) 28
  (max (-(10 ^ 24)) (min (10 ^ 24) ⌊z.1 * 10 ^ 24⌋), ⌊(2 * z.2 / r) * 10 ^ 24⌋)

/-- The Taylor polynomial at a single mesh step approximates both
coordinates with absolute error at most 10⁻²⁴. -/
private theorem wide_seed_taylor {r : ℚ} (hl : (14 : ℝ) ≤ r) (hu : (r : ℝ) ≤ 786) :
    let z := Analysis.rationalPhaseTaylor (r / 704) 28
    |(z.1 : ℝ) - Real.cos (r / 704 : ℝ)| ≤ 1 / 10 ^ 24 ∧
      |(z.2 : ℝ) - Real.sin (r / 704 : ℝ)| ≤ 1 / 10 ^ 24 := by
  have hv : |((r / 704 : ℚ) : ℝ)| ≤ 6 / 5 := by
    rw [Rat.cast_div, Rat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have h :=
    Analysis.norm_phaseTaylor_error (r / 704) 28
      (by
        norm_num only
        linarith only [hv])
  have hp := pow_le_pow_left₀ (abs_nonneg _) hv 28
  have hb :=
    h.trans
      (show |((r / 704 : ℚ) : ℝ)| ^ 28 / (Nat.factorial 28 : ℝ) * 2 ≤ 1 / 10 ^ 24 by
        norm_num only [Nat.factorial]; linarith only [hp])
  rw [← Complex.ofReal_ratCast, Rat.cast_div, Rat.cast_ofNat, mul_comm Complex.I,
    norm_sub_rev] at hb
  have hr := (Complex.abs_re_le_norm _).trans hb
  have hi := (Complex.abs_im_le_norm _).trans hb
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at hr
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at hi
  exact ⟨hr, hi⟩

/-- The rational seed at each of the 480 centers meets all stability
and local error conditions of the integer recurrence. -/
theorem wide_seed_sound (i : Fin 480) : WideStart (wideCenter i) (wideSeed (wideCenter i)) := by
  let r := wideCenter i
  let z := Analysis.rationalPhaseTaylor (r / 704) 28
  have hl : (14 : ℝ) ≤ r := by exact_mod_cast (wide_range i).1.le
  have hu : (r : ℝ) ≤ 786 := by exact_mod_cast (wide_range i).2.le
  have ht := wide_seed_taylor hl hu
  have h1 :=
    seed_clip ⌊z.1 * 10 ^ 24⌋ (Real.abs_cos_le_one (r / 704 : ℝ))
      ((abs_sub_le _ _ _).trans ((add_le_add (seed_floor z.1) ht.1).trans (by norm_num only)))
  refine ⟨h1.1, h1.2, ?_⟩
  have he : |((2 * z.2 / r : ℚ) : ℝ) - wideColumn r 1| ≤ 1 / 10 ^ 24 := by
    have hp : 0 < (r : ℝ) := by linarith only [hl]
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, wideColumn, Nat.cast_one, ← div_eq_mul_one_div,
      ← sub_div, ← mul_sub, abs_div, abs_of_pos hp, abs_mul, abs_of_pos two_pos, div_le_iff₀ hp]
    change 2 * |(z.2 : ℝ) - Real.sin (r / 704 : ℝ)| ≤ _
    have hs : |(z.2 : ℝ) - Real.sin (r / 704 : ℝ)| ≤ 1 / 10 ^ 24 := ht.2
    linarith only [hl, hs]
  exact
    (abs_sub_le _ _ _).trans ((add_le_add (seed_floor (2 * z.2 / r)) he).trans (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
