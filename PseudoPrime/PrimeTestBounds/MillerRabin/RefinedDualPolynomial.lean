/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.TrigonometricTaylorError
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The trigonometric polynomial for a finite stepped Fourier weight -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first `m` real coefficients with phases of frequency `j * h`.
This is the numerator of the transform of a stepped exponential weight. -/
noncomputable def dualPhaseSum (m : ℕ) (a : ℕ → ℝ) (h x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, (a j : ℂ) * Complex.exp ((-((j : ℝ) * h * x) : ℝ) * Complex.I)

/-- Expand the square of the numerator using all pairs of input indices.
The Fourier phase of a pair is the cosine at the difference frequency. -/
noncomputable def dualCosineSquare (m : ℕ) (a : ℕ → ℝ) (h x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, a i * a j * Real.cos (((i : ℝ) - (j : ℝ)) * h * x)

private theorem dual_phase_pair_re (a b u v : ℝ) :
    ((starRingEnd ℂ) ((a : ℂ) * Complex.exp ((-u : ℝ) * Complex.I)) *
          ((b : ℂ) * Complex.exp ((-v : ℝ) * Complex.I))).re =
      a * b * Real.cos (u - v) := by
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  rw [show
      ((a : ℂ) * Complex.exp ((-u : ℝ) * -Complex.I)) *
          ((b : ℂ) * Complex.exp ((-v : ℝ) * Complex.I)) =
        (↑a * ↑b) * (Complex.exp ((-u : ℝ) * -Complex.I) * Complex.exp ((-v : ℝ) * Complex.I))
      by ring,
    ← Complex.exp_add]
  rw [show ((-u : ℝ) : ℂ) * -Complex.I + ((-v : ℝ) : ℂ) * Complex.I = ((u - v : ℝ) : ℂ) * Complex.I
      by
      push_cast; ring]
  rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re]

/-- The squared norm of the phased sum equals its real cosine expansion.
Complex conjugation negates the phase, so only differences appear. -/
theorem dual_phase_sq_eq_cosine (m : ℕ) (a : ℕ → ℝ) (h x : ℝ) :
    ‖dualPhaseSum m a h x‖ ^ 2 = dualCosineSquare m a h x := by
  have he := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := dualPhaseSum m a h x))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at he
  rw [he, dualPhaseSum, dualCosineSquare, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum, dual_phase_pair_re]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  rw [show (i : ℝ) * h * x - (j : ℝ) * h * x = ((i : ℝ) - (j : ℝ)) * h * x by ring]

private theorem dual_cosine_even (m : ℕ) (a : ℕ → ℝ) (h x : ℝ) :
    dualCosineSquare m a h (-x) = dualCosineSquare m a h x := by
  simp only [dualCosineSquare, mul_neg, Real.cos_neg]

private theorem dual_cosine_shift (m : ℕ) (a : ℕ → ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) (k : ℤ) :
    dualCosineSquare m a h (x + (k : ℝ) * (2 * Real.pi / h)) = dualCosineSquare m a h x := by
  unfold dualCosineSquare
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  have he : h * (2 * Real.pi / h) = 2 * Real.pi := by rw [mul_comm, div_mul_cancel₀ _ hh.ne']
  rw [show
      ((i : ℝ) - (j : ℝ)) * h * (x + (k : ℝ) * (2 * Real.pi / h)) =
        ((i : ℝ) - (j : ℝ)) * h * x + ((((i : ℤ) - (j : ℤ)) * k : ℤ) : ℝ) * (2 * Real.pi)
      by
      push_cast
      calc
        _ = ((i : ℝ) - (j : ℝ)) * h * x + ((i : ℝ) - (j : ℝ)) * k * (h * (2 * Real.pi / h)) := by
          ring
        _ = _ := by rw [he],
    Real.cos_add_int_mul_two_pi]

/-- Every real argument has a representative in the nonnegative half
period with the same cosine sum and no larger absolute value. -/
theorem dual_cosine_fold (m : ℕ) (a : ℕ → ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) (Real.pi / h),
      y ≤ |x| ∧ dualCosineSquare m a h y = dualCosineSquare m a h x := by
  have hAbs (t : ℝ) : dualCosineSquare m a h |t| = dualCosineSquare m a h t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, dual_cosine_even]
  by_cases hx : |x| ≤ Real.pi / h
  · exact ⟨|x|, ⟨abs_nonneg _, hx⟩, le_rfl, hAbs x⟩
  let p := 2 * Real.pi / h
  have hp : 0 < p := div_pos (mul_pos (by norm_num only) Real.pi_pos) hh
  let z := toIcoMod hp (-(Real.pi / h)) x
  have hz := toIcoMod_mem_Ico hp (-(Real.pi / h)) x
  have hzUpper : z ≤ Real.pi / h := by
    have hf : -(Real.pi / h) + p = Real.pi / h := by
      dsimp only [p]; ring
    exact hz.2.le.trans_eq hf
  have hzAbs : |z| ≤ Real.pi / h := abs_le.mpr ⟨hz.1, hzUpper⟩
  refine ⟨|z|, ⟨abs_nonneg _, hzAbs⟩, hzAbs.trans (le_of_not_ge hx), (hAbs z).trans ?_⟩
  have hRep := toIcoMod_add_toIcoDiv_mul hp (-(Real.pi / h)) x
  exact
    (dual_cosine_shift m a hh z (toIcoDiv hp (-(Real.pi / h)) x)).symm.trans
      (congrArg (dualCosineSquare m a h) hRep)

/-- A uniform positive squared gap on the folded band yields a smaller
global numerator cap after division by `sqrt (1 + x²)`. -/
theorem dual_phase_sq_cap_of_band {m : ℕ} {a : ℕ → ℝ} {h C δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    (hBand :
      ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / h), δ ≤ C ^ 2 * (1 + y ^ 2) - 4 * dualCosineSquare m a h y)
    (x : ℝ) :
    4 * ‖dualPhaseSum m a h x‖ ^ 2 / (1 + x ^ 2) ≤ C ^ 2 - δ / (1 + (Real.pi / h) ^ 2) := by
  obtain ⟨y, hy, hyx, hEq⟩ := dual_cosine_fold m a hh x
  have hPos (z : ℝ) : 0 < 1 + z ^ 2 := by linarith only [sq_nonneg z]
  have hNorm : ‖dualPhaseSum m a h y‖ ^ 2 = ‖dualPhaseSum m a h x‖ ^ 2 := by
    rw [dual_phase_sq_eq_cosine, dual_phase_sq_eq_cosine, hEq]
  have hden := add_le_add_right (pow_le_pow_left₀ hy.1 hyx 2) 1
  rw [sq_abs] at hden
  have hB := hBand y hy
  rw [← dual_phase_sq_eq_cosine] at hB
  calc
    _ ≤ 4 * ‖dualPhaseSum m a h y‖ ^ 2 / (1 + y ^ 2) := by
      rw [hNorm]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) (sq_nonneg _)) (hPos y) hden
    _ ≤ (C ^ 2 * (1 + y ^ 2) - δ) / (1 + y ^ 2) :=
      div_le_div_of_nonneg_right (by linarith only [hB]) (hPos y).le
    _ = C ^ 2 - δ / (1 + y ^ 2) := by rw [sub_div, mul_div_cancel_right₀ _ (hPos y).ne']
    _ ≤ _ :=
      sub_le_sub_left
        (div_le_div_of_nonneg_left hδ (hPos y) (add_le_add_right (pow_le_pow_left₀ hy.1 hy.2 2) 1))
        _

/-- A positive squared gap on the band gives a uniform norm bound strictly
below the proposed bound for the transform of the stepped weight. -/
theorem dual_phase_cap_of_band {m : ℕ} {a : ℕ → ℝ} {h C δ : ℝ} (hh : 0 < h) (hC : 0 < C)
    (hδ : 0 < δ)
    (hBand :
      ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / h), δ ≤ C ^ 2 * (1 + y ^ 2) - 4 * dualCosineSquare m a h y) :
    ∃ B : ℝ,
      0 ≤ B ∧ B < C ∧ ∀ x : ℝ, 2 * ‖dualPhaseSum m a h x / (1 - (x : ℂ) * Complex.I)‖ ≤ B := by
  let K := C ^ 2 - δ / (1 + (Real.pi / h) ^ 2)
  have hK : 0 ≤ K :=
    (div_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _))
          (by linarith only [sq_nonneg (0 : ℝ)])).trans
      (dual_phase_sq_cap_of_band hh hδ.le hBand 0)
  have hKC : K < C ^ 2 := sub_lt_self _ (div_pos hδ (by linarith only [sq_nonneg (Real.pi / h)]))
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hC.le).mp (by rwa [Real.sq_sqrt hK])
  intro x
  apply (sq_le_sq₀ (mul_nonneg (by norm_num only) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
  have hDen : ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ ^ 2 = 1 + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [Real.sq_sqrt hK, norm_div, mul_pow, div_pow, hDen]
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num only]
  rw [← mul_div_assoc]
  exact dual_phase_sq_cap_of_band hh hδ.le hBand x

/-- The cosine coefficient for lag `k` is the finite autocorrelation
at that lag, doubled for positive lags. Only overlapping indices occur. -/
noncomputable def dualLagCoeff (m : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 else 2) * ∑ i ∈ Finset.range (m - k), a i * a (i + k)

private theorem dual_upper_pairs_eq_lags (m : ℕ) (a : ℕ → ℝ) (h x : ℝ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ p ∈ ((Finset.range m).product (Finset.range m)).filter (fun p ↦ p.1 ≤ p.2 ∧ P (p.2 - p.1)),
        a p.1 * a p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * h * x)) =
      ∑ k ∈ (Finset.range m).filter P,
        ∑ i ∈ Finset.range (m - k), a i * a (i + k) * Real.cos ((k : ℝ) * h * x) := by
  rw [Finset.sum_sigma']
  refine
    Finset.sum_nbij' (fun p ↦ (⟨p.2 - p.1, p.1⟩ : Σ _ : ℕ, ℕ)) (fun q ↦ (q.2, q.2 + q.1)) ?_ ?_ ?_
      ?_ ?_
  · intro p hp
    obtain ⟨hm, hle, hP⟩ := Finset.mem_filter.mp hp
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hm).2
    refine
      Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt hj), hP⟩,
          Finset.mem_range.mpr ?_⟩
    apply lt_tsub_iff_right.mpr
    rw [Nat.add_sub_of_le hle]
    exact hj
  · intro k hk
    obtain ⟨hk', hi⟩ := Finset.mem_sigma.mp hk
    have hj := lt_tsub_iff_right.mp (Finset.mem_range.mp hi)
    have hle := Nat.le_add_right k.2 k.1
    refine
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hle.trans_lt hj), Finset.mem_range.mpr hj⟩,
          hle, ?_⟩
    simpa only [Nat.add_sub_cancel_left] using (Finset.mem_filter.mp hk').2
  · intro p hp
    have hle := (Finset.mem_filter.mp hp).2.1
    change (p.1, p.1 + (p.2 - p.1)) = p
    rw [Nat.add_sub_of_le hle]
  · intro p _
    change (⟨p.2 + p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ) = p
    rw [Nat.add_sub_cancel_left]
  · intro p hp
    have hle := (Finset.mem_filter.mp hp).2.1
    dsimp only
    rw [Nat.add_sub_of_le hle, Nat.cast_sub hle,
      show ((p.2 : ℝ) - (p.1 : ℝ)) * h * x = -(((p.1 : ℝ) - (p.2 : ℝ)) * h * x) by ring,
      Real.cos_neg]

/-- Collect the pair expansion by lag. The result has one term for each
frequency and is the expression used by the rational grid checker. -/
theorem dual_cosine_eq_lags (m : ℕ) (a : ℕ → ℝ) (h x : ℝ) :
    dualCosineSquare m a h x =
      ∑ k ∈ Finset.range m, dualLagCoeff m a k * Real.cos ((k : ℝ) * h * x) := by
  let S := (Finset.range m).product (Finset.range m)
  let f (p : ℕ × ℕ) := a p.1 * a p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * h * x)
  have hSwap :
    (∑ p ∈ S.filter (fun p ↦ ¬p.1 ≤ p.2), f p) = ∑ p ∈ S.filter (fun p ↦ p.1 < p.2), f p := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    · intro p hp
      obtain ⟨hM, hOrd⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, lt_of_not_ge hOrd⟩
    · intro p hp
      obtain ⟨hM, hOrd⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, not_le.mpr hOrd⟩
    · intro p _
      dsimp only [f, Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (a p.2) (a p.1),
        show ((p.2 : ℝ) - (p.1 : ℝ)) * h * x = -(((p.1 : ℝ) - (p.2 : ℝ)) * h * x) by ring,
        Real.cos_neg]
  have hUp := dual_upper_pairs_eq_lags m a h x (fun _ ↦ True)
  have hStrict := dual_upper_pairs_eq_lags m a h x (fun k ↦ 0 < k)
  simp only [and_true, Finset.filter_true] at hUp
  have hFilter : S.filter (fun p ↦ p.1 ≤ p.2 ∧ 0 < p.2 - p.1) = S.filter (fun p ↦ p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, tsub_pos_iff_lt]
    exact ⟨fun hp ↦ ⟨hp.1, hp.2.2⟩, fun hp ↦ ⟨hp.1, hp.2.le, hp.2⟩⟩
  change (∑ p ∈ S.filter (fun p ↦ p.1 ≤ p.2 ∧ 0 < p.2 - p.1), f p) = _ at hStrict
  rw [hFilter] at hStrict
  change (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f (i, j)) = _
  rw [← Finset.sum_product]
  change (∑ p ∈ S, f p) = _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 ≤ p.2) f, hSwap]
  rw [hUp, hStrict, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [dualLagCoeff, mul_assoc (if k = 0 then (1 : ℝ) else 2), Finset.sum_mul]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp only [hk, not_lt_zero, ite_false, ite_true, add_zero, one_mul]
  simp only [hk, ne_of_gt hk, ite_true, ite_false, two_mul]

/-- A covered family of cells with checked polynomial gaps supplies the
positive band gap needed by the global transform estimate. -/
theorem dual_band_of_cells {ι : Type*} {m : ℕ} {a : ℕ → ℝ} {h C δ : ℝ} (center radius : ι → ℝ)
    (hCover : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / h), ∃ i, |y - center i| ≤ radius i)
    (hCheck :
      ∀ i y,
        |y - center i| ≤ radius i →
          δ +
              (∑ k ∈ Finset.range m,
                |4 * dualLagCoeff m a k| * (|((k : ℝ) * h)| ^ 5 * (radius i) ^ 5 / 120)) ≤
            C ^ 2 * (1 + y ^ 2) -
              ∑ k ∈ Finset.range m,
                (4 * dualLagCoeff m a k) *
                  Analysis.cosTaylorFour (((k : ℝ) * h) * center i)
                    (((k : ℝ) * h) * (y - center i))) :
    ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / h),
      δ ≤ C ^ 2 * (1 + y ^ 2) - 4 * dualCosineSquare m a h y := by
  intro y hy
  obtain ⟨i, hi⟩ := hCover y hy
  have h :=
    Analysis.cos_sum_gap_of_cell (Finset.range m) (fun k ↦ 4 * dualLagCoeff m a k)
      (fun k ↦ (k : ℝ) * h) hi (hCheck i y hi)
  simpa only [dual_cosine_eq_lags, Finset.mul_sum, mul_assoc] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
