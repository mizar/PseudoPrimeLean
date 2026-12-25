/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSliceEnergy
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCellEnergy

/-! # Bilinear reciprocal phase bound at fixed gcd -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The unit frequency character has norm one because its
exponent has vanishing real part. This controls diagonal terms. -/
theorem sieve_phase_unit (x : ℝ) : ‖sievePhase 1 x‖ = 1 := by
  simp only [sievePhase, Int.cast_one, mul_one, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.im_ofNat, zero_add, mul_zero,
    zero_mul, sub_zero, Real.exp_zero]

/-- Multiplication by the conjugate subtracts the two real
arguments, turning a Gram entry into a single phase sum. -/
theorem sieve_phase_sub (x y : ℝ) :
    sievePhase 1 x * starRingEnd ℂ (sievePhase 1 y) = sievePhase 1 (x - y) := by
  simp only [sievePhase, Int.cast_one, mul_one, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_sub]
  congr 1
  ring

/-- For an outer index set s and scale U, the required one-variable
input bounds the phase tU/m for all positive t with constants 7 and 5. -/
@[expose]
def ReciprocalBound (s : Finset ℕ) (U : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ‖∑ m ∈ s, sievePhase 1 (t * U / m)‖ ≤ 7 * Real.sqrt t + 5 * U / Real.sqrt t

/-- The phase matrix on a frequency slice has argument FUα/m.
These columns have unit norm and differences of reciprocal phase. -/
@[expose]
noncomputable def ratioPhase (D V F U : ℝ) (m : ℕ) (p : ℕ × ℕ) : ℂ :=
  sievePhase 1 (F * sieveRatio D V p * U / m)

/-- If the first scaled frequency is larger, its correlation
with the second has positive parameter F times their difference. -/
private theorem ratio_gram_pos {s : Finset ℕ} {D V F U : ℝ} (hf : 0 < F) (hs : ReciprocalBound s U)
    {p q : ℕ × ℕ} (h : sieveRatio D V p < sieveRatio D V q) :
    let d := sieveRatio D V q - sieveRatio D V p
    ‖cellGram s (ratioPhase D V F U) q p‖ ≤ 7 * Real.sqrt (F * d) + 5 * U / Real.sqrt (F * d) := by
  intro d
  have he : cellGram s (ratioPhase D V F U) q p = ∑ m ∈ s, sievePhase 1 (F * d * U / m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    unfold ratioPhase d
    rw [sieve_phase_sub, ← sub_div, ← sub_mul, ← mul_sub]
  rw [he]
  exact hs _ (mul_pos hf (sub_pos.mpr h))

/-- The fixed-gcd bilinear estimate (E3) follows from the
positive one-variable bound. Exchange the two columns for negative
differences, then use the balanced subdivision and Cauchy–Schwarz. -/
theorem sieve_ratio_bilinear {s : Finset ℕ} {t : Finset (ℕ × ℕ)} {D V U F W : ℝ} {l : ℕ}
    (hd : 0 < D) (hv : 0 < V) (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (hu : 0 < U)
    (hf : 0 < F) (hw : 0 < W) (hle : W ≤ D * V / (l : ℝ) ^ 2)
    (hb : W ^ 3 * F = U ^ 2 * (D * V / (l : ℝ) ^ 2)) (A : ℕ → ℂ) (B : ℕ × ℕ → ℂ)
    (hs : (s.card : ℝ) ≤ U) (hr : ReciprocalBound s U) :
    ‖∑ m ∈ s, A m * ∑ p ∈ t, B p * ratioPhase D V F U m p‖ ≤
      Real.sqrt (∑ m ∈ s, ‖A m‖ ^ 2) * Real.sqrt (∑ p ∈ t, ‖B p‖ ^ 2) *
        (Real.sqrt (D * V / (l : ℝ) ^ 2 / W) * (3.61 * Real.sqrt U + 6.8 * W)) := by
  refine
    cell_bilinear s t A B _
      (mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))
          (mul_nonneg (by norm_num only) hw.le)))
      (sieve_slice_energy hd hv hl hp hu hf hw hle hb B _ hs (fun _ _ _ _ ↦ sieve_phase_unit _) ?_)
  intro q hq p hp' hn
  have hm := hw.trans_le hle
  have hg := (one_div_pos.mpr hm).trans_le (sieve_ratio_gap hd hv hl (hp p hp') (hp q hq) hn)
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hg)) with h | h
  · dsimp only
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    exact ratio_gram_pos hf hr h
  · dsimp only
    rw [cell_gram_symm, abs_of_pos (sub_pos.mpr h)]
    exact ratio_gram_pos hf hr h

/-- With F = AD/(UV), the normalized phase is the original
reciprocal argument Aj/(mn) on the fixed-gcd slice. -/
theorem ratio_phase_eq {D V U : ℝ} (hd : 0 < D) (hv : 0 < V) (hu : 0 < U) (A : ℝ) (m : ℕ)
    (p : ℕ × ℕ) :
    ratioPhase D V (A * D / (U * V)) U m p = sievePhase 1 (A * p.1 / ((m : ℝ) * p.2)) := by
  have he : A * D / (U * V) * (V / D) * U = A := by
    rw [div_mul_div_comm, mul_right_comm A D V, mul_assoc A V D, mul_assoc U V D,
      mul_div_mul_right _ _ (mul_pos hv hd).ne', div_mul_cancel₀ _ hu.ne']
  unfold ratioPhase sieveRatio
  congr 1
  rw [mul_comm ((p.1 : ℝ) / p.2), ← mul_assoc, mul_right_comm _ ((p.1 : ℝ) / p.2) U, he, ←
    mul_div_assoc, div_div, mul_comm (p.2 : ℝ)]

/-- The balanced width cannot exceed the mass M when U² ≤ FM².
Cube the desired inequality and cancel the positive frequency. -/
theorem ratio_width_le {U F M W : ℝ} (hf : 0 < F) (hm : 0 < M) (hw : 0 < W)
    (hb : W ^ 3 * F = U ^ 2 * M) (h : U ^ 2 ≤ F * M ^ 2) : W ≤ M := by
  apply (pow_le_pow_iff_left₀ hw.le hm.le (by norm_num only : (3 : ℕ) ≠ 0)).mp
  apply (mul_le_mul_iff_left₀ hf).mp
  rw [hb, mul_comm (M ^ 3), pow_succ M 2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hm.le

/-- For a nonempty slice, l ≤ D,V gives l⁴ ≤ D³V.
Together with U³ ≤ A this is exactly the balance condition
U² ≤ FM² for F = AD/(UV) and M = DV/l². -/
theorem ratio_balance {D V U A : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V) (hu : 0 < U) (hl : 0 < l)
    (ha : U ^ 3 ≤ A) {p : ℕ × ℕ} (hp : RatioPair D V l p) :
    U ^ 2 ≤ A * D / (U * V) * (D * V / (l : ℝ) ^ 2) ^ 2 := by
  have hj : (l : ℝ) ≤ D :=
    (Nat.cast_le.mpr
          (Nat.le_of_dvd (Nat.cast_pos.mp ((half_pos hd).trans hp.1.1))
            (hp.2.2 ▸ Nat.gcd_dvd_left p.1 p.2 : l ∣ p.1))).trans
      hp.1.2
  have hn : (l : ℝ) ≤ V :=
    (Nat.cast_le.mpr
          (Nat.le_of_dvd (Nat.cast_pos.mp ((half_pos hv).trans hp.2.1.1))
            (hp.2.2 ▸ Nat.gcd_dvd_right p.1 p.2 : l ∣ p.2))).trans
      hp.2.1.2
  have he : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have ht := mul_le_mul (pow_le_pow_left₀ he.le hj 3) hn he.le (pow_pos hd 3).le
  rw [div_pow, div_mul_div_comm, le_div_iff₀ (mul_pos (mul_pos hu hv) (pow_pos (pow_pos he _) _))]
  have hk := mul_le_mul ha ht (mul_pos (pow_pos he 3) he).le ((pow_pos hu 3).le.trans ha)
  linarith only [mul_le_mul_of_nonneg_right hk hv.le]

/-- Formula (E3) for a nonempty fixed-gcd block in the original
coordinates. The only analytic input is the positive reciprocal
sum estimate on the outer index set. -/
theorem sieve_reciprocal_block {s : Finset ℕ} {t : Finset (ℕ × ℕ)} {D V U A W : ℝ} {l : ℕ}
    (hd : 0 < D) (hv : 0 < V) (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (ht : t.Nonempty)
    (hu : 0 < U) (ha : U ^ 3 ≤ A) (hw : 0 < W)
    (hb : W ^ 3 * (A * D / (U * V)) = U ^ 2 * (D * V / (l : ℝ) ^ 2)) (a : ℕ → ℂ) (B : ℕ × ℕ → ℂ)
    (hs : (s.card : ℝ) ≤ U) (hr : ReciprocalBound s U) :
    ‖∑ m ∈ s, a m * ∑ p ∈ t, B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))‖ ≤
      Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2) * Real.sqrt (∑ p ∈ t, ‖B p‖ ^ 2) *
        (Real.sqrt (D * V / (l : ℝ) ^ 2 / W) * (3.61 * Real.sqrt U + 6.8 * W)) := by
  obtain ⟨p, h⟩ := ht
  have hf := div_pos (mul_pos ((pow_pos hu 3).trans_le ha) hd) (mul_pos hu hv)
  have hm : 0 < D * V / (l : ℝ) ^ 2 := div_pos (mul_pos hd hv) (pow_pos (Nat.cast_pos.mpr hl) _)
  have he := ratio_width_le hf hm hw hb (ratio_balance hd hv hu hl ha (hp p h))
  simpa only [ratio_phase_eq hd hv hu] using
    sieve_ratio_bilinear hd hv hl hp hu hf hw he hb a B hs hr

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
