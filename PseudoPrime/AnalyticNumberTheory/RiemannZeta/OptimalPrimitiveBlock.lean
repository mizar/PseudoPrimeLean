/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPrimitiveAxis

/-! # Weighted bounds for primitive sums -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Allow separate positive upper bounds for the two coefficient
sequences. Dividing by them reduces to the normalized estimate (E6). -/
private theorem scaled_frequency_block {t : Finset (ℕ × ℕ)} {D V U A : ℝ} {z d i k : ℕ} (hz : 1 ≤ z)
    (hd : 0 < d) (hD : 0 < D) (hv : 0 < V) (hp : ∀ p ∈ t, p.1 ∈ sieveDyadic D ∧ p.2 ∈ sieveDyadic V)
    (hu : 0 < U) (ha : U ^ 3 ≤ A) (hi : (z : ℝ) ≤ (d : ℝ) * U * 2 ^ i)
    (hk : (z : ℝ) ≤ (d : ℝ) * V * 2 ^ k) {R S : ℝ} (hr : 0 < R) (hs : 0 < S) (a : ℕ → ℂ)
    (B : ℕ × ℕ → ℂ) (h₁ : ∀ m ∈ sieveDyadic U, ‖a m‖ ≤ |windowWeight z (d * m)| * R)
    (h₂ : ∀ p ∈ t, ‖B p‖ ≤ |windowWeight z (d * p.2)| * S) :
    ‖∑ m ∈ sieveDyadic U, a m * ∑ p ∈ t, B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))‖ ≤
      (∑ l ∈ Finset.Ioc 0 ⌊V⌋₊, gcdBlockCost z d i k l U V A) * D * (R * S) := by
  have he :=
    weighted_frequency_block hz hd hD hv hp hu ha hi hk (fun m ↦ a m / R) (fun p ↦ B p / S)
      (fun m hm ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        exact (div_le_iff₀ hr).mpr (h₁ m hm))
      (fun p h ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        exact (div_le_iff₀ hs).mpr (h₂ p h))
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs] at he
  rw [mul_comm R S, ← mul_assoc]
  exact (div_le_iff₀ hr).mp ((div_le_iff₀ hs).mp ((div_le_iff₀ hD).mp he))

/-- The scale of a primitive of order r after the two axis
bounds and the minimum positive frequency have been applied. -/
@[expose]
noncomputable def primitiveScale (r : ℕ) (T U V D : ℝ) : ℝ :=
  D * (primitiveAxis r T * primitiveCap r U * (primitiveCap r V * (1 / (Real.pi * D)) ^ r))

/-- The signed coefficient on one row and frequency pair.
Both Selberg factors are real and independent of the frequency. -/
@[expose]
noncomputable def modeWeight (z d : ℕ) (v : ℕ × ℕ × ℕ) : ℂ :=
  (windowWeight z (d * v.1) : ℂ) * windowWeight z (d * v.2.2)

/-- Estimate the full primitive sum on the dyadic product using
the two normalized coefficient sequences in (E6). -/
theorem primitive_block_le {t : Finset (ℕ × ℕ)} {D V U y : ℝ} {z d i k T : ℕ} (hz : 1 ≤ z)
    (hd : 0 < d) (hD : 0 < D) (hv : 0 < V) (hp : ∀ p ∈ t, p.1 ∈ sieveDyadic D ∧ p.2 ∈ sieveDyadic V)
    (hu : 0 < U) (ht : 0 < T) (ha : U ^ 3 ≤ y / T) (hi : (z : ℝ) ≤ (d : ℝ) * U * 2 ^ i)
    (hk : (z : ℝ) ≤ (d : ℝ) * V * 2 ^ k) (r : ℕ) :
    ‖∑ v ∈ sieveDyadic U ×ˢ t, modeWeight z d v * modePrimitive r (T * v.1 * v.2.2) v.2.1 y‖ ≤
      (∑ l ∈ Finset.Ioc 0 ⌊V⌋₊, gcdBlockCost z d i k l U V (y / T)) * primitiveScale r T U V D := by
  let a := fun m : ℕ ↦ (windowWeight z (d * m) : ℂ) * ((primitiveAxis r T : ℂ) * primitiveAxis r m)
  let B := fun p : ℕ × ℕ ↦
    (windowWeight z (d * p.2) : ℂ) * ((primitiveAxis r p.2 : ℂ) * primitiveFrequency r p.1)
  have ht' : (0 : ℝ) < T := Nat.cast_pos.mpr ht
  have hx : 0 < primitiveAxis r T := div_pos (pow_pos ht' _) ht'
  have hf := pow_pos (one_div_pos.mpr (mul_pos Real.pi_pos hD)) r
  have he :=
    scaled_frequency_block hz hd hD hv hp hu ha hi hk (mul_pos hx (primitive_cap_pos r hu))
      (mul_pos (primitive_cap_pos r hv) hf) a B
      (fun m hm ↦ by
        simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
        exact
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (by simpa only [Complex.norm_real, Real.norm_eq_abs] using primitive_axis_le r hu hm)
              hx.le)
            (abs_nonneg _))
      (fun p h ↦ by
        dsimp only [B]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact
          mul_le_mul_of_nonneg_left
            (mul_le_mul (primitive_axis_le r hv (hp p h).2) (primitive_frequency_le r hD (hp p h).1)
              (norm_nonneg _) (primitive_cap_pos r hv).le)
            (abs_nonneg _))
  rw [primitiveScale, ← mul_assoc, Finset.sum_product]
  apply le_trans (le_of_eq (congrArg norm ?_)) he
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [modeWeight, mode_primitive_split, a, B]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
