/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBlockUniform
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRatioGap

/-! # Mean square estimates on the gcd slices -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Integer indices in the dyadic interval (T/2,T]. This is the
domain of each one-dimensional mean square estimate. -/
@[expose]
noncomputable def sieveDyadic (T : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊T / 2⌋₊ ⌊T⌋₊

/-- Casting to the reals identifies the floor endpoints with the
original half-open interval whenever the upper endpoint is positive. -/
theorem sieve_dyadic_mem {T : ℝ} (ht : 0 < T) {m : ℕ} :
    m ∈ sieveDyadic T ↔ (m : ℝ) ∈ Set.Ioc (T / 2) T := by
  rw [sieveDyadic, Finset.mem_Ioc, Nat.floor_lt (half_pos ht).le, Nat.le_floor_iff ht.le,
    Set.mem_Ioc]

/-- Dividing both coordinates by l bounds the multiplicity of every
reduced denominator by D/l. Use the injection into a rectangle and
retain the lower cutoff on the second coordinate. -/
theorem ratio_weight_sum {t : Finset (ℕ × ℕ)} {D V : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V)
    (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ p ∈ t, f (p.2 / l)) ≤ D / l * ∑ n ∈ sieveDyadic (V / l), f n := by
  let e := fun p : ℕ × ℕ ↦ (p.1 / l, p.2 / l)
  let r := Finset.Ioc 0 ⌊D / (l : ℝ)⌋₊ ×ˢ sieveDyadic (V / l)
  have he : Set.InjOn e (t : Set (ℕ × ℕ)) := by
    intro p ha q hb h
    exact
      (ratio_recover (hp p ha).2.2).symm.trans
        ((congrArg (fun a : ℕ × ℕ ↦ (l * a.1, l * a.2)) h).trans (ratio_recover (hp q hb).2.2))
  have hpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hi : t.image e ⊆ r := by
    intro x hx
    obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hb, hg⟩ := hp p h
    have h₁ := Nat.gcd_dvd_left p.1 p.2
    have h₂ := Nat.gcd_dvd_right p.1 p.2
    rw [hg] at h₁ h₂
    refine
      Finset.mem_product.mpr
        ⟨ratio_quotient_mem hl hd ha h₁, (sieve_dyadic_mem (div_pos hv hpos)).mpr ?_⟩
    change (↑(p.2 / l) : ℝ) ∈ _
    rw [Nat.cast_div_charZero h₂, Set.mem_Ioc, div_right_comm V (l : ℝ) 2]
    exact ⟨(div_lt_div_iff_of_pos_right hpos).mpr hb.1, div_le_div_of_nonneg_right hb.2 hpos.le⟩
  apply
    (Finset.sum_le_sum_of_injOn (g := fun p ↦ f p.2) e he hi (fun _ _ ↦ le_rfl)
        (fun _ _ _ ↦ hf _)).trans
  unfold r
  rw [Finset.sum_product]
  change (∑ _ ∈ Finset.Ioc 0 ⌊D / (l : ℝ)⌋₊, ∑ n ∈ sieveDyadic (V / l), f n) ≤ _
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  exact
    mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos hd hpos).le)
      (Finset.sum_nonneg fun _ _ ↦ hf _)

/-- A dyadic mean square estimate for the common majorant f and
two pointwise coefficient bounds give (E7). The first mean is at U,
the second at V/l, including the empty interval below one. -/
theorem sieve_block_of_mean {t : Finset (ℕ × ℕ)} {D V U A P Q : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V)
    (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (hu : 0 < U) (ha : U ^ 3 ≤ A) (a : ℕ → ℂ)
    (B : ℕ × ℕ → ℂ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (f : ℕ → ℝ)
    (hf : ∀ T : ℝ, 0 < T → (∑ n ∈ sieveDyadic T, f n ^ 2) ≤ 2.1 * T)
    (h₁ : ∀ m ∈ sieveDyadic U, ‖a m‖ ≤ P * f m) (h₂ : ∀ p ∈ t, ‖B p‖ ≤ Q * f (p.2 / l)) :
    let R := ratioScale V A l
    ‖∑ m ∈ sieveDyadic U, a m * ∑ p ∈ t, B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))‖ / D ≤
      2.1 * P * Q * (V / (l : ℝ) ^ 2) * (3.61 * Real.sqrt U / R + 6.8 * U * R) := by
  have hs : Set.OrdConnected (sieveDyadic U : Set ℕ) := by
    rw [sieveDyadic, Finset.coe_Ioc]
    exact Set.ordConnected_Ioc
  refine
    sieve_block_uniform hd hv hl hp hu ha a B hs (fun _ h ↦ (sieve_dyadic_mem hu).mp h) hP hQ ?_ ?_
  · apply (Finset.sum_le_sum (fun m h ↦ pow_le_pow_left₀ (norm_nonneg _) (h₁ m h) 2)).trans
    simp only [mul_pow, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (hf U hu) (sq_nonneg P)).trans
    exact le_of_eq (by ring)
  · have he : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hh :=
      (ratio_weight_sum hd hv hl hp (fun n ↦ f n ^ 2) (fun _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hf _ (div_pos hv he)) (div_pos hd he).le)
    apply (Finset.sum_le_sum (fun p h ↦ pow_le_pow_left₀ (norm_nonneg _) (h₂ p h) 2)).trans
    simp only [mul_pow, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg Q)).trans
    exact le_of_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
