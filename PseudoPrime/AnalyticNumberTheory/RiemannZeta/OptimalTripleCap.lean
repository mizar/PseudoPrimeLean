/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLocalFactor

/-! # Explicit finite comparison for both arithmetic Euler products -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The uniform correction tail beyond 64 is the exponential
of the sum of three explicit inverse-power integrals. -/
@[expose]
noncomputable def correctionTail (a b c : ℝ) : ℝ :=
  Real.exp (2.07 * (64 ^ (-a) / a + 64 ^ (-b) / b + 64 ^ (-c) / c))

/-- The tail over a finite set of primes is at most the integral
over all integers beyond the same cutoff. -/
private theorem correction_one_tail {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Finset.Ioc 64 N) {a : ℝ}
    (ha : 0 < a) : (∑ p ∈ s, (p : ℝ) ^ (-(a + 1))) ≤ 64 ^ (-a) / a := by
  have h := sieve_power_tail (N := N) (by decide : 0 < 64) (by linarith only [ha] : 1 < a + 1)
  rw [Nat.cast_ofNat, add_sub_cancel_right, show 1 - (a + 1) = -a by ring] at h
  exact
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg i) _).trans
      h

/-- Apply the local exponential bound, sum its logarithmic costs,
then dominate the resulting finite tails by integrals. -/
private theorem correction_prod_tail {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Finset.Ioc 64 N)
    (hp : ∀ p ∈ s, p.Prime) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∏ p ∈ s, sieveCorrection a b c p) ≤ correctionTail a b c := by
  apply
    (Finset.prod_le_prod₀ (fun p h ↦ sieve_correction_nonneg (hp p h) ha hb hc)
        (fun p h ↦ sieve_correction_le (hp p h) (Finset.mem_Ioc.mp (hs h)).1 ha hb hc)).trans
  rw [← Real.exp_sum, correctionTail, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  exact
    mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (correction_one_tail hs ha) (correction_one_tail hs hb))
        (correction_one_tail hs hc))
      (by norm_num only)

/-- The correction at the initial primes is the only finite
product requiring direct numerical verification. -/
@[expose]
noncomputable def correctionHead (a b c : ℝ) : ℝ :=
  ∏ p ∈ Finset.Icc 2 64 with p.Prime, sieveCorrection a b c p

/-- Separate the finite correction into its exact initial part and
the integral bound. Only cutoffs reaching 64 are needed here. -/
private theorem correction_head_tail {N : ℕ} (hn : 64 ≤ N) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    (∏ p ∈ Finset.Icc 2 N with p.Prime, sieveCorrection a b c p) ≤
      correctionHead a b c * correctionTail a b c := by
  let s := (Finset.Icc 2 N).filter Nat.Prime
  have he : s.filter (fun p ↦ p ≤ 64) = (Finset.Icc 2 64).filter Nat.Prime := by
    ext p
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨⟨h.1.1, h.1.2.trans hn⟩, h.2⟩, h.1.2⟩⟩
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun p ↦ p ≤ 64), he]
  apply
    mul_le_mul_of_nonneg_left _
      (Finset.prod_nonneg fun p h ↦ sieve_correction_nonneg (Finset.mem_filter.mp h).2 ha hb hc)
  apply
    correction_prod_tail (N := N) _ (fun p h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
      ha hb hc
  intro p h
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
  exact Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge h₂, (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).2⟩

/-- The finite comparison expression for the arithmetic triple
sum includes three explicit series caps and two correction factors. -/
@[expose]
noncomputable def tripleCap (a b c : ℝ) : ℝ :=
  correctionHead a b c * correctionTail a b c * sieveZetaCap 64 a * sieveZetaCap 64 b *
    sieveZetaCap 64 c

/-- Restore a single zeta factor while preserving an upper bound
for the other nonnegative terms of the product. -/
private theorem append_zeta {a A B : ℝ} (ha : 1 < a) (s : Finset ℕ) (h : A ≤ B) (hp : 0 ≤ A) :
    A * (∏ p ∈ s with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹) ≤ B * sieveZetaCap 64 a := by
  apply mul_le_mul h (sieve_prod_le_cap s ha (by decide)) _ (hp.trans h)
  exact
    Finset.prod_nonneg fun p he ↦
      inv_nonneg.mpr
        (sub_nonneg.mpr (sieve_prime_power (Finset.mem_filter.mp he).2 (zero_lt_one.trans ha)).2.le)

/-- A finite bound for every triple sum, uniform in z. Extend the
original factors to max(z,64), then extract three geometric factors.
The remainder is controlled by the head and tail estimates. -/
theorem sieve_triple_cap (z : ℕ) {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    sieveTripleSum z a b c ≤ tripleCap a b c := by
  let N := max z 64
  let s := Finset.Icc 2 N
  have ht : (Finset.Icc 2 z).filter Nat.Prime ⊆ s.filter Nat.Prime := by
    intro p h
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp h
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans (le_max_left _ _)⟩, hp⟩
  apply (sieve_triple_euler z a b c).trans
  apply
    (Finset.prod_le_prod_of_subset_of_one_le₀ ht
        (fun _ _ ↦ zero_le_one.trans (sieve_factor_one_le _ _ _ _))
        (fun _ _ _ ↦ sieve_factor_one_le _ _ _ _)).trans
  have h₁ := zero_lt_one.trans ha
  have h₂ := zero_lt_one.trans hb
  have h₃ := zero_lt_one.trans hc
  have hp (u : ℝ) (h : 0 < u) : 0 ≤ ∏ p ∈ s with p.Prime, (1 - (p : ℝ) ^ (-u))⁻¹ :=
    Finset.prod_nonneg fun _ hm ↦
      inv_nonneg.mpr (sub_nonneg.mpr (sieve_prime_power (Finset.mem_filter.mp hm).2 h).2.le)
  have hr : 0 ≤ ∏ p ∈ s with p.Prime, sieveCorrection a b c p :=
    Finset.prod_nonneg fun _ hm ↦ sieve_correction_nonneg (Finset.mem_filter.mp hm).2 h₁ h₂ h₃
  rw [Finset.prod_congr (s₂ := s.filter Nat.Prime) rfl
      (fun p h ↦ sieve_correction_restore (Finset.mem_filter.mp h).2 h₁ h₂ h₃)]
  simp only [Finset.prod_mul_distrib]
  exact
    append_zeta hc s
      (append_zeta hb s (append_zeta ha s (correction_head_tail (le_max_right z 64) h₁ h₂ h₃) hr)
        (mul_nonneg hr (hp a h₁)))
      (mul_nonneg (mul_nonneg hr (hp a h₁)) (hp b h₂))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
