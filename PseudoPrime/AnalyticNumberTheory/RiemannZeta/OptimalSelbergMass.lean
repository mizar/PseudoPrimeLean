/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSelbergProduct

/-! # A linear bound for the Selberg weight numerator -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The count of positive multiples of d through z is at most z/d.
Use the real interval count with lower endpoint zero. -/
private theorem window_multiple_upper (z : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ k ∈ Finset.Ioc 0 z, if d ∣ k then (1 : ℝ) else 0) ≤ (z : ℝ) / d := by
  have h := window_multiple_count le_rfl (Nat.cast_nonneg z) hd
  rw [Nat.floor_zero, Nat.floor_natCast, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero] at h
  rw [h]
  exact Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- For each squarefree divisor of P, the divisor ratio is the sum
of the excess weights indexed by divisors of P that divide the index. -/
private theorem window_ratio_filter {P k : ℕ} (hp : Squarefree P) (hk : k ∈ P.divisors) :
    (∑ d ∈ k.divisors, (d : ℝ)) / k.totient =
      ∑ d ∈ P.divisors, if d ∣ k then windowExcess d else 0 := by
  have hd := Nat.dvd_of_mem_divisors hk
  have he : P.divisors.filter (fun d ↦ d ∣ k) = k.divisors := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    exact
      ⟨fun h ↦ ⟨h.2, ne_zero_of_dvd_ne_zero hp.ne_zero hd⟩, fun h ↦
        ⟨⟨h.1.trans hd, hp.ne_zero⟩, h.1⟩⟩
  rw [window_ratio_eq (hp.squarefree_of_dvd hd), ← Finset.sum_filter, he]

/-- Enlarge the squarefree summation to all positive integers up to z.
After reversing the sums each divisor contributes at most z/d copies
of its nonnegative excess. -/
private theorem window_ratio_upper {P : ℕ} (hp : Squarefree P) (z : ℕ) :
    (∑ k ∈ P.divisors with k ≤ z, (∑ d ∈ k.divisors, (d : ℝ)) / k.totient) ≤
      z * ∑ d ∈ P.divisors, windowExcess d / d := by
  let f := fun k d : ℕ ↦ if d ∣ k then windowExcess d else 0
  calc
    _ = ∑ k ∈ P.divisors with k ≤ z, ∑ d ∈ P.divisors, f k d :=
      Finset.sum_congr rfl fun _ hk ↦ window_ratio_filter hp (Finset.mem_filter.mp hk).1
    _ ≤ ∑ k ∈ Finset.Ioc 0 z, ∑ d ∈ P.divisors, f k d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨hd, hz⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, hz⟩
      · exact fun _ _ _ ↦ Finset.sum_nonneg fun d _ ↦ ite_nonneg (window_excess_nonneg d) le_rfl
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have h :=
        mul_le_mul_of_nonneg_left (window_multiple_upper z (Nat.pos_of_mem_divisors hd))
          (window_excess_nonneg d)
      rw [Finset.mul_sum, ← mul_div_assoc, mul_comm (windowExcess d), mul_div_assoc] at h
      simpa only [f, mul_ite, mul_one, mul_zero] using h

/-- For a positive cutoff, the product of the absolute weight mass
and its normalizer grows at most linearly in z, with the finite
Euler product as coefficient. -/
theorem window_mass_product {z : ℕ} (hz : 1 ≤ z) :
    windowMass z * windowSelberg z ≤
      (z : ℝ) * ∏ p ∈ (windowPrimorial z).primeFactors, (1 + 2 / ((p : ℝ) * (p - 1))) := by
  have hp := window_primorial_squarefree z
  have hg : 0 < windowSelberg z := AGP.selbergTruncatedTotientSum_pos hp.ne_zero hz
  have hw := AGP.selbergWeight_abs_sum_le_reordered_divisor_mass hp hz (windowSelberg z) rfl
  rw [AGP.selbergDivisorMass_eq_divisor_sum, ← Finset.sum_filter] at hw
  apply (mul_le_mul_of_nonneg_right hw hg.le).trans
  rw [← window_excess_product hp, Finset.sum_mul]
  apply le_trans _ (window_ratio_upper hp z)
  exact Finset.sum_le_sum fun k _ ↦ by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hg.ne']

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
