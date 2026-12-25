/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSieveBands

/-! # Expansion of a signed band by least common multiples -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The weight vanishes away from divisors of the sieve product.
Every candidate multiple would otherwise divide the product. -/
private theorem window_weight_not_dvd {z d : ℕ} (h : ¬d ∣ windowPrimorial z) :
    windowWeight z d = 0 := by
  unfold windowWeight AGP.selbergTruncatedOptimalWeight AGP.selbergDiagonalInverseWeight
  rw [Finset.sum_eq_zero, mul_zero]
  exact fun k hk ↦ ite_eq_right fun hd ↦ h (hd.trans (Nat.dvd_of_mem_divisors hk))

/-- A nonzero Selberg weight belongs to both the short interval
and the divisors of the primorial. -/
theorem window_weight_support {z d : ℕ} (h : windowWeight z d ≠ 0) :
    d ∈ Finset.Icc 1 z ∧ d ∣ windowPrimorial z := by
  have hd := of_not_not fun ht ↦ h (window_weight_not_dvd ht)
  have hp := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (window_primorial_squarefree z).ne_zero)
  exact
    ⟨Finset.mem_Icc.mpr
        ⟨hp, le_of_not_gt fun ht ↦ h (AGP.selbergTruncatedOptimalWeight_eq_zero_of_gt _ ht)⟩,
      hd⟩

/-- For a fixed q, imposing the lcm condition makes both divisor
ranges interchangeable with the support interval of the weights. -/
private theorem lambda_interval (z : ℕ) {q : ℕ} (hq : q ≠ 0) :
    BoundingSieve.lambdaSquared (windowWeight z) q =
      ∑ d ∈ Finset.Icc 1 z,
        ∑ e ∈ Finset.Icc 1 z,
          if q = Nat.lcm d e then windowWeight z d * windowWeight z e else 0 := by
  rw [BoundingSieve.lambdaSquared, ← Finset.sum_product', ← Finset.sum_product']
  apply Finset.sum_congr_of_eq_on_inter _ _ (fun _ _ _ ↦ rfl)
  · intro v _ hv
    by_cases he : q = Nat.lcm v.1 v.2
    · rw [ite_eq_left he]
      exact
        of_not_not fun h ↦
          hv
            (Finset.mem_product.mpr
              ⟨(window_weight_support (left_ne_zero_of_mul h)).1,
                (window_weight_support (right_ne_zero_of_mul h)).1⟩)
    exact ite_eq_right he
  · intro v _ hv
    exact
      ite_eq_right fun (he : q = Nat.lcm v.1 v.2) ↦
        hv
          (Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨he.symm ▸ Nat.dvd_lcm_left _ _, hq⟩,
              Nat.mem_divisors.mpr ⟨he.symm ▸ Nat.dvd_lcm_right _ _, hq⟩⟩)

/-- Expand the signed lambda-square sum against any complex
function of the modulus. Each nonzero pair has exactly one lcm. -/
theorem lambda_lcm_sum (z : ℕ) (f : ℕ → ℂ) :
    (∑ q ∈ (windowPrimorial z).divisors,
        (BoundingSieve.lambdaSquared (windowWeight z) q : ℂ) * f q) =
      ∑ d ∈ Finset.Icc 1 z,
        ∑ e ∈ Finset.Icc 1 z, (windowWeight z d : ℂ) * windowWeight z e * f (Nat.lcm d e) := by
  rw [Finset.sum_congr rfl
      (fun q h ↦
        congrArg (fun t : ℝ ↦ (t : ℂ) * f q) (lambda_interval z (Nat.pos_of_mem_divisors h).ne'))]
  simp only [Complex.ofReal_sum, Finset.sum_mul, apply_ite Complex.ofReal, Complex.ofReal_mul,
    Complex.ofReal_zero, ite_zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : windowWeight z d * windowWeight z e = 0
  · rw [← Complex.ofReal_mul, h, Complex.ofReal_zero, zero_mul]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [zero_mul, ite_self]
  have hp :=
    Nat.lcm_dvd (window_weight_support (left_ne_zero_of_mul h)).2
      (window_weight_support (right_ne_zero_of_mul h)).2
  exact
    Finset.sum_ite_eq_of_mem' _ _ (fun q ↦ (windowWeight z d : ℂ) * windowWeight z e * f q)
      (Nat.mem_divisors.mpr ⟨hp, (window_primorial_squarefree z).ne_zero⟩)

/-- The paired remainder of a single modulus in the N-th band.
Its definition retains the two signs for the later dyadic expansion. -/
@[expose]
noncomputable def modulusBand (a b B : ℝ) (N q : ℕ) : ℂ :=
  ∑ j ∈ Finset.Ioc (2 ^ N / 2) (2 ^ N : ℕ),
    (remainderMode a b B q j + remainderMode a b B q (-j : ℤ))

/-- Exchange the finite frequency and modulus sums, then recover
the two Selberg indices of each paired band. -/
theorem sieve_band_lcm (z : ℕ) (a b B : ℝ) (N : ℕ) :
    sieveBand z a b B N =
      ∑ d ∈ Finset.Icc 1 z,
        ∑ e ∈ Finset.Icc 1 z,
          (windowWeight z d : ℂ) * windowWeight z e * modulusBand a b B N (Nat.lcm d e) := by
  rw [← lambda_lcm_sum, sieveBand]
  simp only [sievePair, sieveMode, ← Finset.sum_add_distrib, ← mul_add]
  rw [Finset.sum_comm]
  simp only [modulusBand, Finset.mul_sum]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
