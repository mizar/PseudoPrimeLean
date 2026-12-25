/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBandLcm

/-! # Möbius separation of the least common multiple -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The sum of the Möbius coefficients of all possible cofactors
selects exactly g = h. The ambient interval can be larger than h. -/
private theorem mode_moebius_sum {h z g : ℕ} (hh : 0 < h) (hu : h ≤ z) (hg : 0 < g) :
    (∑ r ∈ Finset.Icc 1 z with g * r ∣ h, (ArithmeticFunction.moebius r : ℂ)) =
      if g = h then 1 else 0 := by
  by_cases hd : g ∣ h
  · have he : (Finset.Icc 1 z).filter (fun r ↦ g * r ∣ h) = (h / g).divisors := by
      ext r
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd hd]
      have hp := Nat.div_pos (Nat.le_of_dvd hh hd) hg
      exact
        ⟨fun hr ↦ ⟨hr.2, hp.ne'⟩, fun hr ↦
          ⟨Finset.mem_Icc.mpr
              ⟨Nat.pos_of_dvd_of_pos ((Nat.dvd_div_iff_mul_dvd hd).mpr hr.1) hp,
                (Nat.le_of_dvd hp ((Nat.dvd_div_iff_mul_dvd hd).mpr hr.1)).trans
                  ((Nat.div_le_self _ _).trans hu)⟩,
            hr.1⟩⟩
    rw [he]
    simp only [← ArithmeticFunction.intCoe_apply, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply,
      Nat.div_eq_iff_eq_mul_right hg hd, mul_one, eq_comm (a := h) (b := g)]
  · rw [ite_eq_right (fun (hgh : g = h) ↦ hd (dvd_of_eq hgh))]
    exact
      Finset.sum_eq_zero fun r hr ↦
        False.elim (hd ((dvd_mul_right g r).trans (Finset.mem_filter.mp hr).2))

/-- For each positive pair, summing over the two divisor indices
recovers its lcm contribution with no coprimality restrictions left. -/
theorem mode_lcm_identity {z d e : ℕ} (hd : d ∈ Finset.Icc 1 z) (f : ℕ → ℂ) :
    (∑ g ∈ Finset.Icc 1 z,
        ∑ r ∈ Finset.Icc 1 z,
          if g * r ∣ d ∧ g * r ∣ e then (ArithmeticFunction.moebius r : ℂ) * f (d * e / g) else 0) =
      f (Nat.lcm d e) := by
  have hp := (Finset.mem_Icc.mp hd).1
  have hh := Nat.gcd_pos_of_pos_left e hp
  have hu := (Nat.gcd_le_left e hp).trans (Finset.mem_Icc.mp hd).2
  simp only [← Nat.dvd_gcd_iff, ← Finset.sum_filter, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun g hg ↦
      congrArg (· * f (d * e / g)) (mode_moebius_sum hh hu (Finset.mem_Icc.mp hg).1)]
  simp only [ite_zero_mul, one_mul]
  rw [Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_Icc.mpr ⟨hh, hu⟩),
    Nat.div_eq_of_eq_mul_right hh (Nat.gcd_mul_lcm d e).symm]

/-- The finite square of indices shared by the Selberg pair and by
the gcd and Möbius indices in the expansion. -/
@[expose]
def modeSquare (z : ℕ) :=
  Finset.Icc 1 z ×ˢ Finset.Icc 1 z

/-- Sum over all common multiples of gr after exchanging the two
finite squares. The denominator in the phase is now de/g. -/
theorem mode_lcm_exchange (z : ℕ) (w : ℕ × ℕ → ℂ) (f : ℕ → ℂ) :
    (∑ v ∈ modeSquare z, w v * f (Nat.lcm v.1 v.2)) =
      ∑ p ∈ modeSquare z,
        (ArithmeticFunction.moebius p.2 : ℂ) *
          ∑ v ∈ modeSquare z with p.1 * p.2 ∣ v.1 ∧ p.1 * p.2 ∣ v.2, w v * f (v.1 * v.2 / p.1) := by
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite_zero]
  rw [Finset.sum_comm (s := modeSquare z) (t := modeSquare z)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← mode_lcm_identity (e := v.2) (Finset.mem_product.mp hv).1 f, modeSquare, Finset.sum_product]
  simp only [Finset.mul_sum, mul_ite_zero, mul_left_comm (w v)]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
