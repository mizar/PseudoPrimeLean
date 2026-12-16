/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Prefix
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PrimeTicks

/-! # Lower psi ticks from packed prime counts and higher powers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- A lower tick for the part of the psi increment on (a,b] due to higher
prime powers. Subtracting the theta increment prevents counting primes twice.
The empty interval and each subsequent higher power extend this bound. -/
@[expose] def PowerTick (a b k : ℕ) : Prop :=
  (k : ℝ) ≤ scale * ((Chebyshev.psi b - Chebyshev.theta b) -
    (Chebyshev.psi a - Chebyshev.theta a))

/-- The defect increases only at higher prime powers. At primes the two jumps
cancel and elsewhere the Mangoldt weight is nonnegative. -/
private theorem defect_mono : Monotone (fun n : ℕ ↦ Chebyshev.psi n - Chebyshev.theta n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [psi_next, theta_next]
  by_cases hp : (n + 1).Prime
  · rw [ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact (add_sub_add_right_eq_sub _ _ _).ge
  rw [ite_eq_right hp, add_zero]
  exact sub_le_sub (le_add_of_nonneg_right ArithmeticFunction.vonMangoldt_nonneg) le_rfl

/-- Omitting all higher powers gives a valid zero tick on any ordered interval. -/
theorem PowerTick.zero {a b : ℕ} (hab : a ≤ b) : PowerTick a b 0 := by
  unfold PowerTick
  rw [Nat.cast_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (defect_mono hab))

/-- Extend a higher-power tick across a gap, dropping any unlisted terms.
Monotonicity of the defect ensures that this preserves a lower bound. -/
theorem PowerTick.extend {a b c k : ℕ} (h : PowerTick a b k) (hbc : b ≤ c) :
    PowerTick a c k := by
  exact le_trans h (mul_le_mul_of_nonneg_left (sub_le_sub (defect_mono hbc) le_rfl)
    (Nat.cast_nonneg _))

/-- An additional prime power with exponent at least two contributes a lower
logarithm tick for its base. Strict ordering keeps the events disjoint. -/
theorem PowerTick.add {a b k : ℕ} (h : PowerTick a b k) (p e : ℕ)
    (hp : p.Prime) (he : 2 ≤ e) (hb : b < p ^ e) :
    PowerTick a (p ^ e) (k + (primeTicks gridTicks (gridTicks 32) p).1) := by
  have hg := h.extend (Nat.le_sub_one_of_lt hb)
  have hs := Nat.sub_add_cancel (Nat.zero_lt_of_lt hb)
  have hψ := psi_next (p ^ e - 1)
  have hθ := theta_next (p ^ e - 1)
  rw [hs, ArithmeticFunction.vonMangoldt_apply_pow (Nat.ne_zero_of_lt he),
    ArithmeticFunction.vonMangoldt_apply_prime hp] at hψ
  rw [hs, ite_eq_right (Nat.Prime.not_prime_pow he), add_zero] at hθ
  unfold PowerTick at hg ⊢
  rw [Nat.cast_add, hψ, hθ]
  linarith only [hg, (primeTicks_sound hp.ne_zero).1]

/-- Check the base by trial division through its square root and verify the
exponent and event ordering in one finite comparison. This keeps kernel
recursion bounded even for bases above 2000. -/
theorem PowerTick.addTrial {a b k : ℕ} (h : PowerTick a b k) (p e : ℕ)
    (hc : 2 ≤ p ∧ (∀ m ≤ p.sqrt, 2 ≤ m → ¬m ∣ p) ∧ 2 ≤ e ∧ b < p ^ e) :
    PowerTick a (p ^ e) (k + (primeTicks gridTicks (gridTicks 32) p).1) := by
  have hp := Nat.prime_def_le_sqrt.mpr ⟨hc.1, fun m hm hu ↦ hc.2.1 m hu hm⟩
  exact h.add p e hp hc.2.2.1 hc.2.2.2

/-- The packed count may start after the input endpoint, for example at
the next even integer. Any omitted theta contribution is nonnegative.
A separate defect tick covers the entire interval, including that gap. -/
theorem psi_weighted_step {a b A B : ℕ} (h : (A : ℝ) ≤ scale * Chebyshev.psi a)
    (l k d : ℕ) (hl : 1 ≤ l) (hal : a ≤ l) (hlb : l ≤ b)
    (hb : b + 1 < (4096 + 1) * (4096 + 1))
    (hk : ThetaLeeNosal.weightedThetaTick l b scale
      (primeTicks gridTicks (gridTicks 32) l).1 = k)
    (hd : PowerTick a b d) (hB : B ≤ A + k + d) :
    (B : ℝ) ≤ scale * Chebyshev.psi b := by
  have ht := ThetaLeeNosal.weightedThetaTick_le hl hlb hb
    (show 0 < scale by decide) (primeTicks_sound (Nat.ne_of_gt hl)).1
  rw [hk] at ht
  have hm := mul_le_mul_of_nonneg_left (Chebyshev.theta_mono (Nat.cast_le.mpr hal))
    (Nat.cast_nonneg (α := ℝ) scale)
  apply (Nat.cast_le.mpr hB).trans
  rw [Nat.cast_add, Nat.cast_add]
  unfold PowerTick at hd
  linarith only [h, ht, hd, hm]

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
