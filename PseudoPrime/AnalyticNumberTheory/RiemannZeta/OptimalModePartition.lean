/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalModeRectangle
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalModeMoebius

/-! # Dyadic partition of both multiple sums -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The dyadic intervals telescope, including empty intervals and
the last one crossing the integer 1. The cutoff z bounds the scale. -/
theorem mode_dyadic_partition {z : ℕ} {Z : ℝ} (hp : 0 ≤ Z) (hu : Z ≤ z) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range z, ∑ m ∈ sieveDyadic (Z / 2 ^ i), f m) = ∑ m ∈ Finset.Ioc 0 ⌊Z⌋₊, f m := by
  let S := fun i : ℕ ↦ ∑ m ∈ Finset.Ioc 0 ⌊Z / 2 ^ i⌋₊, f m
  have he (i : ℕ) (_ : i ∈ Finset.range z) :
    (∑ m ∈ sieveDyadic (Z / 2 ^ i), f m) = S i - S (i + 1) := by
    rw [eq_sub_iff_add_eq, add_comm, sieveDyadic]
    dsimp only [S]
    rw [pow_succ, div_mul_eq_div_div]
    exact
      Finset.sum_Ioc_consecutive f (Nat.zero_le _)
        (Nat.floor_mono (div_le_self (div_nonneg hp (pow_pos two_pos i).le) one_le_two))
  have ht : (z : ℝ) < 2 ^ z := by
    have h := (Nat.cast_lt (α := ℝ)).mpr (Nat.lt_two_pow_self (n := z))
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hv := Nat.floor_eq_zero.mpr ((div_lt_one (pow_pos two_pos z)).mpr (hu.trans_lt ht))
  rw [Finset.sum_congr rfl he, Finset.sum_range_sub']
  dsimp only [S]
  rw [pow_zero, div_one, hv, Finset.Ioc_self, Finset.sum_empty, sub_zero]

/-- For positive d, the integer multiples in [1,z] correspond
to (0,z/d] with the real upper endpoint rounded down. -/
private theorem mode_multiple_mem {d : ℕ} (hd : 0 < d) (z m : ℕ) :
    d * m ∈ Finset.Icc 1 z ↔ m ∈ Finset.Ioc 0 ⌊(z : ℝ) / d⌋₊ := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Finset.mem_Icc, Finset.mem_Ioc, Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) hp.le),
    le_div_iff₀ hp, mul_comm (m : ℝ), ← Nat.cast_mul, Nat.cast_le]
  exact
    and_congr (show 0 < d * m ↔ 0 < m from ⟨fun h ↦ (Nat.pos_of_mul_pos_left h), Nat.mul_pos hd⟩)
      Iff.rfl

/-- Remove the common multiple condition on both Selberg indices
by the bijection (m,n) ↦ (dm,dn). -/
theorem mode_multiple_sum {d : ℕ} (hd : 0 < d) (z : ℕ) (f : ℕ × ℕ → ℂ) :
    (∑ v ∈ modeSquare z with d ∣ v.1 ∧ d ∣ v.2, f v) =
      ∑ m ∈ Finset.Ioc 0 ⌊(z : ℝ) / d⌋₊, ∑ n ∈ Finset.Ioc 0 ⌊(z : ℝ) / d⌋₊, f (d * m, d * n) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun v _ ↦ (d * v.1, d * v.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro v h
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp h
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
            ⟨(mode_multiple_mem hd _ _).mpr hm, (mode_multiple_mem hd _ _).mpr hn⟩,
          dvd_mul_right _ _, dvd_mul_right _ _⟩
  · intro u _ v _ h
    exact
      Prod.ext (Nat.mul_left_cancel hd (congrArg Prod.fst h))
        (Nat.mul_left_cancel hd (congrArg Prod.snd h))
  · rintro ⟨m, n⟩ h
    obtain ⟨hv, ⟨i, hi⟩, ⟨k, hk⟩⟩ := Finset.mem_filter.mp h
    change m = d * i at hi
    change n = d * k at hk
    subst m n
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hv
    exact
      ⟨(i, k),
        Finset.mem_product.mpr ⟨(mode_multiple_mem hd _ _).mp hm, (mode_multiple_mem hd _ _).mp hn⟩,
        rfl⟩

/-- Partition the two independent quotients into the exact z by z
array used for the high sieve, allowing empty rows and columns. -/
theorem mode_multiple_partition {d : ℕ} (hd : 0 < d) (z : ℕ) (f : ℕ × ℕ → ℂ) :
    let Z := (z : ℝ) / d
    (∑ v ∈ modeSquare z with d ∣ v.1 ∧ d ∣ v.2, f v) =
      ∑ i ∈ Finset.range z,
        ∑ k ∈ Finset.range z,
          ∑ m ∈ sieveDyadic (Z / 2 ^ i), ∑ n ∈ sieveDyadic (Z / 2 ^ k), f (d * m, d * n) := by
  have hp := div_nonneg (Nat.cast_nonneg z : (0 : ℝ) ≤ z) (Nat.cast_nonneg d)
  have hu := div_le_self (Nat.cast_nonneg z : (0 : ℝ) ≤ z) (Nat.one_le_cast.mpr hd)
  rw [mode_multiple_sum hd, ← mode_dyadic_partition hp hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.range z)]
  exact Finset.sum_congr rfl fun _ _ ↦ (mode_dyadic_partition hp hu _).symm

/-- The frequency set in the dyadic estimate coincides with the
natural interval in the signed band, including N = 0. -/
theorem mode_frequency_set (N : ℕ) : sieveDyadic (2 ^ N) = Finset.Ioc (2 ^ N / 2) (2 ^ N : ℕ) := by
  ext m
  rw [sieve_dyadic_mem (pow_pos two_pos _), Set.mem_Ioc, Finset.mem_Ioc, div_lt_iff₀ two_pos, ←
    Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt, Nat.cast_le,
    Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
