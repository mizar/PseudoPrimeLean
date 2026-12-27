/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerTransfer
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalTail663
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerTransfer
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerSupport656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterEulerTail663
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalWeights656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMass656

/-! # A fixed recovered-power set for section 137 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Reuse the preceding interval's certified powers, removing the one
square that can fall below the new cutoff. -/
def fixedPowers663 : Finset ℕ :=
  (fixedPowers656 true).erase (331 ^ 2)

/-- Every retained power has a prime base and exponent at least two. -/
theorem fixed_power_base_663 {n : ℕ} (hn : n ∈ fixedPowers663) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k := by
  obtain ⟨p, k, hp, _, hk, he⟩ := fixed_power_prime_base_656 true (Finset.mem_of_mem_erase hn)
  exact ⟨p, k, hp, hk, he⟩

/-- The fixed powers stay above the tested cutoff and inside the kernel
support throughout the section 137 interval. -/
theorem fixed_power_support_lt_337 {r : ℝ} (hr : r ∈ Set.Ico 325 337) {n : ℕ}
    (hn : n ∈ fixedPowers663) : r ^ 2 < (n : ℝ) ∧ Real.log ((n : ℝ) / r ^ 2) < 21 / 8 := by
  have hN : ∀ n ∈ fixedPowers663, 337 ^ 2 ≤ n := by decide +kernel
  have hn' : (337 : ℝ) ^ 2 ≤ n := by exact_mod_cast (hN n hn)
  have hr₀ : 0 < r := by linarith only [hr.1]
  have hh := pow_lt_pow_left₀ hr.2 hr₀.le (by decide : 2 ≠ 0)
  have hlo : r ^ 2 < (n : ℝ) := hh.trans_le hn'
  have hm :=
    fixed_power_support_656 true (r := 325)
      (by norm_num only [ite_true, Set.mem_Icc, le_refl, true_and]) (Finset.mem_of_mem_erase hn)
  have hp := (sq_nonneg r).trans_lt hlo
  have hd :=
    div_le_div_of_nonneg_left hp.le (by norm_num only : (0 : ℝ) < 325 ^ 2)
      (pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 325) hr.1 2)
  exact ⟨hlo, (Real.log_le_log (div_pos hp (sq_pos_of_pos hr₀)) hd).trans_lt hm.2⟩

private theorem weight_radius_mono {a r n : ℝ} (ha : 0 < a) (har : a ≤ r) (hn : r ^ 2 ≤ n)
    (hcut : Real.log (n / a ^ 2) ≤ 21 / 8) :
    quarterWeight656 (a ^ 2) n ≤ quarterWeight656 (r ^ 2) n := by
  have hr := ha.trans_le har
  have hn₀ := (sq_pos_of_pos hr).trans_le hn
  have hl := Real.log_nonneg ((one_le_div (sq_pos_of_pos hr)).mpr hn)
  have hlog :=
    Real.log_le_log (div_pos hn₀ (sq_pos_of_pos hr))
      (div_le_div_of_nonneg_left hn₀.le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le har 2))
  unfold quarterWeight656
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  apply fifth_increasing
  · exact ⟨by linarith only [hcut], by linarith only [hl, hlog]⟩
  · exact ⟨by linarith only [hcut, hlog], by linarith only [hl]⟩
  · linarith only [hlog]

/-- At radius 325, the suffix above 332 squared lies in the support
with 331 squared removed. Convert the principal summands to real weights. -/
private theorem fixed_power_gain_at_325 :
    0.137116529 ≤
      ∑ n ∈ fixedPowers663,
        4 * (ArithmeticFunction.vonMangoldt n * quarterWeight656 (325 ^ 2) n) := by
  have h :=
    shift325.bound true (K := fixedPowers663) (by decide) suffix325
      (fun _ hn hc ↦
        Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le (by decide : 331 ^ 2 < 332 ^ 2) hc), hn⟩)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
  refine (le_trans (by norm_num only) h).trans_eq (Finset.sum_congr rfl ?_)
  intro n hn
  have hs := fixed_power_support_lt_337 (r := 325) ⟨le_rfl, by norm_num only⟩ hn
  rw [quarter_summand_656 (by norm_num only) (Nat.cast_pos.mp ((sq_nonneg _).trans_lt hs.1))
      hs.2.le,
    mul_comm (quarterWeight656 _ _)]

/-- The preceding verified power rows give a uniform lower bound after
removing the square below the new right endpoint. -/
theorem fixed_power_gain_lt_337 {r : ℝ} (hr : r ∈ Set.Ico 328 337) :
    0.137116529 ≤
      ∑ n ∈ fixedPowers663,
        4 * (ArithmeticFunction.vonMangoldt n * quarterWeight656 (r ^ 2) n) := by
  refine fixed_power_gain_at_325.trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have ha : (325 : ℝ) ≤ r := by linarith only [hr.1]
  have hs := fixed_power_support_lt_337 ⟨ha, hr.2⟩ hn
  have h₀ := fixed_power_support_lt_337 (r := 325) ⟨le_rfl, by norm_num only⟩ hn
  exact
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (weight_radius_mono (by norm_num only) ha hs.1.le h₀.2.le)
        ArithmeticFunction.vonMangoldt_nonneg)
      (by norm_num only)

/-- The two remaining K137 scales use the same recovered powers and the same gain. -/
public theorem k137_later_power_data {s L : ℝ} (hs : s ∈ Set.Icc 1 (1001 / 1000 : ℝ))
    (hL : L ∈ Set.Icc (1327 / 2 : ℝ) (2657 / 4)) :
    let y := s * L / 2
    (∀ n ∈ fixedPowers663, y ^ 2 < (n : ℝ) ∧ Real.log ((n : ℝ) / y ^ 2) ≤ 21 / 8) ∧
      0.137116529 ≤
        ∑ n ∈ fixedPowers663,
          4 * (ArithmeticFunction.vonMangoldt n * quarterWeight656 (y ^ 2) n) := by
  intro y
  have hL₀ : 0 ≤ L := (by norm_num only : (0 : ℝ) ≤ 1327 / 2).trans hL.1
  have hl := mul_le_mul_of_nonneg_right hs.1 hL₀
  have hu := mul_le_mul hs.2 hL.2 hL₀ (by norm_num only : (0 : ℝ) ≤ 1001 / 1000)
  have hy : y ∈ Set.Ico (328 : ℝ) 337 := by
    dsimp only [y]
    exact ⟨by linarith only [hl, hL.1], by linarith only [hu]⟩
  have hwide : y ∈ Set.Ico (325 : ℝ) 337 := ⟨(by norm_num only : (325 : ℝ) ≤ 328).trans hy.1, hy.2⟩
  refine ⟨?_, fixed_power_gain_lt_337 hy⟩
  intro n hn
  have h := fixed_power_support_lt_337 hwide hn
  exact ⟨h.1, h.2.le⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
