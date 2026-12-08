/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenExceptional
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenProgressions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # The small-conductor cutoff for the Larsen sieve -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- For a distribution endpoint `X`, this cutoff bounds both the conductor and the
height in the small-conductor Landau–Page rectangle. It is the natural floor of
`exp (sqrt (log X))`, the scale used in the effective Bombieri–Vinogradov estimate. -/
@[expose]
public noncomputable def larsenPageCutoff (X : ℝ) : ℕ :=
  ⌊Real.exp (Real.sqrt (Real.log X))⌋₊

/-- The small-conductor cutoff eventually exceeds every fixed natural bound.
Compose the limits of the logarithm, square root, exponential and natural floor. -/
public theorem larsenPageCutoff_tendsto :
    Filter.Tendsto larsenPageCutoff Filter.atTop Filter.atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))

/-- At sufficiently large distribution endpoints, one prime excludes the
exceptional conductor from every retained slope multiplied by a coprime sieve
modulus. In the empty case the choice is two. In the other case the prime divides
the exceptional conductor and divides neither factor of the product. -/
public theorem larsen_bv_exception_eventually :
    ∀ᶠ X : ℝ in Filter.atTop,
      let T := larsenPageCutoff X
      let σ := 1 - (1 / 65536 : ℝ) / Real.log T
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T σ
      2 ≤ T ∧
        ∀ P S : Finset ℕ,
          (∀ p ∈ P, p.Prime) →
            (∀ p ∈ S, p.Prime) →
            ∃ j,
              j.Prime ∧
                (E = ∅ → j = 2) ∧
                (∀ e ∈ E, j ≠ 2 ∧ j ∣ e) ∧
                ∀ Q ⊆ P,
                  j ∉ Q →
                    ∀ d : ℕ,
                      d ∣ Q.prod id →
                        ∀ q : ℕ,
                          j.Coprime q →
                            ∀ e ∈ E, ¬e ∣ (4 * (S.erase j).prod id * Q.prod id * d) * q := by
  refine
    ((larsenPageCutoff_tendsto.eventually larsen_page_exception_eventually).and
          (larsenPageCutoff_tendsto.eventually_ge_atTop 2)).mono
      ?_
  intro X ⟨h, hT⟩ T σ E
  refine ⟨hT, fun P S hP hS ↦ ?_⟩
  obtain ⟨j, hj, hempty, hex, _⟩ := h P S hP hS
  refine ⟨j, hj, hempty, hex, fun Q hQ hjQ d hd q hq e he hed ↦ ?_⟩
  obtain ⟨hj₂, hje⟩ := hex e he
  exact
    (hj.dvd_mul.mp (hje.trans hed)).elim
      (larsen_slope_avoids_prime hj hj₂ (fun p hp ↦ hP p (hQ hp))
        (fun p hp ↦ hS p (Finset.mem_of_mem_erase hp)) hjQ (Finset.notMem_erase j S) hd)
      ((hj.coprime_iff_not_dvd).mp hq)

/-- If a modulus avoids the exceptional conductors, each zero in the height
window of a primitive nonprincipal character inducing a character on that
modulus is separated from one by `1 / (65536 sqrt (log X))`. Taking the floor
decreases the logarithm in the Landau–Page denominator. -/
public theorem larsen_bv_zero_re_lt {X : ℝ} {m : ℕ} (hT : 2 ≤ larsenPageCutoff X)
    (havoid :
      ∀
        e ∈
          DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight (larsenPageCutoff X)
            (larsenPageCutoff X) (1 - (1 / 65536 : ℝ) / Real.log (larsenPageCutoff X)),
        ¬e ∣ m)
    {q : Fin (larsenPageCutoff X)} {χ : DirichletCharacter ℂ (q.val + 1)} (hp : χ.IsPrimitive)
    (hn : χ ≠ 1) (hd : q.val + 1 ∣ m) {ρ : ℂ} (hz : χ.completedLFunction ρ = 0)
    (hh : |ρ.im| ≤ larsenPageCutoff X) : ρ.re < 1 - (1 / 65536 : ℝ) / Real.sqrt (Real.log X) := by
  have ht : (1 : ℝ) < larsenPageCutoff X := Nat.one_lt_cast.mpr (Nat.lt_of_succ_le hT)
  have hlog : Real.log (larsenPageCutoff X) ≤ Real.sqrt (Real.log X) := by
    rw [← Real.log_exp (Real.sqrt (Real.log X))]
    exact Real.log_le_log (zero_lt_one.trans ht) (Nat.floor_le (Real.exp_pos _).le)
  have hs :=
    sub_le_sub_left
      (div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 1 / 65536) (Real.log_pos ht) hlog) 1
  exact
    lt_of_not_ge fun hre ↦
      havoid _
        (DirichletLFunction.LogFreeDensity.mem_exceptional_at_height hp hn hz (hs.trans hre) hh) hd

/-- At `X > 1`, express the power at the edge of the zero-free strip as
`X` times the exponential saving in the square root of its logarithm. -/
private theorem page_rpow_eq {X : ℝ} (hX : 1 < X) (c : ℝ) :
    X ^ (1 - c / Real.sqrt (Real.log X)) = X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  have hl := Real.log_pos hX
  have hs := Real.sqrt_pos.mpr hl
  have hd : Real.log X / Real.sqrt (Real.log X) = Real.sqrt (Real.log X) :=
    (div_eq_iff hs.ne').mpr (by rw [← pow_two, Real.sq_sqrt hl.le])
  have hm : Real.log X * (c / Real.sqrt (Real.log X)) = c * Real.sqrt (Real.log X) := by
    rw [← mul_div_assoc, mul_comm (Real.log X) c, mul_div_assoc, hd]
  calc
    _ = Real.exp (Real.log X + -(c * Real.sqrt (Real.log X))) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hX), mul_sub, mul_one, hm, sub_eq_add_neg]
    _ = _ := by rw [Real.exp_add, Real.exp_log (zero_lt_one.trans hX), neg_mul]

/-- For an allowed modulus and a primitive nonprincipal zero within the
cutoff, `y ^ ρ.re` has a uniform exponentially decaying relative bound for
`1 ≤ y ≤ X` and `log X ≥ 1`. Compare exponents at `X`. -/
public theorem larsen_bv_zero_power_le {X y : ℝ} {m : ℕ} (hX : 1 ≤ Real.log X) (hy₀ : 1 ≤ y)
    (hyX : y ≤ X) (hT : 2 ≤ larsenPageCutoff X)
    (havoid :
      ∀
        e ∈
          DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight (larsenPageCutoff X)
            (larsenPageCutoff X) (1 - (1 / 65536 : ℝ) / Real.log (larsenPageCutoff X)),
        ¬e ∣ m)
    {q : Fin (larsenPageCutoff X)} {χ : DirichletCharacter ℂ (q.val + 1)} (hp : χ.IsPrimitive)
    (hn : χ ≠ 1) (hd : q.val + 1 ∣ m) {ρ : ℂ} (hz : χ.completedLFunction ρ = 0)
    (hh : |ρ.im| ≤ larsenPageCutoff X) :
    y ^ ρ.re ≤ X * Real.exp (-(1 / 65536 : ℝ) * Real.sqrt (Real.log X)) := by
  have hs : 1 ≤ Real.sqrt (Real.log X) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hX
  have hb := larsen_bv_zero_re_lt hT havoid hp hn hd hz hh
  have hX' : 1 < X :=
    lt_of_le_of_ne (hy₀.trans hyX) fun he ↦ by
      rw [← he, Real.log_one] at hX
      exact (not_le_of_gt zero_lt_one) hX
  rw [← page_rpow_eq hX']
  refine
    (Real.rpow_le_rpow_of_exponent_le hy₀ hb.le).trans
      (Real.rpow_le_rpow (zero_le_one.trans hy₀) hyX (sub_nonneg.mpr ?_))
  exact div_le_one_of_le₀ ((by norm_num only : (1 / 65536 : ℝ) ≤ 1).trans hs) (zero_le_one.trans hs)

/-- For two sets of primes, the endpoint from the untrimmed products is
at least the sieve length, since both prime products are positive. -/
private theorem larsen_endpoint_ge_length (U : ℕ) (P S : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hS : ∀ p ∈ S, p.Prime) : (U : ℝ) ≤ 2 * U * (4 * (S.prod id) * (P.prod id) ^ 2) := by
  have hP₀ : 0 < P.prod id := Finset.prod_pos fun p hp ↦ (hP p hp).pos
  have hS₀ : 0 < S.prod id := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hd : 1 ≤ 4 * (S.prod id) * (P.prod id) ^ 2 :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) hS₀) (pow_pos hP₀ _))
  have hU : U ≤ 2 * U * (4 * (S.prod id) * (P.prod id) ^ 2) := by
    calc
      U = 1 * U * 1 := by rw [one_mul, mul_one]
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right U (by decide : 1 ≤ 2)) hd
  exact_mod_cast hU

/-- For sufficiently large sieve length `U`, fix the distribution endpoint
from the untrimmed prime sets, then choose the exceptional prime. For any
remaining slope and any sieve modulus coprime to the chosen prime, this bounds
each small-conductor, low-height primitive nonprincipal zero power uniformly up
to the distribution endpoint. It supplies the zero-power estimate used in the
small-conductor part of the sieve error. -/
public theorem larsen_bv_at_sieve_endpoint :
    ∃ U₀ : ℕ,
      ∀ U ≥ U₀,
        ∀ P S : Finset ℕ,
          (∀ p ∈ P, p.Prime) →
            (∀ p ∈ S, p.Prime) →
              let X : ℝ := 2 * U * (4 * (S.prod id) * (P.prod id) ^ 2)
              let T := larsenPageCutoff X
              ∃ j,
                j.Prime ∧
                  ∀ Q ⊆ P,
                    j ∉ Q →
                      ∀ d : ℕ,
                        d ∣ Q.prod id →
                          ∀ a : ℕ,
                            j.Coprime a →
                              ∀ q : Fin T,
                                q.val + 1 ∣ (4 * (S.erase j).prod id * Q.prod id * d) * a →
                                  ∀ χ : DirichletCharacter ℂ (q.val + 1),
                                    χ.IsPrimitive →
                                      χ ≠ 1 →
                                      ∀ ρ : ℂ,
                                        χ.completedLFunction ρ = 0 →
                                          |ρ.im| ≤ T →
                                          ∀ y : ℝ,
                                            1 ≤ y →
                                              y ≤ X →
                                              y ^ ρ.re ≤
                                                X *
                                                  Real.exp
                                                    (-(1 / 65536 : ℝ) *
                                                      Real.sqrt (Real.log X)) := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp larsen_bv_exception_eventually
  refine ⟨⌈max X₀ (Real.exp 1)⌉₊, fun U hU P S hP hS ↦ ?_⟩
  dsimp only
  let X : ℝ := 2 * U * (4 * (S.prod id) * (P.prod id) ^ 2)
  have hX := (Nat.ceil_le.mp hU).trans (larsen_endpoint_ge_length U P S hP hS)
  have hlog : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hX)
  obtain ⟨hT, h⟩ := hX₀ X ((le_max_left _ _).trans hX)
  obtain ⟨j, hj, _, _, hav⟩ := h P S hP hS
  exact
    ⟨j, hj, fun Q hQ hjQ d hd a ha q hq χ hp hn ρ hz hh y hy hyX ↦
      larsen_bv_zero_power_le hlog hy hyX hT (hav Q hQ hjQ d hd a ha) hp hn hq hz hh⟩

end PseudoPrime.AnalyticNumberTheory.AGP
