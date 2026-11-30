/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogKernelBounds
public import PseudoPrime.Analysis.FiniteQuadraticHeightWeights
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveCharacterLabels
import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Unconditional finite low-height regularized zero sums -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- A positive local multiplicity bound implies an explicit bounded-height count
for every finite set of completed zeros. Partition the ordinates into the integer
bins from `-H` to `H`, bound each bin, and count the bins. This reusable comparison
retains divisor multiplicity and does not require RH or a boundary gap. -/
theorem sum_completed_divisor_height_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {K : ℝ}
    (hK : 0 < K)
    (hcount :
      ∀ (t : ℝ) (S : Finset ℂ),
        (∀ ρ ∈ S, |ρ.im - t| ≤ 1) →
          ∑ ρ ∈ S, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) ≤
            K * (Real.log q + Real.log (4 + |t|) + 1))
    (H : ℕ) (S : Finset ℂ) (hh : ∀ ρ ∈ S, |ρ.im| ≤ H) :
    ∑ ρ ∈ S, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) ≤
      (2 * (H : ℝ) + 1) * K * (Real.log q + Real.log (4 + (H : ℝ)) + 1) := by
  let J := Finset.Icc (-(H : ℤ)) H
  have hmaps (ρ : ℂ) (hρ : ρ ∈ S) : ⌊ρ.im⌋ ∈ J := by
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      exact_mod_cast (abs_le.mp (hh ρ hρ)).1
    · have h := Int.floor_mono (abs_le.mp (hh ρ hρ)).2
      simpa only [Int.floor_natCast] using h
  have hcard : J.card = 2 * H + 1 := by
    change (Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1
    rw [Int.card_Icc]
    have he : (H : ℤ) + 1 - (-(H : ℤ)) = ((2 * H + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  have hlocal (k : ℤ) (hk : k ∈ J) :
    ∑ ρ ∈ S.filter (fun ρ ↦ ⌊ρ.im⌋ = k),
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) ≤
      K * (Real.log q + Real.log (4 + (H : ℝ)) + 1) := by
    have hwindow (ρ : ℂ) (hρ : ρ ∈ S.filter (fun ρ ↦ ⌊ρ.im⌋ = k)) : |ρ.im - (k : ℝ)| ≤ 1 := by
      rw [← (Finset.mem_filter.mp hρ).2]
      exact Analysis.abs_sub_int_floor_le_one ρ.im
    have hlocal := hcount (k : ℝ) (S.filter (fun ρ ↦ ⌊ρ.im⌋ = k)) hwindow
    have hklo : -(H : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkhi : (k : ℝ) ≤ H := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have habs : |(k : ℝ)| ≤ H := abs_le.mpr ⟨hklo, hkhi⟩
    have hlog :=
      Real.log_le_log (by linarith only [abs_nonneg (k : ℝ)] : 0 < 4 + |(k : ℝ)|)
        (add_le_add le_rfl habs)
    exact hlocal.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog]) hK.le)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ J, K * (Real.log q + Real.log (4 + (H : ℝ)) + 1) := Finset.sum_le_sum hlocal
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
      ring

/-- The proved local zero count gives a reciprocal-norm bound of order
`J*(log q + J)` for every finite packet in the right half of the strip.
The dyadic count retains the analytic multiplicities of a single character. -/
theorem completed_right_inv_norm_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) [NeZero q],
          2 ≤ q →
            ∀ (χ : DirichletCharacter ℂ q),
              χ.IsPrimitive →
                χ ≠ 1 →
                ∀ (J : ℕ) (S : Finset ℂ),
                  (∀ ρ ∈ S, 1 / 2 ≤ ρ.re) →
                    (∀ ρ ∈ S, Analysis.quadraticHeightBin ρ.im < J) →
                    ∑ ρ ∈ S, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / ‖ρ‖ ≤
                      15 * K * J * (Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1) := by
  obtain ⟨K, hK, hcount⟩ := uniform_localMultiplicity_bound
  refine ⟨K, hK, ?_⟩
  intro q _ hq χ hp hχ J S hre hJ
  let w (ρ : ℂ) := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  let C := 5 * K * (Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1)
  have hw (ρ : ℂ) (_ : ρ ∈ S) : 0 ≤ w ρ := by
    dsimp only [w]
    rw [completed_divisor_eq_orderNat hχ ρ, Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hc (j : ℕ) (hj : j < J) :
    ∑ ρ ∈ S.filter (fun ρ ↦ |ρ.im| ≤ ((2 ^ (j + 1) : ℕ) : ℝ)), w ρ ≤ C * (2 : ℝ) ^ j := by
    let H := (2 : ℕ) ^ (j + 1)
    have h :=
      sum_completed_divisor_height_bound hK (hcount q hq χ hp hχ (fun he ↦ hχ (inv_eq_one.mp he))) H
        (S.filter (fun ρ ↦ |ρ.im| ≤ H)) (fun ρ hm ↦ (Finset.mem_filter.mp hm).2)
    have hH : (H : ℝ) = 2 * (2 : ℝ) ^ j := by
      dsimp only [H]
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm]
    have hsize : (H : ℝ) ≤ (2 : ℝ) ^ J := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hj)
    have hl :=
      Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) H] : (0 : ℝ) < 4 + H)
        (add_le_add le_rfl hsize)
    refine h.trans ?_
    have hj₁ : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num only)
    have hlin : (2 * (H : ℝ) + 1) * K ≤ (5 * (2 : ℝ) ^ j) * K :=
      mul_le_mul_of_nonneg_right
        (by
          rw [hH]; linarith only [hj₁])
        hK.le
    have hlogs :
      Real.log q + Real.log (4 + (H : ℝ)) + 1 ≤ Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1 := by
      linarith only [hl]
    have hlow : 0 ≤ Real.log q + Real.log (4 + (H : ℝ)) + 1 := by
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_of_lt (Nat.zero_lt_two.trans_le hq))
      have hL :=
        Real.log_nonneg (show (1 : ℝ) ≤ 4 + H by linarith only [Nat.cast_nonneg (α := ℝ) H])
      linarith only [Real.log_nonneg hq₁, hL]
    have hnonneg : 0 ≤ (5 * (2 : ℝ) ^ j) * K :=
      mul_nonneg (mul_nonneg (by norm_num only) (pow_nonneg (by norm_num only) _)) hK.le
    exact
      (mul_le_mul hlin hlogs hlow hnonneg).trans_eq
        (by
          dsimp only [C]; ring)
  have hsum := Analysis.sum_weighted_inverse_height_linear S Complex.im w J hw hJ hc
  calc
    _ ≤ ∑ ρ ∈ S, 3 * (w ρ / (1 + |ρ.im|)) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hn := (hre ρ hρ).trans (Complex.re_le_norm ρ)
      have hi := Complex.abs_im_le_norm ρ
      change w ρ / ‖ρ‖ ≤ 3 * (w ρ / (1 + |ρ.im|))
      rw [← mul_div_assoc,
        div_le_div_iff₀ (lt_of_lt_of_le (by norm_num only) hn)
          (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))]
      have hb : (1 : ℝ) + |ρ.im| ≤ 3 * ‖ρ‖ := by linarith only [hn, hi]
      exact (mul_le_mul_of_nonneg_left hb (hw ρ hρ)).trans_eq (by ring)
    _ = 3 * (∑ ρ ∈ S, w ρ / (1 + |ρ.im|)) := by rw [Finset.mul_sum]
    _ ≤ 3 * (C * J) := mul_le_mul_of_nonneg_left hsum (by norm_num only)
    _ = _ := by
      dsimp only [C]; ring

private local instance conductorNeZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

/-- Sum the completed-zero estimate for the primitive characters induced
by a finite set of nonprincipal characters at level `q`. Restrict the real
parts to `[1/2, σ]` so the Mellin power is bounded by `y^σ`. The number of
level characters is at most `φ(q)`, including when conductors vary. -/
theorem level_left_zero_sum_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) [NeZero q] (J : ℕ) {y σ : ℝ},
          1 ≤ y →
            ∀ (P : Finset (DirichletCharacter ℂ q)) (S : DirichletCharacter ℂ q → Finset ℂ),
              (∀ χ ∈ P, χ ≠ 1) →
                (∀ χ ∈ P,
                  ∀ ρ ∈ S χ, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ σ ∧ Analysis.quadraticHeightBin ρ.im < J) →
                ∑ χ ∈ P,
                    ∑ ρ ∈ S χ,
                      (MeromorphicOn.divisor
                            (@DirichletCharacter.completedLFunction χ.conductor
                              ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter)
                            Set.univ ρ :
                          ℝ) *
                        (y ^ ρ.re / ‖ρ‖) ≤
                  (q.totient : ℝ) * (15 * K * J * (Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1)) *
                    y ^ σ := by
  obtain ⟨K, hK, hcount⟩ := completed_right_inv_norm_bound
  refine ⟨K, hK, ?_⟩
  intro q _ J y σ hy P S hP hS
  let C := 15 * K * J * (Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1)
  have hyσ : 0 ≤ y ^ σ := Real.rpow_nonneg (zero_le_one.trans hy) _
  have hχsum (χ : DirichletCharacter ℂ q) (hχ : χ ∈ P) :
    ∑ ρ ∈ S χ,
        (MeromorphicOn.divisor χ.primitiveCharacter.completedLFunction Set.univ ρ : ℝ) *
          (y ^ ρ.re / ‖ρ‖) ≤
      C * y ^ σ := by
    have hne := Arithmetic.primitiveCharacter_ne_one_of_ne_one (hP χ hχ)
    have hq₀ := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hq₂ : 2 ≤ χ.conductor := by
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hq₀.ne') with h | h
      · have he : χ.primitiveCharacter = 1 := by
          generalize χ.primitiveCharacter = ψ
          revert ψ
          rw [← h]
          exact fun ψ ↦ Subsingleton.elim ψ 1
        exact (hne he).elim
      · exact h
    have h :=
      hcount χ.conductor hq₂ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hne J (S χ)
        (fun ρ hρ ↦ (hS χ hχ ρ hρ).1) (fun ρ hρ ↦ (hS χ hχ ρ hρ).2.2)
    have hl :=
      Real.log_le_log (Nat.cast_pos.mpr hq₀)
        (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level))
    have hc :=
      h.trans
        (mul_le_mul_of_nonneg_left
          (show
            Real.log χ.conductor + Real.log (4 + (2 : ℝ) ^ J) + 1 ≤
              Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1
            by linarith only [hl])
          (mul_nonneg (mul_nonneg (by norm_num only) hK.le) (Nat.cast_nonneg J)))
    calc
      _ ≤
          ∑ ρ ∈ S χ,
            ((MeromorphicOn.divisor χ.primitiveCharacter.completedLFunction Set.univ ρ : ℝ) / ‖ρ‖) *
              y ^ σ :=
        by
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        rw [completed_divisor_eq_orderNat hne ρ, Int.cast_natCast]
        have hpow := Real.rpow_le_rpow_of_exponent_le hy (hS χ hχ ρ hρ).2.1
        rw [← mul_div_assoc, div_mul_eq_mul_div]
        exact
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
            (norm_nonneg _)
      _ ≤ C * y ^ σ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hc hyσ
  have hC : 0 ≤ C := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    have hJ₁ : 0 ≤ Real.log (4 + (2 : ℝ) ^ J) :=
      Real.log_nonneg (by linarith only [pow_nonneg (by norm_num only : (0 : ℝ) ≤ 2) J])
    exact
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hK.le) (Nat.cast_nonneg J))
        (by linarith only [Real.log_nonneg hq₁, hJ₁])
  have hcard := Finset.card_le_univ P
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hcard
  calc
    _ ≤ ∑ _χ ∈ P, C * y ^ σ := Finset.sum_le_sum hχsum
    _ = (P.card : ℝ) * (C * y ^ σ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.totient : ℝ) * (C * y ^ σ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hC hyσ)
    _ = _ := (mul_assoc _ C _).symm

/-- With polynomially bounded level and logarithmically many height bins, the
finite zero sum on the strip from one half to `σ` is uniformly at most `ε * y`
for sufficiently large `y`, provided `α + σ < 1`. The level estimate supplies
the power saving, which absorbs the quadratic logarithmic factor. -/
theorem eventually_level_left_zero_sum_small {α σ D ε : ℝ} (hα : 0 ≤ α) (hσ : α + σ < 1)
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (q : ℕ) [NeZero q] (J : ℕ),
        (q : ℝ) ≤ y ^ α →
          (J : ℝ) ≤ D * (1 + Real.log y) →
          ∀ (P : Finset (DirichletCharacter ℂ q)) (S : DirichletCharacter ℂ q → Finset ℂ),
            (∀ χ ∈ P, χ ≠ 1) →
              (∀ χ ∈ P, ∀ ρ ∈ S χ, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ σ ∧ Analysis.quadraticHeightBin ρ.im < J) →
              ∑ χ ∈ P,
                  ∑ ρ ∈ S χ,
                    (MeromorphicOn.divisor
                          (@DirichletCharacter.completedLFunction χ.conductor ⟨χ.conductor_ne_zero⟩
                            χ.primitiveCharacter)
                          Set.univ ρ :
                        ℝ) *
                      (y ^ ρ.re / ‖ρ‖) ≤
                ε * y := by
  obtain ⟨K, hK, hsum⟩ := level_left_zero_sum_bound
  let C := 15 * K * D * (α + D + 5)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hK.le) hD) (by linarith only [hα, hD])
  have habsorb :=
    Analysis.eventually_mul_one_add_log_pow_lt_rpow (div_nonneg hC hε.le) (sub_pos.mpr hσ) 2
  filter_upwards [habsorb, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy₁
  intro q _ J hq hJ P S hP hS
  have hy₀ := zero_lt_one.trans_le hy₁
  have hl₀ := Real.log_nonneg hy₁
  have hl := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hq
  rw [Real.log_rpow hy₀] at hl
  have htwo : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num only)
  have hheight : Real.log (4 + (2 : ℝ) ^ J) ≤ (D + 4) * (1 + Real.log y) := by
    have h :=
      Real.log_le_log (by linarith only [htwo] : 0 < 4 + (2 : ℝ) ^ J)
        (by linarith only [htwo] : 4 + (2 : ℝ) ^ J ≤ 5 * 2 ^ J)
    rw [Real.log_mul (by norm_num only) (pow_ne_zero _ (by norm_num only)), Real.log_pow] at h
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    have h₅ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 5)
    nlinarith only [h, hJ, h₅, hl₀, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hlog : Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1 ≤ (α + D + 5) * (1 + Real.log y) := by
    nlinarith only [hl, hheight, hα, hl₀]
  have hK₀ : 0 ≤ 15 * K := mul_nonneg (by norm_num only) hK.le
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have ht : 0 ≤ Real.log (4 + (2 : ℝ) ^ J) :=
    Real.log_nonneg (by linarith only [pow_nonneg (by norm_num only : (0 : ℝ) ≤ 2) J])
  have hlog₀ : 0 ≤ Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1 := by
    linarith only [Real.log_nonneg hq₁, ht]
  have hL : 0 ≤ 1 + Real.log y := by linarith only [hl₀]
  have hscale :
    15 * K * J * (Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1) ≤ C * (1 + Real.log y) ^ 2 := by
    calc
      _ ≤ (15 * K * (D * (1 + Real.log y))) * ((α + D + 5) * (1 + Real.log y)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJ hK₀) hlog hlog₀ (mul_nonneg hK₀ (mul_nonneg hD hL))
      _ = _ := by
        dsimp only [C]
        ring
  have hcoef : C * (1 + Real.log y) ^ 2 ≤ ε * y ^ (1 - (α + σ)) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hε, mul_comm (y ^ _)] at hy
    exact hy.le
  calc
    _ ≤ (q.totient : ℝ) * (15 * K * J * (Real.log q + Real.log (4 + (2 : ℝ) ^ J) + 1)) * y ^ σ :=
      hsum q J hy₁ P S hP hS
    _ ≤ (y ^ α * (C * (1 + Real.log y) ^ 2)) * y ^ σ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (le_trans (Nat.cast_le.mpr (Nat.totient_le q)) hq) hscale
          (mul_nonneg (mul_nonneg hK₀ (Nat.cast_nonneg J)) hlog₀) (Real.rpow_nonneg hy₀.le _))
        (Real.rpow_nonneg hy₀.le _)
    _ = (C * (1 + Real.log y) ^ 2) * y ^ (α + σ) := by
      rw [Real.rpow_add hy₀]
      ring
    _ ≤ (ε * y ^ (1 - (α + σ))) * y ^ (α + σ) :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hy₀.le _)
    _ = ε * y := by rw [mul_assoc, ← Real.rpow_add hy₀, sub_add_cancel, Real.rpow_one]

/-- For levels at most `y^α` and heights at most `y^η`, the weighted sum of
zeros with real parts in `[1/2, σ]` is eventually bounded by `ε * y`, uniformly
in the finite sets and level. A binary logarithm of the height supplies the
common bin cutoff, and `α + σ < 1` absorbs the resulting logarithmic losses. -/
theorem eventually_left_zeros_polynomial_height {α σ η ε : ℝ} (hα : 0 ≤ α) (hσ : α + σ < 1)
    (hη : 0 ≤ η) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ y ^ α →
          ∀ (P : Finset (DirichletCharacter ℂ q)) (S : DirichletCharacter ℂ q → Finset ℂ),
            (∀ χ ∈ P, χ ≠ 1) →
              (∀ χ ∈ P, ∀ ρ ∈ S χ, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ σ ∧ |ρ.im| ≤ y ^ η) →
              ∑ χ ∈ P,
                  ∑ ρ ∈ S χ,
                    (MeromorphicOn.divisor
                          (@DirichletCharacter.completedLFunction χ.conductor ⟨χ.conductor_ne_zero⟩
                            χ.primitiveCharacter)
                          Set.univ ρ :
                        ℝ) *
                      (y ^ ρ.re / ‖ρ‖) ≤
                ε * y := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  let d := η / Real.log 2
  have hd : 0 ≤ d := div_nonneg hη h₂.le
  have hD : 0 ≤ 2 + d := by linarith only [hd]
  filter_upwards [eventually_level_left_zero_sum_small hα hσ hD hε,
    Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy₁
  intro q _ hq P S hP hS
  let k := Nat.log 2 (⌊y ^ η⌋₊ + 1)
  have hT : 1 ≤ y ^ η := Real.one_le_rpow hy₁ hη
  have hk : (2 : ℝ) ^ k ≤ (⌊y ^ η⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero ⌊y ^ η⌋₊)
  have hklog :=
    Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 2) k)
      (hk.trans
        (by linarith only [Nat.floor_le (zero_le_one.trans hT), hT] :
          (⌊y ^ η⌋₊ : ℝ) + 1 ≤ 2 * y ^ η))
  rw [Real.log_pow, Real.log_mul (by norm_num only) (ne_of_gt (zero_lt_one.trans_le hT)),
    Real.log_rpow (zero_lt_one.trans_le hy₁)] at hklog
  have hkd : (k : ℝ) ≤ 1 + d * Real.log y := by
    have he : d * Real.log 2 = η := div_mul_cancel₀ η (ne_of_gt h₂)
    apply (le_of_mul_le_mul_right ?_ h₂)
    calc
      _ ≤ Real.log 2 + η * Real.log y := hklog
      _ = _ := by rw [add_mul, one_mul, mul_right_comm d, he]
  have hJ : ((k + 1 : ℕ) : ℝ) ≤ (2 + d) * (1 + Real.log y) := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [hkd, hd, Real.log_nonneg hy₁]
  apply hy q (k + 1) hq hJ P S hP
  intro χ hχ ρ hρ
  obtain ⟨hlo, hhi, ht⟩ := hS χ hχ ρ hρ
  exact
    ⟨hlo, hhi, Nat.lt_succ_of_le (Nat.log_mono_right (Nat.add_le_add_right (Nat.floor_mono ht) 1))⟩

/-- One positive absolute constant bounds every finite regularized zero sum with
real parts at most one half and ordinate bounded by a natural height. The character
is primitive nonprincipal with nonprincipal inverse and the scale is at least two.
Multiply the uniform bounded-height count by the origin-free kernel estimate.
This discharges the local counting input for the low left-strip error. -/
theorem regularizedHalfTerm_left_sum_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) [NeZero q],
          2 ≤ q →
            ∀ (χ : DirichletCharacter ℂ q),
              χ.IsPrimitive →
                χ ≠ 1 →
                χ⁻¹ ≠ 1 →
                ∀ (x : ℝ),
                  2 ≤ x →
                    ∀ (H : ℕ) (S : Finset ℂ),
                      (∀ ρ ∈ S, ρ.re ≤ 1 / 2) →
                        (∀ ρ ∈ S, |ρ.im| ≤ H) →
                        ∑ ρ ∈ S, ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
                          ((2 * (H : ℝ) + 1) * K * (Real.log q + Real.log (4 + (H : ℝ)) + 1)) *
                            (2 * Real.sqrt x * (Real.log x) ^ 2 +
                              Real.log 2 * (Real.log x + 1)) := by
  obtain ⟨K, hK, hcount⟩ := uniform_localMultiplicity_bound
  refine ⟨K, hK, ?_⟩
  intro q _ hq χ hp hne hinv x hx H S hre hh
  have hc := sum_completed_divisor_height_bound hK (hcount q hq χ hp hne hinv) H S hh
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have hB : 0 ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 + Real.log 2 * (Real.log x + 1) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg x)) (sq_nonneg _))
      (mul_nonneg hlog2 (by linarith only [hlogx]))
  calc
    _ ≤
        ∑ ρ ∈ S,
          (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
            (2 * Real.sqrt x * (Real.log x) ^ 2 + Real.log 2 * (Real.log x + 1)) :=
      Finset.sum_le_sum (fun ρ hρ ↦ norm_regularHalfTerm_le_low_re hp hne hinv hx (hre ρ hρ))
    _ =
        (∑ ρ ∈ S, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)) *
          (2 * Real.sqrt x * (Real.log x) ^ 2 + Real.log 2 * (Real.log x + 1)) :=
      by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hB

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
