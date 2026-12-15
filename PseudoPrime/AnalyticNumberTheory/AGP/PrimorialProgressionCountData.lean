/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.FixedThetaCountData
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialP2SeedBridge

/-! # Progression count data from primorial P2 seeds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At a specified second-stage scale, apply the theta supply and the
coefficient-60 sieve to produce concrete progression-count data.
The output retains the auxiliary modulus and the exact fifth-power scale. -/
theorem countData_at_primorial_scale {W : Finset ℕ} {C x₀ J D Y : ℕ} {c₀ : ℝ}
    (aux : AGPProgressionAuxiliaryData W C c₀ x₀ 256) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128)
    (hY : 2 ^ 56 ≤ Y) (hAuxScale : aux.x = Y ^ 5) (hqleY : aux.q ≤ Y) (hx₀Y : x₀ ≤ Y)
    (hdivisorScale : ∀ d, d ∣ aux.L → (4 * d) ^ J ≤ Y)
    (hSupply :
      ∀ Z : ℕ,
        x₀ ≤ Z →
          ∃ E : Finset ℕ,
            E.card ≤ D ∧
              (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
              ∀ m d a : ℕ,
                (m = 1 ∨ m = 4) →
                  0 < d →
                  Nat.Coprime d m →
                  1 < d * m →
                  (d * m) ^ J ≤ Z →
                  Nat.Coprime a (d * m) →
                  (∀ e ∈ E, ¬e ∣ d * m) →
                  (((d * Z ^ 3 : ℕ) : ℝ) / (2 * (Nat.totient (d * m) : ℝ))) ≤
                    thetaInProgressionReal ((d * Z ^ 3 : ℕ) : ℝ) (d * m) a) :
    ∃ data : AGPProgressionCountData W C c₀ x₀, data.L = aux.L ∧ data.x = Y ^ 5 ∧ data.q ≤ Y := by
  have hbetaQuarter : (1 / 4 : ℝ) < fifthPowerProgressionAverageCoeff 60 (1 / 256) := by
    rw [fifthPowerAverage_sixty_values.1]; norm_num only
  have hbeta : 0 < fifthPowerProgressionAverageCoeff 60 (1 / 256) :=
    lt_trans (by norm_num only : (0 : ℝ) < 1 / 4) hbetaQuarter
  have hcoeffmargin : 16 * (2 ^ D : ℝ) * c₀ < fifthPowerProgressionAverageCoeff 60 (1 / 256) := by
    calc
      16 * (2 ^ D : ℝ) * c₀ = 16 * (c₀ * (2 ^ D : ℝ)) := by ring
      _ ≤ 16 * (1 / 128 : ℝ) := mul_le_mul_of_nonneg_left hfactor (by norm_num only)
      _ < 1 / 4 := by norm_num only
      _ < fifthPowerProgressionAverageCoeff 60 (1 / 256) := hbetaQuarter
  obtain ⟨E, hEcard, hEindividual, hTheta⟩ := hSupply Y hx₀Y
  have hEconditions : (∀ e ∈ E, 1 < e) ∧ ∀ e ∈ E, ¬e ∣ 4 := by
    constructor
    · intro e he
      exact (hEindividual e he).1
    · intro e he
      exact (hEindividual e he).2
  let y := reliableProp15DivisorCutoff (Y ^ 5)
  let T :=
    Nat.floor (reliableProp15Coefficient c₀ 4 (Y ^ 5) * ((restrictedDivisors aux.L y).card : ℝ)) + 1
  have hLpos : 0 < aux.L := lt_trans (by norm_num only : 0 < 2) aux.hL
  have hLne : aux.L ≠ 0 := Nat.ne_of_gt hLpos
  have hL'div : exceptionalFreePartForModulus aux.L E 4 ∣ aux.L :=
    (exceptionalFreePartForModulus_properties aux.L E 4 hLne aux.hProp15Input.1).2.2.1
  have hL'pos : 0 < exceptionalFreePartForModulus aux.L E 4 := Nat.pos_of_dvd_of_pos hL'div hLpos
  have hL'ne : exceptionalFreePartForModulus aux.L E 4 ≠ 0 := Nat.ne_of_gt hL'pos
  have hDmem :
    ∀ d,
      d ∈ largeRestrictedDivisors (exceptionalFreePartForModulus aux.L E 4) y aux.q →
        d ∣ exceptionalFreePartForModulus aux.L E 4 ∧ d ≤ y ∧ aux.q < d := by
    intro d hdD
    exact (mem_largeRestrictedDivisors hL'ne).mp hdD
  have hpos :
    ∀ d, d ∈ largeRestrictedDivisors (exceptionalFreePartForModulus aux.L E 4) y aux.q → 0 < d := by
    intro d hdD
    exact Nat.pos_of_dvd_of_pos (hDmem d hdD).1 hL'pos
  have hd :
    ∀ d,
      d ∈ largeRestrictedDivisors (exceptionalFreePartForModulus aux.L E 4) y aux.q →
        d ≤ Y ^ 2 := by
    intro d hdD
    exact le_trans ((hDmem d hdD).2.1) (prop15Cutoff_fifthPower_le_square Y)
  have hdm :
    ∀ d,
      d ∈ largeRestrictedDivisors (exceptionalFreePartForModulus aux.L E 4) y aux.q →
        Nat.Coprime d 4 := by
    intro d hdD
    exact Nat.Coprime.coprime_dvd_left (dvd_trans (hDmem d hdD).1 hL'div) aux.hProp15Input.2.1
  have htheta :
    ∀ d,
      ∀ hdD : d ∈ largeRestrictedDivisors (exceptionalFreePartForModulus aux.L E 4) y aux.q,
        ((d * Y ^ 3 : ℕ) : ℝ) / (2 * (Nat.totient (d * 4) : ℝ)) ≤
          thetaInProgressionReal ((d * Y ^ 3 : ℕ) : ℝ) (d * 4)
            (progressionCoprimeResidue d 4 3 (hdm d hdD)) := by
    intro d hdD
    have havoid : ∀ e ∈ E, ¬e ∣ d * 4 :=
      exceptionalFreePartForModulus_divisors_avoid aux.L E 4 hLne aux.hProp15Input.1 hEconditions.1
        hEconditions.2 aux.hProp15Input.2.1 d (hDmem d hdD).1
    have hdscale : (d * 4) ^ J ≤ Y := by
      simpa only [Nat.mul_comm d 4] using hdivisorScale d (dvd_trans (hDmem d hdD).1 hL'div)
    have h1d : 1 ≤ d := Nat.succ_le_iff.mpr (hpos d hdD)
    have h2le : 2 ≤ d * 4 := by
      calc
        2 = 1 * 2 := by norm_num only
        _ ≤ d * 4 := Nat.mul_le_mul h1d (by norm_num only)
    have hdgt : 1 < d * 4 := lt_of_lt_of_le (by norm_num only) h2le
    have hres :=
      progressionCoprimeResidue_spec d 4 3 (hdm d hdD) (by norm_num only : Nat.Coprime 3 4)
    exact
      hTheta 4 d (progressionCoprimeResidue d 4 3 (hdm d hdD)) (Or.inr rfl) (hpos d hdD) (hdm d hdD)
        hdgt hdscale hres.2.2 havoid
  have hrecip : (∑ r ∈ aux.L.primeFactors, (r : ℝ)⁻¹) ≤ (1 / 256 : ℝ) := aux.hReciprocal
  have hBT :
    ∀ d,
      ∀ hdD : d ∈ largeRestrictedDivisors (exceptionalFreePartForModulus aux.L E 4) y aux.q,
        ∀ r : { r // r ∈ aux.L.primeFactors },
          (primeCountInProgression (d * Y ^ 3) (d * r.val * 4)
                (progressionCoprimeResidue (d * r.val) 4 3
                  (Nat.Coprime.mul_left (hdm d hdD)
                    (Nat.Coprime.of_dvd_left (Nat.mem_primeFactors.mp r.property).2.1
                      aux.hProp15Input.2.1))) :
              ℝ) ≤
            60 * (r.val : ℝ)⁻¹ *
              (((d * Y ^ 3 : ℕ) : ℝ) / (Nat.totient (d * 4) : ℝ) / Real.log ((Y ^ 5 : ℕ) : ℝ)) := by
    intro d hdD r
    have hrprop := Nat.mem_primeFactors.mp r.property
    exact
      agp_sieve_bound_sixty hY (Nat.pos_of_ne_zero hLne) (hpos d hdD)
        (dvd_trans (hDmem d hdD).1 hL'div) hrprop.1 hrprop.2.1
        (le_trans (aux.hfactor r.val hrprop.2.1 hrprop.1) hqleY) aux.hProp15Input.2.1 hrecip
  have hcoeff : 0 < fifthPowerProgressionAverageCoeff 60 (1 / 256) := hbeta
  let data :=
    countData_fifthPower_brunTitchmarsh W C c₀ x₀ Y x₀ y D T E 60 (1 / 256) (by norm_num only) aux
      hY (by rfl) hcoeff hEconditions hEcard hAuxScale rfl rfl hpos hd hdm htheta hrecip hBT
      hcoeffmargin
  exact ⟨data, rfl, rfl, hqleY⟩

/--
Inputs: a fixed exponent and exceptional-set bound, together with the small-modulus
theta supply at every sufficiently large scale.

Claim: these data construct `AGPProgressionCountDataExists` without assuming the
initial uniform Proposition 1.5 count.

Proof: choose the coefficient from the exceptional-set budget, use the primorial P2
bridge to build full-divisor auxiliary data, then apply the theta and coarse-sieve
progression-count construction.

Role: joins the proposed narrow theta interface to the final finite progression data.
The theta supply itself remains the analytic input to be proved unconditionally.
-/
theorem countData_of_primorial_powTwo_theta (J D Xtheta : ℕ) (hJ : 1 ≤ J)
    (hSupply :
      ∀ Z : ℕ,
        Xtheta ≤ Z →
          ∃ E : Finset ℕ,
            E.card ≤ D ∧
              (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
              ∀ m d a : ℕ,
                (m = 1 ∨ m = 4) →
                  0 < d →
                  Nat.Coprime d m →
                  1 < d * m →
                  (d * m) ^ J ≤ Z →
                  Nat.Coprime a (d * m) →
                  (∀ e ∈ E, ¬e ∣ d * m) →
                  (((d * Z ^ 3 : ℕ) : ℝ) / (2 * (Nat.totient (d * m) : ℝ))) ≤
                    thetaInProgressionReal ((d * Z ^ 3 : ℕ) : ℝ) (d * m) a) :
    AGPProgressionCountDataExists := by
  let c₀ : ℝ := 1 / (128 * (2 ^ D : ℝ))
  let x₀ : ℕ := max 2 Xtheta
  have hpowPos : 0 < (2 ^ D : ℝ) := pow_pos zero_lt_two D
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    exact one_div_pos.mpr (mul_pos (by norm_num only : (0 : ℝ) < 128) hpowPos)
  have hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128 := by
    dsimp only [c₀]
    rw [← div_div, div_mul_cancel₀ _ hpowPos.ne']
  have hXtheta : Xtheta ≤ x₀ := le_max_right _ _
  have hSupply' :
    ∀ Z : ℕ,
      x₀ ≤ Z →
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
            ∀ m d a : ℕ,
              (m = 1 ∨ m = 4) →
                0 < d →
                Nat.Coprime d m →
                1 < d * m →
                (d * m) ^ J ≤ Z →
                Nat.Coprime a (d * m) →
                (∀ e ∈ E, ¬e ∣ d * m) →
                (((d * Z ^ 3 : ℕ) : ℝ) / (2 * (Nat.totient (d * m) : ℝ))) ≤
                  thetaInProgressionReal ((d * Z ^ 3 : ℕ) : ℝ) (d * m) a := by
    intro Z hZ
    exact hSupply Z (le_trans hXtheta hZ)
  refine ⟨c₀, hc₀, x₀, le_max_left _ _, ?_⟩
  intro W C hWpos
  obtain ⟨Y, aux, hY, hAuxScale, hqleY, hx₀Y, hdivisorScale⟩ :=
    exists_full_divisor_data_of_p2_primorial (R := 256) hc₀ hJ (by decide) W C D x₀ hfactor hSupply'
  obtain ⟨data, _, hx, hq⟩ :=
    countData_at_primorial_scale aux hfactor hY hAuxScale hqleY hx₀Y hdivisorScale hSupply'
  exact ⟨Y, data, hY, hx, hq⟩

/-- Lower both cutoffs while retaining all divisors of the same seed modulus.
The logarithmic coefficient increases, so the original strict margin suffices. -/
theorem auxiliaryData_reduce_scale {W : Finset ℕ} {C x₀ R Y Y₀ q : ℕ} {c₀ : ℝ}
    (aux : AGPProgressionAuxiliaryData W C c₀ x₀ R) (hc₀ : 0 ≤ c₀) (hY : 1 < Y)
    (hOld : aux.x = Y₀ ^ 5) (hYY : Y ≤ Y₀) (hx₀ : x₀ ≤ Y ^ 5)
    (hpow : aux.L.primeFactors.card ^ 4 ≤ Y ^ 5) (hL : aux.L ≤ Y ^ 2) (hq : q ≤ aux.q)
    (hC : max C (W.sup id) ≤ q) (hfactor : ∀ r, r ∣ aux.L → r.Prime → r ≤ q) :
    ∃ reduced : AGPProgressionAuxiliaryData W C c₀ x₀ R,
      reduced.L = aux.L ∧ reduced.q = q ∧ reduced.x = Y ^ 5 := by
  have hx : Y ^ 5 ≤ aux.x := hOld ▸ Nat.pow_le_pow_left hYY 5
  have hne := (Nat.zero_lt_two.trans aux.hL).ne'
  have hnewDiv :
    restrictedDivisors aux.L (reliableProp15DivisorCutoff (Y ^ 5)) = aux.L.divisors := by
    rw [prop15Cutoff_fifthPower_eq_square Y (Nat.zero_lt_one.trans hY)]
    exact restrictedDivisors_eq_divisors_of_le hne hL
  have holdDiv : restrictedDivisors aux.L (reliableProp15DivisorCutoff aux.x) = aux.L.divisors := by
    apply restrictedDivisors_eq_divisors_of_le hne
    rw [hOld, prop15Cutoff_fifthPower_eq_square Y₀ (Nat.zero_lt_one.trans (hY.trans_le hYY))]
    exact hL.trans (Nat.pow_le_pow_left hYY 2)
  have hlog : 0 < Real.log ((Y ^ 5 : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hY.trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) Y)
  have hco : reliableProp15Coefficient c₀ 4 aux.x ≤ reliableProp15Coefficient c₀ 4 (Y ^ 5) := by
    unfold reliableProp15Coefficient
    have hφ : 0 < (Nat.totient 4 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 4)
    exact
      div_le_div_of_nonneg_left hc₀ (mul_pos hφ hlog)
        (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast Nat.pow_pos (Nat.zero_lt_one.trans hY))
            (by exact_mod_cast hx))
          hφ.le)
  have hmargin := aux.hlower
  rw [holdDiv] at hmargin
  have hq' :
    ((2 ^ W.card * ⌊(ArithmeticFunction.carmichael aux.L : ℝ) * Real.log aux.L⌋₊ + q : ℕ) : ℝ) ≤
      ((2 ^ W.card * ⌊(ArithmeticFunction.carmichael aux.L : ℝ) * Real.log aux.L⌋₊ + aux.q : ℕ) :
        ℝ) := by
    exact_mod_cast Nat.add_le_add_left hq _
  have hnewMargin :=
    hq'.trans_lt (hmargin.trans_le (mul_le_mul_of_nonneg_right hco (Nat.cast_nonneg _)))
  rw [← hnewDiv] at hnewMargin
  exact
    ⟨⟨aux.L, q, Y ^ 5, aux.hL, hx₀,
        ⟨aux.hProp15Input.1, aux.hProp15Input.2.1, hpow, aux.hProp15Input.2.2.2⟩, aux.hReciprocal,
        hC, hfactor, aux.hlambda, hnewMargin⟩,
      rfl, rfl, rfl⟩

end PseudoPrime.AnalyticNumberTheory.AGP
