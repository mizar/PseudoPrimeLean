/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Tactic.NormNum.LegendreSymbol

public import PseudoPrime.PrimeTest.MillerRabin.AGP.InitialBasesUnbounded
public import PseudoPrime.PrimeTest.MillerRabin.AGP.StructuralWitnessBound
public import PseudoPrime.PrimeTest.MillerRabin.AGP.FiniteBaseExamples

/-! # The least Carmichael number passing a finite set of positive bases -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The least Carmichael number passing strong Miller–Rabin at every base in W.
Positivity of the bases ensures existence by the unconditional initial-segment theorem. -/
noncomputable def leastPassingCarmichael (W : Finset ℕ) (_hW : ∀ b ∈ W, 0 < b) : ℕ :=
  sInf {n : ℕ | Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)}

/-- The minimum is attained and is at most every passing Carmichael number, including
when W is empty. No size comparison between the bases and the witness is needed. -/
theorem isLeast_passingCarmichael (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) :
    IsLeast {n : ℕ | Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)}
      (leastPassingCarmichael W hW) := by
  obtain ⟨n, _, hc, hp⟩ := agp_initial_bases_unbounded (W.sup id) 0
  have hex :
    ∃ n : ℕ, Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) :=
    ⟨n, hc, fun b hb => hp b (hW b hb) (Finset.le_sup (f := id) hb)⟩
  exact ⟨Nat.sInf_mem hex, fun _ hn => Nat.sInf_le hn⟩

/-- A real upper bound for the minimum is equivalent to the existence of a passing
Carmichael witness below that bound. This transfers finite and asymptotic estimates alike. -/
theorem leastPassingCarmichael_le_iff (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) (X : ℝ) :
    (leastPassingCarmichael W hW : ℝ) ≤ X ↔
      ∃ n : ℕ,
        (n : ℝ) ≤ X ∧
          Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have h := isLeast_passingCarmichael W hW
  exact ⟨fun hX => ⟨_, hX, h.1⟩, fun ⟨_, hn, hc⟩ => (Nat.cast_le.mpr (h.2 hc)).trans hn⟩

/-- GRH bounds the minimum with coefficient 2.08 and a single constant for all positive W. -/
theorem leastPassingCarmichael_le_GRH (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
        (leastPassingCarmichael W hW : ℝ) ≤
          Real.exp
            ((structuralHeight C W) ^
              ((52 / 25) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨C, hC, h⟩ := uniform_structural_witness_GRH hg
  exact ⟨C, hC, fun W hW => (leastPassingCarmichael_le_iff W hW _).mpr (h W hW)⟩

/-- Under GRH each coefficient strictly above the golden-ratio threshold bounds the
least passing Carmichael number with a height constant uniform over positive base sets. -/
theorem leastPassingCarmichael_le_golden_GRH
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {A : ℝ}
    (hA : 1 / Real.log Real.goldenRatio < A) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
        (leastPassingCarmichael W hW : ℝ) ≤
          Real.exp ((structuralHeight C W) ^ (A * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨C, hC, h⟩ := uniform_witness_above_golden_GRH hg hA
  exact ⟨C, hC, fun W hW => (leastPassingCarmichael_le_iff W hW _).mpr (h W hW)⟩

/-- The two remaining large-modulus theta estimates imply the coefficient 2.31
for the minimum over witnesses, uniformly over all finite positive base sets. -/
theorem leastPassingCarmichael_le_of_large_theta :
    ∃ c : ℝ,
      0 < c ∧
        ∀ B : ℕ,
          AnalyticNumberTheory.AGP.LargePrimorialTheta c B →
            AnalyticNumberTheory.AGP.LargeSeedTheta c B →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((231 / 100) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨c, hc, hs⟩ := uniform_witness_of_large_divisor_theta
  refine ⟨c, hc, fun B hf ht => ?_⟩
  obtain ⟨C, hC, h⟩ := hs B hf ht
  exact ⟨C, hC, fun W hW => (leastPassingCarmichael_le_iff W hW _).mpr (h W hW)⟩

/-- At coefficient 2.30131, the two divisor theta estimates at a suitable seed scale
bound the least passing Carmichael number for every finite positive base set. -/
theorem leastPassingCarmichael_le_230131 :
    ∃ ρ θ : ℝ,
      0 < ρ ∧
        0 < θ ∧
        θ < 5 / 12 ∧
        ∀ D₁ D₂ : ℕ,
          (∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SmoothPrimorialTheta ρ θ D₁ z) →
            (∀ᶠ u : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SeedDivisorTheta u D₂) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨ρ, θ, hρ, ht, ht', hs⟩ :=
    uniform_witness_of_entropy_theta (A := 230131 / 100000)
      (AnalyticNumberTheory.AGP.unconditional_coefficient_interval.2.trans (by norm_num only))
  refine ⟨ρ, θ, hρ, ht, ht', fun D₁ D₂ hf hd => ?_⟩
  obtain ⟨C, hC, hw⟩ := hs D₁ D₂ hf hd
  exact ⟨C, hC, fun W hW => (leastPassingCarmichael_le_iff W hW _).mpr (hw W hW)⟩

/-- Coefficient 2.30131 requires only the two divisor estimates above positive
power cutoffs. Both small-modulus ranges are supplied unconditionally. -/
theorem leastPassingCarmichael_230131_above_power :
    ∃ ρ θ c₁ c₂ : ℝ,
      0 < ρ ∧
        0 < θ ∧
        θ < 5 / 12 ∧
        0 < c₁ ∧
        0 < c₂ ∧
        ∀ B₁ B₂ : ℕ,
          AnalyticNumberTheory.AGP.LargeSmoothPrimorialTheta ρ θ c₁ B₁ →
            AnalyticNumberTheory.AGP.LargeSeedTheta c₂ B₂ →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨ρ, θ, hρ, ht, ht', hw⟩ := leastPassingCarmichael_le_230131
  obtain ⟨c₁, hc₁, D₁, hf⟩ :=
    AnalyticNumberTheory.AGP.smooth_primorial_theta_above_power (ht'.trans (by norm_num only))
  obtain ⟨c₂, hc₂, D₂, hs⟩ := AnalyticNumberTheory.AGP.seed_theta_above_power
  exact
    ⟨ρ, θ, c₁, c₂, hρ, ht, ht', hc₁, hc₂, fun B₁ B₂ h₁ h₂ =>
      hw (D₁ + B₁) (D₂ + B₂) (hf ρ hρ B₁ h₁) (hs B₂ h₂)⟩

/-- For coefficient 2.30131 one distribution exponent strictly below 5/12 suffices
for both stages. The exceptional family is uniform within each outer-scale window. -/
theorem leastPassingCarmichael_230131_of_window :
    ∃ α : ℝ,
      2 / 5 < α ∧
        α < 5 / 12 ∧
        ∀ D : ℕ,
          (∀ᶠ X : ℝ in Filter.atTop,
              ∃ E : Finset ℕ,
                E.card ≤ D ∧
                  (∀ e ∈ E, 1 < e) ∧
                  (∀ e ∈ E, ¬e ∣ 4) ∧ AnalyticNumberTheory.AGP.ThetaOutsideWindow α X E) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨ρ, θ, hρ, _, ht, hmain⟩ := leastPassingCarmichael_le_230131
  let α := max θ (83 / 200 : ℝ)
  refine
    ⟨α, lt_of_lt_of_le (by norm_num only : (2 / 5 : ℝ) < 83 / 200) (le_max_right _ _),
      max_lt ht (by norm_num only), fun D hw => ?_⟩
  apply hmain D D
  · apply AnalyticNumberTheory.AGP.smooth_primorial_theta_of_window (α := α) hρ (le_max_left θ _)
    filter_upwards [hw] with X h
    obtain ⟨E, hD, he, _, hθ⟩ := h
    exact ⟨E, hD, he, hθ⟩
  · apply (divisor_estimates_of_theta_window D ?_).2
    filter_upwards [hw, Filter.eventually_ge_atTop (1 : ℝ)] with X h hx
    obtain ⟨E, hD, he, hfour, hθ⟩ := h
    exact ⟨E, hD, he, hfour, AnalyticNumberTheory.AGP.theta_window_of_le hx (le_max_right _ _) hθ⟩

/-- A single fixed-level rectangle estimate suffices for coefficient 2.30131.
Choose the split and positive lower-strip loss before the density constant and the base set.
The resulting theta window supplies both divisor estimates. -/
theorem leastPassingCarmichael_230131_of_density :
    ∃ τ δ : ℝ,
      1 / 2 ≤ τ ∧
        τ < 3 / 5 ∧
          0 < δ ∧
            ∀ K : ℝ,
              0 ≤ K →
                (∀ n J : ℕ,
                    0 < n →
                      2 ≤ J →
                        ∀ σ : ℝ,
                          τ ≤ σ →
                            σ ≤ 1 →
                              let e :=
                                if σ ≤ 4 / 5 then
                                  (if σ ≤ 3 / 4 then 3 * (1 - σ) / (2 - σ)
                                    else 3 * (1 - σ) / (3 * σ - 1)) +
                                    δ
                                else 12 / 5 * (1 - σ)
                              open PseudoPrime.AnalyticNumberTheory in
                              (((DirichletLFunction.LogFreeDensity.occurrenceLedger
                                          n σ J).filter
                                      (fun o ↦ o.1.val + 1 ∣ n)).card :
                                  ℝ) ≤
                                K * ((n : ℝ) * J) ^ e) →
                  ∃ C > Real.exp (Real.exp 1),
                    ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
                      (leastPassingCarmichael W hW : ℝ) ≤
                        Real.exp
                          ((structuralHeight C W) ^
                            ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨θ, ht, ht', hw⟩ := leastPassingCarmichael_230131_of_window
  have hθ := (by norm_num only : (0 : ℝ) < 2 / 5).trans ht
  obtain ⟨A, δ, τ, hA, hr, hd, hlo, _, hm, hs, hcount⟩ :=
    AnalyticNumberTheory.AGP.levelDensityAt_common_split hθ ht'
  refine ⟨τ, δ, hlo, by linarith only [hm, ht], hd, fun K hK h => ?_⟩
  obtain ⟨D, hD⟩ :=
    AnalyticNumberTheory.AGP.eventually_theta_window_of_density hK hθ.le hlo hm
      ((by norm_num only : (0 : ℝ) ≤ 12 / 5).trans hA.le) (sub_pos.mpr hr)
      (le_of_eq (sub_sub_cancel 1 (A * θ)).symm) hs (hcount K hK h)
  exact hw D hD

/-- The single-exponent fixed-modulus density estimate of AGP (2.1) suffices at
one exponent A > 12/5 for the coefficient 2.30131. The common split lies above
1 - 1/A, so the rectangle estimate is used only within its stated strip. -/
theorem leastPassingCarmichael_of_level_exponent :
    ∃ A : ℝ,
      12 / 5 < A ∧
        ∀ K : ℝ,
          0 ≤ K →
            (∀ n J : ℕ,
              0 < n →
                2 ≤ J →
                ∀ σ : ℝ,
                  1 - 1 / A ≤ σ →
                    σ < 1 →
                    (((AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.occurrenceLedger n σ
                                J).filter
                            (fun o ↦ o.1.val + 1 ∣ n)).card :
                        ℝ) ≤
                      K * ((n : ℝ) * J) ^ (A * (1 - σ))) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨θ, ht, ht', hw⟩ := leastPassingCarmichael_230131_of_window
  have hθ := (by norm_num only : (0 : ℝ) < 2 / 5).trans ht
  obtain ⟨A, _, hA, hr, _, _⟩ := AnalyticNumberTheory.AGP.density_margin_below_five_twelfths hθ ht'
  have hA₀ := (by norm_num only : (0 : ℝ) < 12 / 5).trans hA
  obtain ⟨τ, hlo, _, hm, hs⟩ :=
    AnalyticNumberTheory.AGP.exists_common_density_split hθ
      ((by norm_num only : (2 : ℝ) ≤ 12 / 5).trans hA.le) hr
  have htA := (lt_div_iff₀ hA₀).mpr ((mul_comm A (1 - τ)) ▸ hs)
  refine ⟨A, hA, fun K hK h => ?_⟩
  have hc : AnalyticNumberTheory.AGP.LevelDensityAt τ A K := by
    apply AnalyticNumberTheory.AGP.levelDensityAt_of_rectangle
    intro n J hn hJ σ hσ hi
    rcases hi.lt_or_eq with hlt | rfl
    · exact h n J hn hJ σ (by linarith only [htA, hσ]) hlt
    · simpa only [AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.occurrenceLedger_one,
        Finset.filter_empty, Finset.card_empty, Nat.cast_zero, sub_self, mul_zero, Real.rpow_zero,
        mul_one] using hK
  obtain ⟨D, hD⟩ :=
    AnalyticNumberTheory.AGP.eventually_theta_window_of_density hK hθ.le hlo hm hA₀.le
      (sub_pos.mpr hr) (le_of_eq (sub_sub_cancel 1 (A * θ)).symm) hs hc
  exact hw D hD

/-- For coefficient 2.30131 it suffices to prove the fixed-level zero count
once the conductor-height product exceeds any fixed threshold. The finitely many
remaining rectangles are absorbed into the density constant before choosing C. -/
theorem leastPassingCarmichael_of_asymptotic_density :
    ∃ A : ℝ,
      12 / 5 < A ∧
        ∀ (K : ℝ) (N : ℕ),
          (∀ n J : ℕ,
              0 < n →
                2 ≤ J →
                N ≤ n * J →
                ∀ σ : ℝ,
                  1 - 1 / A ≤ σ →
                    σ < 1 →
                    (((AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.occurrenceLedger n σ
                                J).filter
                            (fun o ↦ o.1.val + 1 ∣ n)).card :
                        ℝ) ≤
                      K * ((n : ℝ) * J) ^ (A * (1 - σ))) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨A, hA, hw⟩ := leastPassingCarmichael_of_level_exponent
  refine ⟨A, hA, fun K N h => ?_⟩
  obtain ⟨D, hD, hc⟩ :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.rectangle_density_of_large_product
      ((by norm_num only : (0 : ℝ) ≤ 12 / 5).trans hA.le) N h
  exact hw D hD hc

/-- A fixed lower-strip loss of 1/75 suffices with the 7/3 density exponent.
Above 4/5 the log-free 12/5 estimate suffices. Both estimates need only hold
for large conductor-height product and may use one common implied constant. -/
theorem leastPassingCarmichael_of_split_density (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (h :
      ∀ n J : ℕ,
        0 < n →
          2 ≤ J →
            N ≤ n * J →
              ∀ σ : ℝ,
                7 / 12 ≤ σ →
                  σ < 1 →
                    let e := if σ ≤ 4 / 5 then 7 / 3 * (1 - σ) + 1 / 75 else 12 / 5 * (1 - σ)
                    (((AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.occurrenceLedger n σ
                                J).filter
                            (fun o ↦ o.1.val + 1 ∣ n)).card :
                        ℝ) ≤
                      K * ((n : ℝ) * J) ^ e) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
        (leastPassingCarmichael W hW : ℝ) ≤
          Real.exp
            ((structuralHeight C W) ^
              ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨A, hA, hw⟩ := leastPassingCarmichael_of_asymptotic_density
  apply hw K N
  intro n J hn hJ hN σ hlo hhi
  have hA₀ := (by norm_num only : (0 : ℝ) < 12 / 5).trans hA
  have hcut : 1 / A ≤ 5 / 12 := (div_le_iff₀ hA₀).mpr (by linarith only [hA])
  apply (h n J hn hJ hN σ (by linarith only [hlo, hcut]) hhi).trans
  apply mul_le_mul_of_nonneg_left _ hK
  apply
    Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hn)
        (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ)))
  have he := mul_le_mul_of_nonneg_right hA.le (sub_nonneg.mpr hhi.le)
  split_ifs with hs
  · linarith only [he, hs]
  · exact he

open Classical in
/-- A split density bound summed over the nonprincipal characters modulo each positive
integer implies the uniform coefficient 2.30131 for every finite set of positive bases.
The positive lower edge permits replacing the original counts by the primitive ledger. -/
theorem leastPassingCarmichael_of_character_density (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (h :
      ∀ (n J : ℕ) [NeZero n],
        2 ≤ J →
          N ≤ n * J →
            ∀ σ : ℝ,
              7 / 12 ≤ σ →
                σ < 1 →
                  let e := if σ ≤ 4 / 5 then 7 / 3 * (1 - σ) + 1 / 75 else 12 / 5 * (1 - σ)
                  (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
                      if hχ : χ ≠ 1 then
                        AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hχ σ J
                      else 0) ≤
                    K * ((n : ℝ) * J) ^ e) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
        (leastPassingCarmichael W hW : ℝ) ≤
          Real.exp
            ((structuralHeight C W) ^
              ((230131 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  apply leastPassingCarmichael_of_split_density K hK N
  intro n J hn hJ hN σ hlo hhi
  let : NeZero n := ⟨hn.ne'⟩
  rw [AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.ledger_card_eq_level_count (le_refl n)
      ((by norm_num only : (0 : ℝ) < 7 / 12).trans_le hlo) hhi.le]
  exact h n J hJ hN σ hlo hhi

/-- The single modular certificate for bases six, ten, and fifteen bounds their minimum. -/
theorem leastPassingCarmichael_six_ten_fifteen
    (hW : ∀ b ∈ ({6, 10, 15} : Finset ℕ), 0 < b := by decide) :
    leastPassingCarmichael {6, 10, 15} hW ≤ 3215031751 :=
  (isLeast_passingCarmichael _ hW).2 six_ten_fifteen_witness

/-- Rank zero with no forbidden factor three modulo four gives the minimum bound 8911. -/
theorem leastPassingCarmichael_le_8911 {W : Finset ℕ} (hW : ∀ b ∈ W, 0 < b)
    (hr : squareClassRank W = 0) (hν : AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W = 0) :
    leastPassingCarmichael W hW ≤ 8911 :=
  (isLeast_passingCarmichael W hW).2 (rank_zero_witness_8911 hW hr hν)

/-- Every subset of the singleton base one, including the empty set, has minimum at most 561. -/
theorem leastPassingCarmichael_le_561 {W : Finset ℕ} (h : W ⊆ {1}) :
    leastPassingCarmichael W
        (fun b hb => (Finset.mem_singleton.mp (h hb) : b = 1) ▸ Nat.zero_lt_one) ≤
      561 := by
  exact (isLeast_passingCarmichael W _).2 (singleton_subset_witness_561 h)

/-- A square-rank count after filtering suffices for the finite power bound on the minimum. -/
theorem leastPassingCarmichael_le_of_rank {Y L k : ℕ} {W P : Finset ℕ} (hL : 2 < L)
    (hm : 3 ≤ ArithmeticFunction.carmichael L) (hk : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) :
    let F := insert (k * L + 1) (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W 0)
    let K := totientProductCap L
    2 ^ squareClassRank W * (K - 1) < (P \ F).card → leastPassingCarmichael W hW ≤ Y ^ K := by
  intro F K hcount
  obtain ⟨n, _, _, _, _, hn, hY, hc, hb⟩ :=
    bounded_witness_of_square_rank_count (C := 0) hL hm hk hW hp hcount
  exact ((isLeast_passingCarmichael W hW).2 ⟨hc, hb⟩).trans (hn.trans hY)

/-- The realized-signature threshold bounds the minimum by a product of K surviving
primes, hence by Y^K. Only forbidden candidates actually in P count against the threshold. -/
theorem leastPassingCarmichael_le_candidate_product {Y L k : ℕ} {W P : Finset ℕ} (hL : 2 < L)
    (hm : 3 ≤ ArithmeticFunction.carmichael L) (hk : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) :
    let F := insert (k * L + 1) (AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W 0)
    let K := totientProductCap L
    (P ∩ F).card + legendreSignatureCount W (P \ F) * (K - 1) < P.card →
      ∃ V ⊆ P \ F,
        V.card = K ∧ leastPassingCarmichael W hW ≤ ∏ p ∈ V, p ∧ (∏ p ∈ V, p) ≤ Y ^ K := by
  intro F K hcount
  obtain ⟨n, V, hV, hK, _, hn, hY, hc, hb⟩ :=
    bounded_witness_of_realized_count (C := 0) hL hm hk hW hp hcount
  exact ⟨V, hV, hK, ((isLeast_passingCarmichael W hW).2 ⟨hc, hb⟩).trans hn, hY⟩

/-- A finite same-sign subset certifies an upper bound on the least passing
Carmichael number. Check primality, the common Jacobi signs, and the product
congruence at the least common multiple of the prime predecessors. -/
theorem leastPassingCarmichael_le_signed_prod (W Q : Finset ℕ) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ Q, p.Prime) (hcard : 2 ≤ Q.card) (hmod : ∀ p ∈ Q, p % 4 = 3)
    (havoid : ∀ p ∈ Q, ∀ b ∈ W, ¬p ∣ b)
    (hsign : ∀ p ∈ Q, ∀ q ∈ Q, ∀ b ∈ W, jacobiSym (b : ℤ) p = jacobiSym (b : ℤ) q)
    (hres : Q.lcm (fun p ↦ p - 1) ∣ (∏ p ∈ Q, p) - 1) :
    leastPassingCarmichael W hW ≤ ∏ p ∈ Q, p := by
  have horder (p : ℕ) (hpQ : p ∈ Q) : p - 1 ∣ Q.lcm (fun q ↦ q - 1) := Finset.dvd_lcm hpQ
  have hpass :=
    strongMillerRabinPass_all_of_signature_class W hp hcard horder hres hmod hW havoid
      (fun p hpQ q hqQ b hb hp' hq' ↦ by
        rw [@jacobiSym.legendreSym.to_jacobiSym p ⟨hp'⟩,
          @jacobiSym.legendreSym.to_jacobiSym q ⟨hq'⟩]
        exact hsign p hpQ q hqQ b hb)
  exact
    (isLeast_passingCarmichael W hW).2
      ⟨isCarmichael_finset_prime_product hp hcard horder hres, hpass⟩

/-- The signed product of 151, 751 and 28351 bounds the least Carmichael number
passing bases 6, 10, 15, 47 and 83. Check the prime factors and their common
Jacobi signs, and verify the congruence at the lcm of their predecessors. -/
theorem leastPassingCarmichael_le_3215031751 :
    leastPassingCarmichael {6, 10, 15, 47, 83} (by decide) ≤ 3215031751 := by
  let Q : Finset ℕ := {151, 751, 28351}
  have hpr (p : ℕ) (hp : p ∈ Q) : p.Prime := by
    apply Nat.prime_of_mem_primeFactorsList (n := 3215031751)
    rw [show Nat.primeFactorsList 3215031751 = [151, 751, 28351] by decide +kernel]
    simpa only [Q, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
      or_false] using hp
  have hs :
    ∀ p ∈ Q,
      ∀ q ∈ Q,
        ∀ b ∈ ({6, 10, 15, 47, 83} : Finset ℕ), jacobiSym (b : ℤ) p = jacobiSym (b : ℤ) q := by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    norm_num only [and_self]
  have h :=
    leastPassingCarmichael_le_signed_prod {6, 10, 15, 47, 83} Q (by decide +kernel) hpr
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs (by decide +kernel)
  exact h.trans_eq (by decide +kernel)

/-- A certified passing product is the least one if every passing entry in
the bounded Carmichael search is at least as large. Completeness places
the existing least witness in the verified search range. -/
theorem leastPassingCarmichael_eq_of_search (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hc : Nat.IsCarmichael n) (hpass : ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hcheck :
      ∀ m ∈ carmichaelSearch n, (∀ b ∈ W, PrimeTest.StrongMillerRabinPass m (b : ZMod m)) → n ≤ m) :
    leastPassingCarmichael W hW = n := by
  have hm := isLeast_passingCarmichael W hW
  have hle := hm.2 ⟨hc, hpass⟩
  exact le_antisymm hle (hcheck _ (carmichael_mem_search hm.1.1 hle) hm.1.2)

/-- Filter the bounded Carmichael search with the executable strong test
at every requested base. -/
def passingCarmichaelSearch (W : Finset ℕ) (B : ℕ) : List ℕ :=
  let bases := W.sort
  (carmichaelSearch B).filter fun n ↦ bases.all (PrimeTest.strongMillerRabinWithBase n)

/-- The Boolean filter retains exactly the bounded Carmichael numbers passing
every base in the set, by the specification of the executable strong test. -/
theorem mem_passingCarmichaelSearch {W : Finset ℕ} {B n : ℕ} :
    n ∈ passingCarmichaelSearch W B ↔
      Nat.IsCarmichael n ∧ n ≤ B ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  simp only [passingCarmichaelSearch, List.mem_filter, mem_carmichaelSearch_iff, List.all_eq_true,
    Finset.mem_sort, PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass, and_assoc]

/-- A singleton passing search at its own bound certifies the least
Carmichael number passing all the requested positive bases. -/
theorem leastPassing_eq_of_search_singleton (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hn : passingCarmichaelSearch W n = [n]) : leastPassingCarmichael W hW = n := by
  have hmem : n ∈ passingCarmichaelSearch W n := by
    rw [hn]; exact List.mem_singleton_self n
  obtain ⟨hc, _, hpass⟩ := mem_passingCarmichaelSearch.mp hmem
  apply leastPassingCarmichael_eq_of_search W hW hc hpass
  intro m hm hpassm
  have h :=
    mem_passingCarmichaelSearch.mpr
      ⟨carmichael_of_mem_search hm, (mem_carmichaelSearch_iff.mp hm).2, hpassm⟩
  rw [hn] at h
  exact (List.mem_singleton.mp h).ge

/-- Check that each completion in the first-prime branch either reaches
the claimed minimum or fails one of the requested bases. -/
def checkCarmichaelBranch (W : Finset ℕ) (n p : ℕ) : Bool :=
  let bases := W.sort
  (carmichaelSearchRestrictedBranch n p).all fun m ↦
    decide (n ≤ m) || !(bases.all (PrimeTest.strongMillerRabinWithBase m))

/-- A branch passes the check if each of its entries passing the requested bases
is at least the bound. This lets arithmetic certificates establish the check
without evaluating the search. -/
theorem checkCarmichaelBranch_of_pass {W : Finset ℕ} {n p : ℕ}
    (h :
      ∀ m ∈ carmichaelSearchRestrictedBranch n p,
        W.sort.all (PrimeTest.strongMillerRabinWithBase m) = true → n ≤ m) :
    checkCarmichaelBranch W n p = true := by
  apply List.all_eq_true.mpr
  intro m hm
  change (decide (n ≤ m) || !(W.sort.all (PrimeTest.strongMillerRabinWithBase m))) = true
  by_cases hpass : W.sort.all (PrimeTest.strongMillerRabinWithBase m) = true
  · rw [decide_eq_true (h m hm hpass), Bool.true_or]
  · rw [Bool.eq_false_iff.mpr hpass, Bool.not_false, Bool.or_true]

/-- Certify minimality by checking branches whose first prime has cube
at most the bound and divides none of the bases. Any passing Carmichael
number lies in one of these branches. -/
theorem leastPassing_eq_of_pruned_checks (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hc : Nat.IsCarmichael n) (hpass : ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hcheck :
      ∀ p ∈ Nat.primesLE n.sqrt,
        p ^ 3 ≤ n → (∀ b ∈ W, ¬p ∣ b) → checkCarmichaelBranch W n p = true) :
    leastPassingCarmichael W hW = n := by
  apply leastPassingCarmichael_eq_of_search W hW hc hpass
  intro m hm hpassm
  obtain ⟨p, hp, hbranch⟩ := (mem_carmichaelSearch_iff_branch hc.two_lt.le).mp hm
  have hpprime := Nat.prime_of_mem_primesLE hp
  obtain ⟨hdiv, hcube⟩ := carmichael_branch_dvd_cube hpprime.pos hbranch
  have hbranch' : m ∈ carmichaelSearchRestrictedBranch n p := by
    rwa [restrictedBranch_eq n hpprime.pos]
  obtain ⟨hcm, hmn⟩ := mem_carmichaelSearch_iff.mp hm
  have havoid (b : ℕ) (hb : b ∈ W) : ¬p ∣ b := by
    have hu :=
      PrimeTest.strongMillerRabinPass_isUnit (lt_trans (by decide : 1 < 2) hcm.two_lt) hcm.odd
        (hpassm b hb)
    have hcop := (ZMod.isUnit_iff_coprime b m).mp hu
    exact hpprime.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left hdiv)
  have htest := List.all_eq_true.mp (hcheck p hp (hcube.trans hmn) havoid) m hbranch'
  have hpassb : W.sort.all (PrimeTest.strongMillerRabinWithBase m) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    rw [Finset.mem_sort] at hb
    exact PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mpr (hpassm b hb)
  change (decide (n ≤ m) || !(W.sort.all (PrimeTest.strongMillerRabinWithBase m))) = true at htest
  rw [hpassb, Bool.not_true, Bool.or_false] at htest
  exact of_decide_eq_true htest

/-- Independently checked first-prime branches suffice to certify minimality. -/
theorem leastPassing_eq_of_branch_checks (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hc : Nat.IsCarmichael n) (hpass : ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hcheck : ∀ p ∈ Nat.primesLE n.sqrt, checkCarmichaelBranch W n p = true) :
    leastPassingCarmichael W hW = n :=
  leastPassing_eq_of_pruned_checks W hW hc hpass (fun p hp _ _ ↦ hcheck p hp)

/-- Each feasible choice of signature class and subset bounds the same minimum.
The witness may depend on the subset. No nonemptiness condition on the family is required. -/
theorem leastPassingCarmichael_le_class_products {ι : Type*} {W : Finset ℕ} (hW : ∀ b ∈ W, 0 < b)
    (C : Finset ι) (Q : ι → Finset ℕ) (K : ι → ℕ)
    (hw :
      ∀ c ∈ C,
        ∀ V ⊆ Q c,
          V.card = K c →
            ∃ n : ℕ,
              n ≤ ∏ p ∈ V, p ∧
                Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) :
    ∀ c ∈ C, ∀ V ⊆ Q c, V.card = K c → leastPassingCarmichael W hW ≤ ∏ p ∈ V, p := by
  intro c hc V hV hK
  obtain ⟨n, hn, hpass⟩ := hw c hc V hV hK
  exact ((isLeast_passingCarmichael W hW).2 hpass).trans hn

/-- The total candidate count guarantees a feasible signature class after class-specific
exclusions. The least passing Carmichael number is bounded by every cap-sized product
in every feasible class, allowing the cap and exclusions to vary with the class. -/
theorem leastPassingCarmichael_le_feasible {ι : Type*} [DecidableEq ι] {W : Finset ℕ}
    (hW : ∀ b ∈ W, 0 < b) (P : Finset ℕ) (C : Finset ι) (label : ℕ → ι) (K : ι → ℕ)
    (F : ι → Finset ℕ) (hm : ∀ p ∈ P, label p ∈ C) :
    let Q := fun c ↦ P.filter (fun p ↦ label p = c)
    let A := fun c ↦ Q c \ F c
    (∑ c ∈ C, (K c - 1 + (Q c ∩ F c).card)) < P.card →
      (∀ c ∈ C,
          K c ≤ (A c).card →
            ∃ n : ℕ,
              Nat.IsCarmichael n ∧
                (∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) ∧
                ∀ V ⊆ A c, V.card = K c → n ≤ ∏ p ∈ V, p) →
        let D := C.filter (fun c ↦ K c ≤ (A c).card)
        D.Nonempty ∧
          ∀ c ∈ D, ∀ V ⊆ A c, V.card = K c → leastPassingCarmichael W hW ≤ ∏ p ∈ V, p := by
  intro Q A hcount hw D
  obtain ⟨c, hc, hsize⟩ := exists_feasible_signature_class P C label K F hm hcount
  have hD : D.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, hsize⟩⟩
  obtain ⟨n, hcar, hpass, hprod⟩ :=
    bounded_bases_of_feasible_classes D hD A K (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j hj ↦ hw j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
  exact
    ⟨hD, fun j hj V hV hcard ↦
      ((isLeast_passingCarmichael W hW).2 ⟨hcar, hpass⟩).trans (hprod j hj V hV hcard)⟩

/-- Take the first `k` elements in the increasing enumeration of the candidate set. -/
def smallestCandidates (P : Finset ℕ) {k : ℕ} (hk : k ≤ P.card) : Finset ℕ :=
  Finset.univ.map (P.orderEmbOfCardLe hk).toEmbedding

/-- The product of the first `k` candidates is minimal among subsets of size `k`.
The `i`-th element of an increasing enumeration of a competing subset has
rank at least `i` in the full candidate set. -/
theorem smallestCandidates_min_prod (P : Finset ℕ) {k : ℕ} (hk : k ≤ P.card) (V : Finset ℕ)
    (hV : V ⊆ P) (hcard : V.card = k) : (∏ p ∈ smallestCandidates P hk, p) ≤ ∏ p ∈ V, p := by
  let e := P.orderIsoOfFin rfl
  let f := V.orderEmbOfFin hcard
  let rank (i : Fin k) : Fin P.card := e.symm ⟨f i, hV (V.orderEmbOfFin_mem hcard i)⟩
  have hrank : StrictMono rank := by
    intro i j hij
    exact e.symm.strictMono (f.strictMono hij)
  unfold smallestCandidates
  rw [← V.map_orderEmbOfFin_univ hcard, Finset.prod_map, Finset.prod_map]
  apply Finset.prod_le_prod
  intro i _
  let g (j : ℕ) := (rank ⟨min j i.val, (min_le_right _ _).trans_lt i.isLt⟩).val
  have hg : StrictMonoOn g (Set.Iic i.val) := by
    intro a ha b hb hab
    have h : min a i.val < min b i.val := by
      rw [min_eq_left ha, min_eq_left hb]
      exact hab
    exact hrank h
  have hi : i.val ≤ (rank i).val := by simpa only [g, min_self] using hg.Iic_id_le i.val le_rfl
  change (e ⟨i.val, i.isLt.trans_le hk⟩).val ≤ f i
  calc
    _ ≤ (e (rank i)).val := e.monotone hi
    _ = f i := congrArg Subtype.val (e.apply_symm_apply _)

/-- The threshold using just the subgroup generated by the surviving units.
The floor of one excludes empty classes from the feasible search. -/
noncomputable def generatedClassCap (A : ℕ) (P : Finset ℕ) : ℕ :=
  let V := candidateUnits A P
  max 1 (subgroupProductCap (V.lcm orderOf) (Nat.card (Subgroup.closure (↑V : Set (ZMod A)ˣ))))

/-- A finite set stable under the candidate units certifies a bound on the class cap.
Check the power only on those units and use the size of the stable set as the
upper bound on the generated subgroup order. -/
theorem generatedClassCap_le_certificate (A : ℕ) [NeZero A] (P : Finset ℕ) (F : Finset (ZMod A)ˣ)
    {m : ℕ} (hm : 0 < m) (h₁ : 1 ∈ F) (hstep : ∀ u ∈ candidateUnits A P, ∀ x ∈ F, u * x ∈ F)
    (hpow : ∀ u ∈ candidateUnits A P, u ^ m = 1) :
    generatedClassCap A P ≤ max 1 (subgroupProductCap (min m F.card) F.card) := by
  let V := candidateUnits A P
  let H := Subgroup.closure (↑V : Set (ZMod A)ˣ)
  have hF : Nat.card H ≤ F.card := card_closure_le_of_mul_checks V F h₁ hstep
  have he : Monoid.exponent H ≤ m := by
    rw [show Monoid.exponent H = V.lcm orderOf from exponent_closure_eq_lcm V]
    exact Nat.le_of_dvd hm (Finset.lcm_dvd (fun u hu ↦ orderOf_dvd_iff_pow_eq_one.mpr (hpow u hu)))
  have heH : Monoid.exponent H ≤ Nat.card H :=
    Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card
  unfold generatedClassCap
  apply max_le_max_left
  rw [← exponent_closure_eq_lcm]
  exact
    subgroupProductCap_mono Monoid.ExponentExists.of_finite.exponent_pos (le_min he (heH.trans hF))
      hF heH (min_le_right _ _)

/-- In a class with common seed signs, generating the subgroup from the surviving
units gives a threshold at most that of the full sign subgroup. -/
theorem generatedClassCap_le_sign (W : Finset ℕ) (A : ℕ) [NeZero A] (P : Finset ℕ) (hP : P.Nonempty)
    (hp : (P.min' hP).Coprime A)
    (hs :
      ∀ p ∈ P,
        ∀ h : p.Coprime A,
          classSeedSignMap W A (ZMod.unitOfCoprime p h) =
            classSeedSignMap W A (ZMod.unitOfCoprime (P.min' hP) hp)) :
    generatedClassCap A P ≤ classSignProductCap W A P := by
  let H := classSignSubgroup W A (ZMod.unitOfCoprime (P.min' hP) hp)
  have hU := candidateUnits_subset H (fun q hq hqA ↦ mem_classSignSubgroup_of_eq (hs q hq hqA))
  rw [classSignProductCap_eq W A P hP hp]
  exact max_le_max_left 1 (generatedProductCap_le _ H hU)

/-- Minimize the class product using either the full sign subgroup or the
subgroup generated by its surviving candidates. -/
private theorem leastPassingCarmichael_class_aux {L k : ℕ} (generated : Bool) (W P : Finset ℕ)
    (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L)
    (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1) (hp : ∀ p ∈ P, p.Prime) (hm : ∀ p ∈ P, p % 4 = 3)
    (hW : ∀ b ∈ W, 0 < b) :
    let d := fun p : ℕ ↦ (p - 1).gcd L
    let B := W.biUnion Nat.primeFactors
    let R := P \ B
    let C := R.image (legendreSignature W)
    let Q := fun c ↦ R.filter (fun p ↦ legendreSignature W p = c)
    let A := fun c ↦ (Q c).lcm d / (Q c).gcd d
    let e := fun c ↦ k * (Q c).lcm d + 1
    let F := fun c ↦ insert (e c) (A c).primeFactors
    let K := fun c ↦
      match generated with
      | false => classSignProductCap W (A c) (Q c \ F c)
      | true => generatedClassCap (A c) (Q c \ F c)
    let D := C.filter (fun c ↦ K c ≤ (Q c \ F c).card)
    D.Nonempty →
      ∃ c ∈ D,
        ∃ V ⊆ Q c \ F c,
          V.card = K c ∧
            leastPassingCarmichael W hW ≤ ∏ p ∈ V, p ∧
            ∀ j ∈ D, ∀ U ⊆ Q j \ F j, U.card = K j → (∏ p ∈ V, p) ≤ ∏ p ∈ U, p := by
  classical
  intro d B R C Q A e F K D hD
  have hd (p : ℕ) (_ : p ∈ P) : d p ∣ L := Nat.gcd_dvd_right _ _
  have hlabel (p : ℕ) (hpP : p ∈ P) : p = d p * k + 1 := by
    obtain ⟨j, hj, hpj⟩ := hform p hpP
    have hcanon : d p = j := by
      change (p - 1).gcd L = j
      rw [hpj, Nat.add_sub_cancel, mul_comm j k]
      exact Nat.gcd_mul_of_coprime_of_dvd hkL hj
    exact hcanon ▸ hpj
  let select (i : D) := smallestCandidates (Q i.val \ F i.val) (Finset.mem_filter.mp i.prop).2
  obtain ⟨⟨j, hj⟩, _, hmin⟩ :=
    Finset.exists_min_image D.attach (fun i ↦ ∏ p ∈ select i, p) hD.attach
  let V₀ := select ⟨j, hj⟩
  have hV : V₀ ⊆ Q j \ F j := by
    intro p hpV
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hpV
    exact Finset.orderEmbOfCardLe_mem _ _ t
  have hcard : V₀.card = K j := by
    simp only [V₀, select, smallestCandidates, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine
    ⟨j, hj, V₀, hV, hcard, ?_, fun i hi V hV hkV ↦
      (hmin ⟨i, hi⟩ (Finset.mem_attach _ _)).trans (smallestCandidates_min_prod _ _ V hV hkV)⟩
  have hjC := (Finset.mem_filter.mp hj).1
  obtain ⟨p₀, hp₀, hp₀j⟩ := Finset.mem_image.mp hjC
  have hQ : (Q j).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀j⟩⟩
  have hQR : Q j ⊆ R := Finset.filter_subset _ _
  have hQP := hQR.trans Finset.sdiff_subset
  have hVQ : V₀ ⊆ Q j := hV.trans Finset.sdiff_subset
  have hVP := hVQ.trans hQP
  obtain ⟨_, _, _, hsqA, _, hcopA, he, hformA, _⟩ :=
    normalize_progression_divisors d hQ hsq hk hkL (fun p h ↦ hd p (hQP h))
      (fun p h ↦ hlabel p (hQP h))
  let _ : NeZero (A j) := ⟨hsqA.ne_zero⟩
  let P' := Q j \ F j
  have hkeep (p : ℕ) (h : p ∈ P') : p ∉ F j := (Finset.mem_sdiff.mp h).2
  have hP'Q : P' ⊆ Q j := Finset.sdiff_subset
  have hcop (p : ℕ) (h : p ∈ P') : p.Coprime (A j) := by
    apply (hp p (hQP (hP'Q h))).coprime_iff_not_dvd.mpr
    intro hdiv
    exact
      hkeep p h
        (Finset.mem_insert_of_mem
          (Nat.mem_primeFactors.mpr ⟨hp p (hQP (hP'Q h)), hdiv, hsqA.ne_zero⟩))
  have ha (p : ℕ) (h : p ∈ P') (b : ℕ) (hb : b ∈ W) : ¬p ∣ b := by
    intro hdiv
    have hB : p ∈ B :=
      Finset.mem_biUnion.mpr
        ⟨b, hb, Nat.mem_primeFactors.mpr ⟨hp p (hQP (hP'Q h)), hdiv, (hW b hb).ne'⟩⟩
    exact (Finset.mem_sdiff.mp (hQR (hP'Q h))).2 hB
  have hK : 0 < K j := by
    cases generated
    · exact classSignProductCap_pos W (A j) P'
    · exact zero_lt_one.trans_le (le_max_left _ _)
  have hP' : P'.Nonempty := Finset.card_pos.mp (hK.trans_le ((Finset.mem_filter.mp hj).2))
  let p := P'.min' hP'
  have hpP : p ∈ P' := Finset.min'_mem _ _
  let S := (A j).primeFactors.erase 2
  have hS : S ⊆ (A j).primeFactors := Finset.erase_subset _ _
  have hodd (q : ℕ) (hq : q ∈ S) : q ≠ 2 := (Finset.mem_erase.mp hq).1
  let Hsign := classSignSubgroup W (A j) (ZMod.unitOfCoprime p (hcop p hpP))
  let Vgen := candidateUnits (A j) P'
  let Hgen := Subgroup.closure (↑Vgen : Set (ZMod (A j))ˣ)
  let H :=
    match generated with
    | false => Hsign
    | true => Hgen
  have hcap : subgroupProductCap (Monoid.exponent H) (Nat.card H) ≤ V₀.card := by
    rw [hcard]
    cases generated
    · exact subgroupProductCap_le_classSign W (A j) P' hP' (hcop p hpP)
    · change subgroupProductCap (Monoid.exponent Hgen) (Nat.card Hgen) ≤ generatedClassCap (A j) P'
      rw [show Monoid.exponent Hgen = Vgen.lcm orderOf from exponent_closure_eq_lcm Vgen]
      exact le_max_right _ _
  have hsign (q : ℕ) (hq : q ∈ V₀) (r : ℕ) (hr : r ∈ V₀) (b : ℕ) (hb : b ∈ W) (hq' : q.Prime)
    (hr' : r.Prime) : @legendreSym q ⟨hq'⟩ (b : ℤ) = @legendreSym r ⟨hr'⟩ (b : ℤ) :=
    symbol_eq_of_signature hq' hr'
      ((Finset.mem_filter.mp (hVQ hq)).2.trans ((Finset.mem_filter.mp (hVQ hr)).2.symm)) hb
      (ha q (hV hq) b hb) (ha r (hV hr) b hb)
  have hmem (q : ℕ) (hq : q ∈ V₀) (h : q.Coprime (A j)) : ZMod.unitOfCoprime q h ∈ H := by
    cases generated
    · have heq :=
        seedBasis_eq_of_signature W S hS hodd (hp q (hVP hq)) (hp p (hQP (hP'Q hpP))) h (hcop p hpP)
          (hm q (hVP hq)) (hm p (hQP (hP'Q hpP))) (ha q (hV hq)) (ha p hpP)
          (fun b hb ↦
            symbol_eq_of_signature (hp q (hVP hq)) (hp p (hQP (hP'Q hpP)))
              ((Finset.mem_filter.mp (hVQ hq)).2.trans ((Finset.mem_filter.mp (hP'Q hpP)).2.symm))
              hb (ha q (hV hq) b hb) (ha p hpP b hb))
      change
        classSeedSignMap W (A j) (ZMod.unitOfCoprime q h) =
          classSeedSignMap W (A j) (ZMod.unitOfCoprime p (hcop p hpP)) at heq
      exact mem_classSignSubgroup_of_eq heq
    · exact Subgroup.subset_closure (mem_candidateUnits (hV hq) h)
  have hseed :=
    carmichael_subset_of_subgroup H Monoid.ExponentExists.of_finite.exponent_pos
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card) Monoid.pow_exponent_eq_one le_rfl W
      V₀ (k * (Q j).gcd d) hcopA (fun q hq ↦ hcop q (hV hq)) hmem
      (fun q hq ↦ ⟨d q / (Q j).gcd d, hformA q (hVQ hq)⟩) (fun q hq ↦ hp q (hVP hq))
      (fun q hq ↦ hm q (hVP hq)) hW (fun q hq ↦ ha q (hV hq)) hsign
  change k * (Q j).gcd d * A j + 1 = e j at he
  have heV : e j ∉ V₀ := fun h ↦ hkeep _ (hV h) (Finset.mem_insert_self _ _)
  rw [he, Finset.erase_eq_of_notMem heV] at hseed
  obtain ⟨U, hU, _, _, hcar, hpass⟩ := hseed hcap
  exact
    ((isLeast_passingCarmichael W hW).2 ⟨hcar, hpass⟩).trans
      (Finset.prod_le_prod_of_subset_of_one_le hU (fun p h _ ↦ (hp p (hVP h)).pos))

/-- If the finite search finds a feasible signature class, the least passing
Carmichael number is bounded by the smallest cap-sized product over all such classes.
Normalize each class after removing base divisors, and exclude the new exceptional
prime and the normalized modulus factors before testing feasibility. -/
theorem leastPassingCarmichael_of_feasible_CRT {L k : ℕ} (W P : Finset ℕ) (hsq : Squarefree L)
    (hk : 0 < k) (hkL : k.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hp : ∀ p ∈ P, p.Prime) (hm : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) :
    let d := fun p : ℕ ↦ (p - 1).gcd L
    let B := W.biUnion Nat.primeFactors
    let R := P \ B
    let C := R.image (legendreSignature W)
    let Q := fun c ↦ R.filter (fun p ↦ legendreSignature W p = c)
    let A := fun c ↦ (Q c).lcm d / (Q c).gcd d
    let e := fun c ↦ k * (Q c).lcm d + 1
    let F := fun c ↦ insert (e c) (A c).primeFactors
    let K := fun c ↦ classSignProductCap W (A c) (Q c \ F c)
    let D := C.filter (fun c ↦ K c ≤ (Q c \ F c).card)
    D.Nonempty →
      ∃ c ∈ D,
        ∃ V ⊆ Q c \ F c,
          V.card = K c ∧
            leastPassingCarmichael W hW ≤ ∏ p ∈ V, p ∧
            ∀ j ∈ D, ∀ U ⊆ Q j \ F j, U.card = K j → (∏ p ∈ V, p) ≤ ∏ p ∈ U, p :=
  leastPassingCarmichael_class_aux false W P hsq hk hkL hform hp hm hW

/-- Bound the least passing Carmichael number using the minimum product across
classes whose surviving candidates generate a group with an affordable threshold. -/
theorem leastPassingCarmichael_of_generated_CRT {L k : ℕ} (W P : Finset ℕ) (hsq : Squarefree L)
    (hk : 0 < k) (hkL : k.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hp : ∀ p ∈ P, p.Prime) (hm : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) :
    let d := fun p : ℕ ↦ (p - 1).gcd L
    let B := W.biUnion Nat.primeFactors
    let R := P \ B
    let C := R.image (legendreSignature W)
    let Q := fun c ↦ R.filter (fun p ↦ legendreSignature W p = c)
    let A := fun c ↦ (Q c).lcm d / (Q c).gcd d
    let e := fun c ↦ k * (Q c).lcm d + 1
    let F := fun c ↦ insert (e c) (A c).primeFactors
    let K := fun c ↦ generatedClassCap (A c) (Q c \ F c)
    let D := C.filter (fun c ↦ K c ≤ (Q c \ F c).card)
    D.Nonempty →
      ∃ c ∈ D,
        ∃ V ⊆ Q c \ F c,
          V.card = K c ∧
            leastPassingCarmichael W hW ≤ ∏ p ∈ V, p ∧
            ∀ j ∈ D, ∀ U ⊆ Q j \ F j, U.card = K j → (∏ p ∈ V, p) ≤ ∏ p ∈ U, p :=
  leastPassingCarmichael_class_aux true W P hsq hk hkL hform hp hm hW

/-- Remove base divisors before partitioning by signature, then normalize each realized
class with the canonical label `(p - 1).gcd L`. The count charges each base divisor once.
The threshold uses the exact subgroup for the realized signs at the odd factors.
The least passing Carmichael number is bounded by the smallest cap-sized product. -/
theorem leastPassingCarmichael_le_class_CRT {L k : ℕ} (W P : Finset ℕ) (hsq : Squarefree L)
    (hk : 0 < k) (hkL : k.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hp : ∀ p ∈ P, p.Prime) (hm : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) :
    let d := fun p : ℕ ↦ (p - 1).gcd L
    let B := W.biUnion Nat.primeFactors
    let R := P \ B
    let C := R.image (legendreSignature W)
    let Q := fun c ↦ R.filter (fun p ↦ legendreSignature W p = c)
    let A := fun c ↦ (Q c).lcm d / (Q c).gcd d
    let e := fun c ↦ k * (Q c).lcm d + 1
    let F := fun c ↦ insert (e c) (A c).primeFactors
    let K := fun c ↦ classSignProductCap W (A c) (Q c \ F c)
    (P ∩ B).card + (∑ c ∈ C, (K c - 1 + (Q c ∩ F c).card)) < P.card →
      let D := C.filter (fun c ↦ K c ≤ (Q c \ F c).card)
      ∃ c ∈ D,
        ∃ V ⊆ Q c \ F c,
          V.card = K c ∧
            leastPassingCarmichael W hW ≤ ∏ p ∈ V, p ∧
            ∀ j ∈ D, ∀ U ⊆ Q j \ F j, U.card = K j → (∏ p ∈ V, p) ≤ ∏ p ∈ U, p := by
  classical
  intro d B R C Q A e F K hcount D
  have hcountR : (∑ c ∈ C, (K c - 1 + (Q c ∩ F c).card)) < R.card := by
    rw [← Finset.card_sdiff_add_card_inter P B, Nat.add_comm R.card] at hcount
    exact Nat.lt_of_add_lt_add_left hcount
  have hlabels : ∀ p ∈ R, legendreSignature W p ∈ C := fun p hpR ↦ Finset.mem_image_of_mem _ hpR
  obtain ⟨c, hc, hsize⟩ :=
    exists_feasible_signature_class R C (legendreSignature W) K F hlabels hcountR
  exact
    leastPassingCarmichael_of_feasible_CRT W P hsq hk hkL hform hp hm hW
      ⟨c, Finset.mem_filter.mpr ⟨hc, hsize⟩⟩

/-- Bound the least passing Carmichael number using a normalized candidate family.
After dividing out the common label gcd, the CRT cap uses the intersection rank
between the base square classes and the surviving odd seed factors. -/
theorem leastPassingCarmichael_le_seed_basis {Y L k : ℕ} (W P S : Finset ℕ) (d : ℕ → ℕ)
    (hP : P.Nonempty) (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hd : ∀ p ∈ P, d p ∣ L)
    (hform : ∀ p ∈ P, p = d p * k + 1) (hcop : ∀ p ∈ P, p.Coprime L) (hp : ∀ p ∈ P, p.Prime)
    (hY : ∀ p ∈ P, p ≤ Y) (hm : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (ha : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let M := P.lcm d
    let A := M / P.gcd d
    let Q := P.erase (k * M + 1)
    let K := crtSignatureCap A (Module.finrank (ZMod 2) (seedClassIntersection W S))
    S ⊆ A.primeFactors →
      (∀ r ∈ S, r ≠ 2) →
      legendreSignatureCount W Q * (K - 1) < Q.card →
      ∃ U ⊆ Q, U.card ≤ K ∧ leastPassingCarmichael W hW ≤ ∏ p ∈ U, p ∧ (∏ p ∈ U, p) ≤ Y ^ K := by
  intro M A Q K hS hodd hsize
  obtain ⟨_, _, _, hsqA, hAL, hcopA, he, hlabels, _⟩ :=
    normalize_progression_divisors d hP hsq hk hkL hd hform
  let _ : NeZero A := ⟨hsqA.ne_zero⟩
  have h :=
    carmichael_subset_of_seed_supply (L := A) W P S hS hodd (k * P.gcd d) hcopA
      (fun p h ↦ (hcop p h).coprime_dvd_right hAL) (fun p h ↦ ⟨d p / P.gcd d, hlabels p h⟩) hp hm hW
      ha
  dsimp only at h
  change k * P.gcd d * A + 1 = k * M + 1 at he
  rw [he] at h
  obtain ⟨U, hU, _, hcap, hc, hpass⟩ := h hsize
  have hY₁ : 1 ≤ Y := by
    obtain ⟨p, hpP⟩ := hP
    exact (hp p hpP).pos.trans_le (hY p hpP)
  have hprod : ∏ p ∈ U, p ≤ ∏ _p ∈ U, Y :=
    Finset.prod_le_prod (fun p hpU ↦ hY p (Finset.mem_of_mem_erase (hU hpU)))
  rw [Finset.prod_const] at hprod
  exact
    ⟨U, hU, hcap, (isLeast_passingCarmichael W hW).2 ⟨hc, hpass⟩,
      hprod.trans (Nat.pow_le_pow_right hY₁ hcap)⟩

/-- Certified rank bounds suffice for the finite witness test. An upper bound
on the base rank bounds the number of classes, and a lower bound on the
seed intersection rank bounds the cap of each class. -/
theorem leastPassingCarmichael_le_rank_bounds {Y L k : ℕ} (W P S : Finset ℕ) (d : ℕ → ℕ)
    (hP : P.Nonempty) (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hd : ∀ p ∈ P, d p ∣ L)
    (hform : ∀ p ∈ P, p = d p * k + 1) (hcop : ∀ p ∈ P, p.Coprime L) (hp : ∀ p ∈ P, p.Prime)
    (hY : ∀ p ∈ P, p ≤ Y) (hm : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (ha : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) {r h : ℕ} (hr : squareClassRank W ≤ r)
    (hh : h ≤ Module.finrank (ZMod 2) (seedClassIntersection W S)) :
    let M := P.lcm d
    let A := M / P.gcd d
    let Q := P.erase (k * M + 1)
    let K := crtSignatureCap A h
    S ⊆ A.primeFactors →
      (∀ p ∈ S, p ≠ 2) → 2 ^ r * (K - 1) < Q.card → leastPassingCarmichael W hW ≤ Y ^ K := by
  intro M A Q K hS hodd hsize
  have hQP : Q ⊆ P := Finset.erase_subset _ _
  have hclasses :=
    signatureCount_le_squareRank hW (fun p hpQ ↦ hp p (hQP hpQ)) (fun p hpQ ↦ ha p (hQP hpQ))
  have hclasses' : legendreSignatureCount W Q ≤ 2 ^ r :=
    hclasses.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have hcap : crtSignatureCap A (Module.finrank (ZMod 2) (seedClassIntersection W S)) ≤ K :=
    crtSignatureCap_antitone A hh
  have hcount := (Nat.mul_le_mul hclasses' (Nat.sub_le_sub_right hcap 1)).trans_lt hsize
  obtain ⟨U, _, _, hmin, hbound⟩ :=
    leastPassingCarmichael_le_seed_basis W P S d hP hsq hk hkL hd hform hcop hp hY hm hW ha hS hodd
      hcount
  obtain ⟨p, hpP⟩ := hP
  exact hmin.trans (hbound.trans (Nat.pow_le_pow_right ((hp p hpP).pos.trans_le (hY p hpP)) hcap))

/-- The first-stage smooth primorial theta estimate at the stated rational parameters
implies coefficient 2.25088 for the least Carmichael number passing every base in W. -/
theorem leastPassingCarmichael_le_225088 (D : ℕ) :
    let r : ℝ := 358709 / 1000000
    let θ : ℝ := 433333 / 1000000
    let ρ := r / θ + 1 / 10000000
    (∀ᶠ z : ℕ in Filter.atTop, AnalyticNumberTheory.AGP.SmoothPrimorialTheta ρ θ D z) →
      ∃ C > Real.exp (Real.exp 1),
        ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
          (leastPassingCarmichael W hW : ℝ) ≤
            Real.exp
              ((structuralHeight C W) ^
                ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro r θ ρ hs
  obtain ⟨hent, hcoef⟩ := AnalyticNumberTheory.AGP.smooth_seed_margins_225088
  have hc : (0 : ℝ) < 6526717 / 10000000 := by norm_num only
  have hgood :=
    AnalyticNumberTheory.AGP.good_divisors_of_smooth_theta (by norm_num only [r] : 0 < r)
      (by norm_num only [r] : r < 1) hc hent (by norm_num only [θ] : 0 < θ)
      (by norm_num only : (0 : ℝ) < 1 / 10000000) hs
  obtain ⟨C, hC, hw⟩ :=
    uniform_witness_of_good_theta hc (by norm_num only [ρ, r, θ] : 0 < ρ)
      (by norm_num only [θ] : θ < 1) hcoef hgood
  exact ⟨C, hC, fun W hW => (leastPassingCarmichael_le_iff W hW _).mpr (hw W hW)⟩

/-- Coefficient 2.25088 for the least passing Carmichael number follows from the
smooth lower-strip and log-free upper-strip estimates on large primorial divisors.
Their constants are uniform in the scale, modulus and height. -/
theorem leastPassingCarmichael_225088_of_strips :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ θ →
                  AnalyticNumberTheory.AGP.SmoothLowerRectangle C₁ q ∧
                    AnalyticNumberTheory.AGP.SmoothUpperRectangle C₂ q) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hθ⟩ :=
    AnalyticNumberTheory.AGP.smooth_theta_of_strip_counts (by norm_num only [ρ, θ] : 0 < ρ)
  refine ⟨c, hc, ?_⟩
  intro C₁ C₂ hC hs
  obtain ⟨D, hD⟩ := hθ C₁ C₂ hC hs
  exact leastPassingCarmichael_le_225088 D hD

/-- Coefficient 2.25088 follows from lower and upper strip counts only through
the ceiling of the smooth-stage cutoff plus two. -/
theorem leastPassingCarmichael_225088_bounded :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              let H := ⌈X⌉₊ + 2
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ θ →
                  AnalyticNumberTheory.AGP.SmoothLowerRectangleUpTo C₁ H q ∧
                    AnalyticNumberTheory.AGP.SmoothUpperRectangleUpTo C₂ H q) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hθ⟩ :=
    AnalyticNumberTheory.AGP.smooth_theta_of_bounded_strips (by norm_num only [ρ, θ] : 0 < ρ)
  refine ⟨c, hc, ?_⟩
  intro C₁ C₂ hC hs
  obtain ⟨D, hD⟩ := hθ C₁ C₂ hC hs
  exact leastPassingCarmichael_le_225088 D hD

/-- At coefficient 2.25088, the lower-strip density input can omit the proved power-height
packet through real part 0.57. The remaining lower strip and the upper strip suffice. -/
theorem leastPassingCarmichael_225088_remainder :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              let H := ⌈X⌉₊ + 2
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ θ →
                  AnalyticNumberTheory.AGP.SmoothLowerRemainderUpTo C₁ H q ∧
                    AnalyticNumberTheory.AGP.SmoothUpperRectangleUpTo C₂ H q) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hbound⟩ := leastPassingCarmichael_225088_bounded
  obtain ⟨K, hk, hK⟩ := AnalyticNumberTheory.AGP.smooth_lower_of_remainder
  refine ⟨c, hc, fun C₁ C₂ hC hrem ↦ hbound (C₁ + K) C₂ (add_nonneg hC hk.le) ?_⟩
  filter_upwards [hrem] with z hz
  intro X H q hq hd hqX
  have hpos : 0 < q := Nat.cast_pos.mp ((Real.rpow_nonneg (Real.exp_pos _).le c).trans_lt hq)
  exact ⟨hK hpos (hz q hq hd hqX).1, (hz q hq hd hqX).2⟩

/-- The coefficient 2.25088 bound uses the remaining lower-strip density and the upper-strip
density. The proved rectangles include all divisors at sufficiently low common heights. -/
theorem leastPassingCarmichael_225088_density :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              let H := ⌈X⌉₊ + 2
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ θ →
                  AnalyticNumberTheory.AGP.SmoothLowerDensityInput C₁ H q ∧
                    AnalyticNumberTheory.AGP.SmoothUpperRectangleUpTo C₂ H q) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hbound⟩ := leastPassingCarmichael_225088_bounded
  obtain ⟨K, hk, hK⟩ := AnalyticNumberTheory.AGP.eventually_smooth_lower_of_remaining
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hK
  have hρ : 0 < ρ := by norm_num only [ρ, θ]
  have hX := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ)
  have hcut := ((tendsto_rpow_atTop hc).comp hX).eventually_ge_atTop (Q : ℝ)
  refine ⟨c, hc, fun C₁ C₂ hC hinput ↦ hbound (C₁ + K) C₂ (add_nonneg hC hk.le) ?_⟩
  filter_upwards [hinput, hcut] with z hz hcutz
  intro X H q hq hd hqX
  have hqQ : Q ≤ q := Nat.cast_le.mp (hcutz.trans hq.le)
  obtain ⟨hl, hu⟩ := hz q hq hd hqX
  exact ⟨hQ q hqQ hC hl, hu⟩

/-- At coefficient 2.25088, unconditional family density supplies a fixed
logarithmic band and a small conductor-height rectangle in the upper strip. -/
theorem leastPassingCarmichael_225088_beyond (M : ℝ) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              let H := ⌈X⌉₊ + 2
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ θ →
                  AnalyticNumberTheory.AGP.SmoothLowerDensityInput C₁ H q ∧
                    AnalyticNumberTheory.AGP.SmoothUpperDensityBeyond M C₂ H q) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hmain⟩ := leastPassingCarmichael_225088_density
  obtain ⟨K, _, hK⟩ := AnalyticNumberTheory.AGP.smooth_upper_of_beyond M
  refine ⟨c, hc, fun C₁ C₂ hC hinput ↦ hmain C₁ (max C₂ K + K) hC ?_⟩
  filter_upwards [hinput] with z hz
  intro X H q hq hd hqX
  have hpos : 0 < q := Nat.cast_pos.mp ((Real.rpow_nonneg (Real.exp_pos _).le c).trans_lt hq)
  obtain ⟨hl, hu⟩ := hz q hq hd hqX
  exact ⟨hl, hK hpos hu⟩

/-- At coefficient 2.25088 both density inputs omit their small
conductor-height rectangles, with cutoffs set by the respective slopes. -/
theorem leastPassingCarmichael_225088_remainders (M : ℝ) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              let H := ⌈X⌉₊ + 2
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ θ →
                  AnalyticNumberTheory.AGP.SmoothLowerDensityBeyond C₁ H q ∧
                    AnalyticNumberTheory.AGP.SmoothUpperDensityBeyond M C₂ H q) →
            ∃ C > Real.exp (Real.exp 1),
              ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
                (leastPassingCarmichael W hW : ℝ) ≤
                  Real.exp
                    ((structuralHeight C W) ^
                      ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hmain⟩ := leastPassingCarmichael_225088_beyond M
  obtain ⟨K, hK, hcomplete⟩ := AnalyticNumberTheory.AGP.smooth_lower_input_of_beyond
  refine ⟨c, hc, fun C₁ C₂ hC hinput ↦ hmain (C₁ + K) C₂ (add_nonneg hC hK.le) ?_⟩
  filter_upwards [hinput] with z hz
  intro X H q hq hd hqX
  have hpos : 0 < q := Nat.cast_pos.mp ((Real.rpow_nonneg (Real.exp_pos _).le c).trans_lt hq)
  obtain ⟨hl, hu⟩ := hz q hq hd hqX
  exact ⟨hcomplete hpos hl, hu⟩

end PseudoPrime.PrimeTest.MillerRabin.AGP
