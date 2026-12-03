/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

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
                              (((AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.occurrenceLedger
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
