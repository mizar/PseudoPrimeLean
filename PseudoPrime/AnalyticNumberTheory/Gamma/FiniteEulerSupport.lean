/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaFiniteEulerSupport
public import PseudoPrime.AnalyticNumberTheory.Gamma.FiniteEulerRowBlocks

/-! # Arithmetic support certificates for finite Gamma Euler upper bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- The rational Mangoldt-weight upper allowance for a numerical
row. Multiply the logarithm upper endpoint by the signed Euler upper
endpoint; the existing row checks establish product bound soundness. -/
def rowUpper (r : Analysis.GammaFiniteEulerRow) : ℚ :=
  r.logUpper * gammaFiniteEulerUpper r.ratios

/-- A prime numerical row with a successful check has its actual
Mangoldt Euler weight below its rational upper allowance. Reuse the
proved power and logarithm checks and the positive lower Euler endpoint. -/
theorem weight_le_rowUpper (r : Analysis.GammaFiniteEulerRow) (hp : r.prime.Prime)
    (hc : rowCheck r = true) : gammaResolventMangoldtWeight r.index ≤ (rowUpper r : ℝ) := by
  have hh :
    (gammaFiniteEulerRatioCheck r.index r.ratios &&
        Analysis.rationalLogIntervalCheck r.prime r.logScale r.logTerms r.logLower r.logUpper) &&
      decide (0 ≤ gammaFiniteEulerLower r.ratios) = true :=
    hc
  obtain ⟨hb, hlo⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hpow, hlog⟩ := Bool.and_eq_true_iff.mp hb
  exact (gamma_prime_power_row_check_bounds hp hpow hlog (of_decide_eq_true hlo)).2

/-- A certified numerical row list whose indices equal the whole
prime-power support gives an upper bound for the full actual Euler block.
Remove zero Mangoldt inputs, reindex distinct numerical rows, and sum
their already certified signed upper bounds. -/
theorem gamma_finite_row_block_upper (rows : List Analysis.GammaFiniteEulerRow) (lo hi : ℕ)
    (hp : rows.Forall (fun r ↦ r.prime.Prime)) (hc : rows.Forall (fun r ↦ rowCheck r = true))
    (hn : (rows.map Analysis.GammaFiniteEulerRow.index).Nodup)
    (hcover :
      (Finset.Ioc lo hi).filter IsPrimePow =
        (rows.map Analysis.GammaFiniteEulerRow.index).toFinset) :
    (∑ m ∈ Finset.Ioc lo hi, gammaResolventMangoldtWeight m) ≤
      (((rows.map rowUpper).sum : ℚ) : ℝ) := by
  have he :
    (∑ m ∈ (Finset.Ioc lo hi).filter IsPrimePow, gammaResolventMangoldtWeight m) =
      ∑ m ∈ Finset.Ioc lo hi, gammaResolventMangoldtWeight m := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hn
    have hpow : ¬IsPrimePow m := fun h ↦ hn (Finset.mem_filter.mpr ⟨hm, h⟩)
    rw [gammaResolventMangoldtWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow, zero_mul]
  rw [← he, hcover, List.sum_toFinset gammaResolventMangoldtWeight hn, List.map_map]
  have hu :=
    List.sum_le_sum
      (fun (r : Analysis.GammaFiniteEulerRow) hr ↦
        weight_le_rowUpper r (List.forall_iff_forall_mem.mp hp r hr)
          (List.forall_iff_forall_mem.mp hc r hr))
  norm_num only [Rat.cast_list_sum, List.map_map, Function.comp_def]
  exact hu

end PseudoPrime.AnalyticNumberTheory.Gamma
