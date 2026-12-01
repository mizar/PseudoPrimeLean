/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ExplicitNarrowTheta

public import PseudoPrime.PrimeTest.MillerRabin.AGP.BoundedWitnessConstruction
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialProgressionCountData
public import PseudoPrime.AnalyticNumberTheory.AGP.NarrowThetaFromFourPsi

/-! # Upper bounds for AGP witnesses passing an initial segment of bases -/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- At a prescribed primorial scale satisfying the finite seed inequalities,
the narrow theta estimate yields a Carmichael number in the seed-dependent
interval. Counting only prime-base signatures gives the factor `2 ^ π(B)`
in the seed box inequality. -/
theorem bounded_initial_bases_at_primorial {B C J D X₀ u X T : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hJ : 1 ≤ J) (hu : 10 ≤ u)
    (hD : D < Nat.primeCounting (2 ^ u))
    (hX : X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J)
    (hX₀ : X₀ ≤ X) (hHuge : 18000000 ^ 2 ≤ X) (hC : max B C ≤ X ^ 5)
    (hSeed :
      (T : ℝ) <
        PseudoPrime.AnalyticNumberTheory.AGP.reliableProp15Coefficient c₀ 1 (X ^ 5) *
          ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ))
    (hCube : T + 1 ≤ (2 ^ u) ^ 3) (hTail : 2 * Nat.primeCounting (256 * (T + 1)) ≤ T + 1)
    (hBox :
      10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
          ((2 : ℝ) ^ Nat.primeCounting B * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
              Real.log ((X ^ 5 : ℕ) : ℝ) +
            ((X ^ 5 : ℕ) : ℝ)) <
        c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2))
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
          ∃ E : Finset ℕ,
            E.card ≤ D ∧
              (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
              ∀ m d a : ℕ,
                (m = 1 ∨ m = 4) →
                  0 < d →
                  d.Coprime m →
                  1 < d * m →
                  (d * m) ^ J ≤ Z →
                  a.Coprime (d * m) →
                  (∀ e ∈ E, ¬e ∣ d * m) →
                  ((d * Z ^ 3 : ℕ) : ℝ) / (2 * (Nat.totient (d * m) : ℝ)) ≤
                    PseudoPrime.AnalyticNumberTheory.AGP.thetaInProgressionReal
                      ((d * Z ^ 3 : ℕ) : ℝ) (d * m) a) :
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 * J *
              (Nat.floor (((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ)) +
                1)) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hsup : (Nat.primesLE B).sup id ≤ B := Finset.sup_le fun _ hp => Nat.le_of_mem_primesLE hp
  have hCW : max (max B C) ((Nat.primesLE B).sup id) ≤ X ^ 5 :=
    max_le hC (hsup.trans ((le_max_left B C).trans hC))
  obtain ⟨Y, aux, hY, hAux, hqY, hX₀Y, hdiv, hL, hLambda, hYeq⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.full_divisor_data_at hc₀ hJ (R := 256) (by decide)
      (Nat.primesLE B) (max B C) D X₀ u X T hfactor hu hX hD hX₀ hHuge hCW hSeed
      (by simpa only [Nat.primesLE_card_eq_primeCounting] using hBox) hCube hTail hSupply
  obtain ⟨data, hdataL, hdataX, _⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.countData_at_primorial_scale aux hfactor hY hAux hqY hX₀Y
      hdiv hSupply
  have hq : 0 < X ^ 5 := Nat.pow_pos ((by decide : 0 < 18000000 ^ 2).trans_le hHuge)
  have hx : data.x ≤ (4 * X ^ 5 * data.L) ^ (5 * J) := by
    rw [hdataX, hYeq, hdataL, ← pow_mul, Nat.mul_comm J 5]
  exact bounded_initial_bases_of_seed data hq (hdataL ▸ hL) (hdataL ▸ hLambda) hx

/-- A narrow theta supply and a seed coefficient with the exceptional-loss margin give
a numerical upper bound for a Carmichael number above `C` passing every base up to
`B`. Choose the explicit P2 starting exponent with the signature count `π(B)` and
use its floor-defined seed size in the finite construction. -/
theorem bounded_initial_bases_of_theta {B C J D X₀ : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hJ : 1 ≤ J)
    (hSupply : AnalyticNumberTheory.AGP.NarrowThetaSupply J D X₀) :
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart c₀ J 256 (by decide) (Nat.primesLE B) (max B C) D
        X₀
    let X := ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J
    let T := ⌊c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2)⌋₊
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 * J *
              (Nat.floor (((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ)) +
                1)) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨X, T, rfl, hu, rfl, hX₀, hHuge, hCW, hBox, hCube, hTail, hD, hSeed⟩ :=
    AnalyticNumberTheory.AGP.primorial_seed_scale_at hc₀ hJ (by decide : 60 ≤ 256) (Nat.primesLE B)
      (max B C) D X₀ hfactor le_rfl
  exact
    bounded_initial_bases_at_primorial hc₀ hfactor hJ hu hD rfl hX₀ hHuge
      ((le_max_left _ _).trans hCW) hSeed hCube hTail
      (by simpa only [Nat.primesLE_card_eq_primeCounting] using hBox) hSupply

/-- Two explicit odd-class psi bounds modulo four suffice for a numerical
Carmichael witness bound for every pair of base and lower cutoffs. The fixed
density, half-scale and seed constants determine the right-hand side. -/
theorem bounded_initial_bases_of_four_psi (B C : ℕ) {Y A₄ : ℝ} (hY : 1 < Y) (hA₄ : 0 ≤ A₄)
    (hψ :
      ∀ y ≥ Y,
        ∀ a : ℕ,
          a = 1 ∨ a = 3 →
            |AnalyticNumberTheory.AGP.psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    let ε := Real.log (5 / 4) / 512
    let A := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityExponent
    let C₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityCoeff
    let B₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let b := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleExponent A B₀ ε
    let σ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let K := AnalyticNumberTheory.DirichletLFunction.localMultiplicityCoeff
    let R :=
      AnalyticNumberTheory.DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2)
        AnalyticNumberTheory.DirichletLFunction.halfRemainderCoeff K K (ε / 3)
    let J := 8 * b
    let D := ⌈C₀ * Real.exp A⌉₊
    let X₀ :=
      AnalyticNumberTheory.AGP.narrowThetaStart b
        (max R (2 * max Y (Real.exp (A₄ / ((ε / 3) / 3))))) ((2 : ℝ) ^ 64)
    let c₀ := (1 / 128 : ℝ) / 2 ^ D
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart c₀ J 256 (by decide) (Nat.primesLE B) (max B C) D
        X₀
    let X := ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J
    let T := ⌊c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2)⌋₊
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 * J *
              (Nat.floor (((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ)) +
                1)) ∧
        Nat.IsCarmichael n ∧
        ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨_, _, _, _, _, hJ, hSupply⟩ :=
    AnalyticNumberTheory.AGP.narrowTheta_of_four_psi_explicit hY hA₄ hψ
  have hp (D : ℕ) : 0 < (2 : ℝ) ^ D := pow_pos (by norm_num only) _
  refine
    bounded_initial_bases_of_theta (div_pos (by norm_num only) (hp _)) ?_
      ((by decide : 1 ≤ 2).trans hJ) hSupply
  rw [div_mul_cancel₀ _ (hp _).ne']

/-- For any base cutoff `B` and lower cutoff `C`, the unconditional
conductor-four estimate gives a Carmichael number above `C` that passes
strong Miller–Rabin at every base through `B`. Its upper bound uses only
the explicit narrow-theta and primorial-seed parameters. -/
theorem bounded_initial_bases_at_four_cutoff (B C : ℕ) :
    let ε := Real.log (5 / 4) / 512
    let A := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityExponent
    let C₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityCoeff
    let B₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let b := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleExponent A B₀ ε
    let σ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let K := AnalyticNumberTheory.DirichletLFunction.localMultiplicityCoeff
    let R :=
      AnalyticNumberTheory.DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2)
        AnalyticNumberTheory.DirichletLFunction.halfRemainderCoeff K K (ε / 3)
    let J := 8 * b
    let D := ⌈C₀ * Real.exp A⌉₊
    let X₀ :=
      AnalyticNumberTheory.AGP.narrowThetaStart b
        (max R (max 4 (AnalyticNumberTheory.AGP.conductorFourCutoff (ε / 3)))) ((2 : ℝ) ^ 64)
    let c₀ := (1 / 128 : ℝ) / 2 ^ D
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart c₀ J 256 (by decide) (Nat.primesLE B) (max B C) D
        X₀
    let X := ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J
    let T := ⌊c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2)⌋₊
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 * J *
              (Nat.floor (((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ)) +
                1)) ∧
        Nat.IsCarmichael n ∧
        ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨hJ, hSupply⟩ := AnalyticNumberTheory.AGP.narrowTheta_at_four_cutoff
  have hp (D : ℕ) : 0 < (2 : ℝ) ^ D := pow_pos (by norm_num only) _
  refine
    bounded_initial_bases_of_theta (div_pos (by norm_num only) (hp _)) ?_
      ((by decide : 1 ≤ 2).trans hJ) hSupply
  rw [div_mul_cancel₀ _ (hp _).ne']

/-- If the progression count cutoff is a fifth power, its admissibility bounds
the progression multiplier by `Y ^ 3`. The witness uses the smaller of this
progression prime ceiling and the count cutoff, with the totient segment length. -/
theorem bounded_initial_bases_at_fifth {B C x₀ Y : ℕ} {c₀ : ℝ}
    (data : AnalyticNumberTheory.AGP.AGPProgressionCountData (Nat.primesLE B) (max B C) c₀ x₀)
    (hY : data.x = Y ^ 5) :
    ∃ n : ℕ,
      C < n ∧
        n ≤ (min data.x (data.L * Y ^ 3 + 1)) ^ totientProductCap data.L ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hpow := data.hProp15Input.2.2.2.2.2
  rw [hY, ← pow_mul, Nat.mul_comm 5 3, pow_mul] at hpow
  have hk := (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp hpow
  have hcap := min_le_min (le_refl data.x) (Nat.add_le_add_right (Nat.mul_le_mul_left data.L hk) 1)
  obtain ⟨n, hC, hn, hcar, hpass⟩ := bounded_initial_bases_min data
  exact ⟨n, hC, hn.trans (Nat.pow_le_pow_left hcap _), hcar, hpass⟩

/-- The primorial construction retains the sharper Carmichael-function bound
from the initial seed, and returns a witness with the exact totient length
and the progression prime ceiling at the full-divisor scale. -/
theorem bounded_primorial_totient {B C J D X₀ u X T : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hJ : 1 ≤ J) (hu : 10 ≤ u)
    (hD : D < Nat.primeCounting (2 ^ u))
    (hX : X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J)
    (hX₀ : X₀ ≤ X) (hHuge : 18000000 ^ 2 ≤ X) (hC : max B C ≤ X ^ 5)
    (hSeed :
      (T : ℝ) <
        PseudoPrime.AnalyticNumberTheory.AGP.reliableProp15Coefficient c₀ 1 (X ^ 5) *
          ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ))
    (hCube : T + 1 ≤ (2 ^ u) ^ 3) (hTail : 2 * Nat.primeCounting (256 * (T + 1)) ≤ T + 1)
    (hBox :
      10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
          ((2 : ℝ) ^ Nat.primeCounting B * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
              Real.log ((X ^ 5 : ℕ) : ℝ) +
            ((X ^ 5 : ℕ) : ℝ)) <
        c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2))
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
          ∃ E : Finset ℕ,
            E.card ≤ D ∧
              (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
              ∀ m d a : ℕ,
                (m = 1 ∨ m = 4) →
                  0 < d →
                  d.Coprime m →
                  1 < d * m →
                  (d * m) ^ J ≤ Z →
                  a.Coprime (d * m) →
                  (∀ e ∈ E, ¬e ∣ d * m) →
                  ((d * Z ^ 3 : ℕ) : ℝ) / (2 * (Nat.totient (d * m) : ℝ)) ≤
                    PseudoPrime.AnalyticNumberTheory.AGP.thetaInProgressionReal
                      ((d * Z ^ 3 : ℕ) : ℝ) (d * m) a) :
    ∃ L n : ℕ,
      L ≤ (X ^ 5) ^ (T + 1) ∧
        ArithmeticFunction.carmichael L ≤
          ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ (3 * J + 1) ∧
        C < n ∧
        n ≤ (L * ((4 * X ^ 5 * L) ^ J) ^ 3 + 1) ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hsup : (Nat.primesLE B).sup id ≤ B := Finset.sup_le fun _ hp => Nat.le_of_mem_primesLE hp
  have hCW : max (max B C) ((Nat.primesLE B).sup id) ≤ X ^ 5 :=
    max_le hC (hsup.trans ((le_max_left B C).trans hC))
  obtain ⟨Y, aux, hY, hAux, hqY, hX₀Y, hdiv, hL, _, hYeq, hLambda, _, _⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.full_divisor_data_with_lambda hc₀ hJ (R := 256) (by decide)
      (Nat.primesLE B) (max B C) D X₀ u X T hfactor hu hX hD hX₀ hHuge hCW hSeed
      (by simpa only [Nat.primesLE_card_eq_primeCounting] using hBox) hCube hTail hSupply
  obtain ⟨data, hdataL, hdataX, _⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.countData_at_primorial_scale aux hfactor hY hAux hqY hX₀Y
      hdiv hSupply
  obtain ⟨n, hCn, hn, hcar, hpass⟩ := bounded_initial_bases_at_fifth data hdataX
  refine ⟨data.L, n, hdataL ▸ hL, hdataL ▸ hLambda, hCn, ?_, hcar, hpass⟩
  have hY' : Y = (4 * X ^ 5 * data.L) ^ J := hdataL ▸ hYeq
  exact hn.trans (Nat.pow_le_pow_left ((min_le_right _ _).trans_eq (by rw [hY'])) _)

/-- Recount the same full-divisor seed at the maximum of the prime-removal
cutoff and the largest required modulus power. The resulting witness uses
this reduced fifth-power scale and the exact totient segment length. -/
theorem bounded_initial_bases_reduced {B C x₀ J D Y₀ q : ℕ} {c₀ : ℝ}
    (aux :
      AnalyticNumberTheory.AGP.AGPProgressionAuxiliaryData (Nat.primesLE B) (max B C) c₀ x₀ 256)
    (hc₀ : 0 ≤ c₀) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hJ : 2 ≤ J) (hOld : aux.x = Y₀ ^ 5)
    (hq : q ≤ aux.q) (hq₀ : aux.q ≤ Y₀) (hsize : 2 ^ 56 ≤ q) (hx₀ : x₀ ≤ q)
    (hC : max (max B C) ((Nat.primesLE B).sup id) ≤ q) (hprime : ∀ r, r ∣ aux.L → r.Prime → r ≤ q)
    (hmod : (4 * aux.L) ^ J ≤ Y₀) (hSupply : AnalyticNumberTheory.AGP.NarrowThetaSupply J D x₀) :
    let Y := max q ((4 * aux.L) ^ J)
    ∃ n : ℕ,
      C < n ∧
        n ≤ (aux.L * Y ^ 3 + 1) ^ totientProductCap aux.L ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let Y := max q ((4 * aux.L) ^ J)
  have hY₀ : Y ≤ Y₀ := max_le (hq.trans hq₀) hmod
  have hqY : q ≤ Y := le_max_left _ _
  have hy : 2 ^ 56 ≤ Y := hsize.trans hqY
  have hypos : 1 < Y := (by decide : 1 < 2 ^ 56).trans_le hy
  have hscale : (4 * aux.L) ^ J ≤ Y := le_max_right _ _
  have hLpos : 0 < aux.L := Nat.zero_lt_two.trans aux.hL
  have h4L : aux.L ≤ 4 * aux.L := Nat.le_mul_of_pos_left _ (by decide)
  have hd : ∀ d, d ∣ aux.L → (4 * d) ^ J ≤ Y := fun d hd =>
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.le_of_dvd hLpos hd)) J).trans hscale
  have hsq : (4 * aux.L) ^ 2 ≤ Y :=
    (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hLpos) hJ).trans hscale
  have hL : aux.L ≤ Y ^ 2 :=
    (h4L.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hsq)).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hcard : aux.L.primeFactors.card ≤ aux.L + 1 := by
    rw [← Finset.card_range (aux.L + 1)]
    apply Finset.card_le_card
    intro r hr
    exact
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_of_dvd hLpos (Nat.dvd_of_mem_primeFactors hr)))
  have hcard' : aux.L.primeFactors.card ≤ 4 * aux.L := hcard.trans (by omega)
  have hpow : aux.L.primeFactors.card ^ 4 ≤ Y ^ 5 := by
    calc
      _ ≤ (4 * aux.L) ^ 4 := Nat.pow_le_pow_left hcard' 4
      _ = ((4 * aux.L) ^ 2) ^ 2 := (pow_mul _ 2 2)
      _ ≤ Y ^ 2 := Nat.pow_le_pow_left hsq 2
      _ ≤ Y ^ 5 := Nat.pow_le_pow_right (Nat.zero_lt_one.trans hypos) (by decide)
  have hXY := hx₀.trans hqY
  obtain ⟨reduced, hLred, hqred, hxred⟩ :=
    AnalyticNumberTheory.AGP.auxiliaryData_reduce_scale aux hc₀ hypos hOld hY₀
      (hXY.trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)) hpow hL hq hC hprime
  obtain ⟨data, hdataL, hdataX, _⟩ :=
    AnalyticNumberTheory.AGP.countData_at_primorial_scale reduced hfactor hy hxred (hqred ▸ hqY) hXY
      (hLred ▸ hd) hSupply
  obtain ⟨n, hnC, hn, hcar, hpass⟩ := bounded_initial_bases_at_fifth data hdataX
  rw [hdataL, hLred] at hn
  exact ⟨n, hnC, hn.trans (Nat.pow_le_pow_left (min_le_right _ _) _), hcar, hpass⟩

/-- Starting with a prescribed primorial seed, choose the prime-removal cutoff
from its factor bound and recount at the reduced second-stage scale. The
witness exponent is the exact totient segment length. -/
theorem bounded_primorial_reduced {B C J D X₀ u X T : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hJ : 2 ≤ J) (hu : 10 ≤ u)
    (hD : D < Nat.primeCounting (2 ^ u))
    (hX : X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J)
    (hX₀ : X₀ ≤ X) (hHuge : 18000000 ^ 2 ≤ X) (hC : max B C ≤ X ^ 5)
    (hSeed :
      (T : ℝ) <
        PseudoPrime.AnalyticNumberTheory.AGP.reliableProp15Coefficient c₀ 1 (X ^ 5) *
          ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ))
    (hCube : T + 1 ≤ (2 ^ u) ^ 3) (hTail : 2 * Nat.primeCounting (256 * (T + 1)) ≤ T + 1)
    (hBox :
      10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
          ((2 : ℝ) ^ Nat.primeCounting B * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
              Real.log ((X ^ 5 : ℕ) : ℝ) +
            ((X ^ 5 : ℕ) : ℝ)) <
        c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2))
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
          ∃ E : Finset ℕ,
            E.card ≤ D ∧
              (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
              ∀ m d a : ℕ,
                (m = 1 ∨ m = 4) →
                  0 < d →
                  d.Coprime m →
                  1 < d * m →
                  (d * m) ^ J ≤ Z →
                  a.Coprime (d * m) →
                  (∀ e ∈ E, ¬e ∣ d * m) →
                  ((d * Z ^ 3 : ℕ) : ℝ) / (2 * (Nat.totient (d * m) : ℝ)) ≤
                    PseudoPrime.AnalyticNumberTheory.AGP.thetaInProgressionReal
                      ((d * Z ^ 3 : ℕ) : ℝ) (d * m) a) :
    let N := (NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
    let R := N ^ (3 * J + 1)
    let q := max (max B C) (R + 1)
    ∃ L n : ℕ,
      L ≤ (X ^ 5) ^ (T + 1) ∧
        ArithmeticFunction.carmichael L ≤ R ∧
        C < n ∧
        n ≤ (L * (max q ((4 * L) ^ J)) ^ 3 + 1) ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have hsup : (Nat.primesLE B).sup id ≤ B := Finset.sup_le fun _ hp => Nat.le_of_mem_primesLE hp
  have hCW : max (max B C) ((Nat.primesLE B).sup id) ≤ X ^ 5 :=
    max_le hC (hsup.trans ((le_max_left B C).trans hC))
  obtain ⟨Y, aux, _, hAux, hqY, _, hdiv, hL, _, _, hLambda, hprime, hqEq⟩ :=
    PseudoPrime.AnalyticNumberTheory.AGP.full_divisor_data_with_lambda hc₀
      ((by decide : 1 ≤ 2).trans hJ) (R := 256) (by decide) (Nat.primesLE B) (max B C) D X₀ u X T
      hfactor hu hX hD hX₀ hHuge hCW hSeed
      (by simpa only [Nat.primesLE_card_eq_primeCounting] using hBox) hCube hTail hSupply
  let N := (NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
  let R := N ^ (3 * J + 1)
  let q := max (max B C) (R + 1)
  have hN : 1 < N := by
    by_contra! h
    have hsmall : N ^ J ≤ 1 := (Nat.pow_le_pow_left h J).trans_eq (one_pow J)
    exact (by decide : ¬18000000 ^ 2 ≤ 1) (hHuge.trans (hX ▸ hsmall))
  have hXsq : X ^ 2 ≤ R := by
    rw [show X = N ^ J from hX, ← pow_mul]
    exact Nat.pow_le_pow_right (Nat.zero_lt_one.trans hN) (by omega)
  have hRq : R + 1 ≤ X ^ 5 := by
    have hh : R < N ^ (5 * J) := Nat.pow_lt_pow_right hN (by omega)
    have he : X ^ 5 = N ^ (5 * J) := by rw [show X = N ^ J from hX, ← pow_mul, Nat.mul_comm J 5]
    exact Nat.succ_le_of_lt (he ▸ hh)
  have hq : q ≤ aux.q := hqEq ▸ max_le hC hRq
  have hqLarge : 2 ^ 56 ≤ q :=
    (by norm_num only : 2 ^ 56 ≤ (18000000 ^ 2 : ℕ) ^ 2).trans
      ((Nat.pow_le_pow_left hHuge 2).trans (hXsq.trans ((Nat.le_succ R).trans (le_max_right _ _))))
  have hqX : X₀ ≤ q :=
    hX₀.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) X).trans
        (hXsq.trans ((Nat.le_succ R).trans (le_max_right _ _))))
  have hqC : max (max B C) ((Nat.primesLE B).sup id) ≤ q :=
    max_le (le_max_left _ _) (hsup.trans ((le_max_left B C).trans (le_max_left _ _)))
  obtain ⟨n, hnC, hn, hcar, hpass⟩ :=
    bounded_initial_bases_reduced aux hc₀.le hfactor hJ hAux hq hqY hqLarge hqX hqC
      (fun p hd hp => (hprime p hd hp).trans (le_max_right _ _)) (hdiv aux.L dvd_rfl) hSupply
  exact ⟨aux.L, n, hL, hLambda, hnC, hn, hcar, hpass⟩

/-- Supply the explicit initial primorial and seed size from a narrow theta
estimate, and use the reduced scale for the second count. -/
theorem bounded_reduced_of_theta {B C J D X₀ : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hJ : 2 ≤ J)
    (hSupply : AnalyticNumberTheory.AGP.NarrowThetaSupply J D X₀) :
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart c₀ J 256 (by decide) (Nat.primesLE B) (max B C) D
        X₀
    let N := (NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
    let X := N ^ J
    let T := ⌊c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2)⌋₊
    let R := N ^ (3 * J + 1)
    let q := max (max B C) (R + 1)
    ∃ L n : ℕ,
      L ≤ (X ^ 5) ^ (T + 1) ∧
        ArithmeticFunction.carmichael L ≤ R ∧
        C < n ∧
        n ≤ (L * (max q ((4 * L) ^ J)) ^ 3 + 1) ^ totientProductCap L ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨X, T, rfl, hu, rfl, hX₀, hHuge, hCW, hBox, hCube, hTail, hD, hSeed⟩ :=
    AnalyticNumberTheory.AGP.primorial_seed_scale_at hc₀ ((by decide : 1 ≤ 2).trans hJ)
      (by decide : 60 ≤ 256) (Nat.primesLE B) (max B C) D X₀ hfactor le_rfl
  exact
    bounded_primorial_reduced hc₀ hfactor hJ hu hD rfl hX₀ hHuge ((le_max_left _ _).trans hCW) hSeed
      hCube hTail (by simpa only [Nat.primesLE_card_eq_primeCounting] using hBox) hSupply

/-- The unconditional narrow theta supply also permits the reduced scale for
the second count. Bound the progression modulus and the totient segment length
using only the initial primorial and the two supplied cutoffs. -/
theorem bounded_reduced_at_four_cutoff (B C : ℕ) :
    let ε := Real.log (5 / 4) / 512
    let A := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityExponent
    let C₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityCoeff
    let B₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let b := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleExponent A B₀ ε
    let σ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let K := AnalyticNumberTheory.DirichletLFunction.localMultiplicityCoeff
    let R :=
      AnalyticNumberTheory.DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2)
        AnalyticNumberTheory.DirichletLFunction.halfRemainderCoeff K K (ε / 3)
    let J := 8 * b
    let D := ⌈C₀ * Real.exp A⌉₊
    let X₀ :=
      AnalyticNumberTheory.AGP.narrowThetaStart b
        (max R (max 4 (AnalyticNumberTheory.AGP.conductorFourCutoff (ε / 3)))) ((2 : ℝ) ^ 64)
    let c₀ := (1 / 128 : ℝ) / 2 ^ D
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart c₀ J 256 (by decide) (Nat.primesLE B) (max B C) D
        X₀
    let N := (NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
    let X := N ^ J
    let T := ⌊c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2)⌋₊
    let R' := N ^ (3 * J + 1)
    let q := max (max B C) (R' + 1)
    let M := (X ^ 5) ^ (T + 1)
    let F := max R' M
    ∃ n : ℕ,
      C < n ∧
        n ≤ (M * (max q ((4 * M) ^ J)) ^ 3 + 1) ^ ⌊(R' : ℝ) * (1 + Real.log ((F : ℝ) / R'))⌋₊ ∧
        Nat.IsCarmichael n ∧
        ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨hJ, hSupply⟩ := AnalyticNumberTheory.AGP.narrowTheta_at_four_cutoff
  have hp (D : ℕ) : 0 < (2 : ℝ) ^ D := pow_pos (by norm_num only) _
  have hfactor (D : ℕ) : ((1 / 128 : ℝ) / 2 ^ D) * 2 ^ D ≤ 1 / 128 := by
    rw [div_mul_cancel₀ _ (hp _).ne']
  obtain ⟨L, n, hL, hlambda, hnC, hn, hcar, hpass⟩ :=
    bounded_reduced_of_theta (B := B) (C := C) (div_pos (by norm_num only) (hp _)) (hfactor _) hJ
      hSupply
  have hLpos : 0 < L := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    rw [he, zero_mul, zero_add, one_pow] at hn
    exact (not_le_of_gt hcar.two_lt) (hn.trans (by decide))
  refine ⟨n, hnC, hn.trans ?_, hcar, hpass⟩
  have hcap :=
    totientProductCap_le_of_bounds hLpos hlambda
      ((Nat.totient_le L).trans (hL.trans (le_max_right _ _))) (le_max_left _ _)
  refine (Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hcap)
  exact
    Nat.add_le_add_right
      (Nat.mul_le_mul hL
        (Nat.pow_le_pow_left (max_le_max le_rfl (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hL) _))
          3))
      1

/-- Use the explicit square-root theta error in the finite witness
construction with exponent one, no exceptional moduli, and starting
scale `65536`. The initial primorial is raised to the first power. -/
theorem bounded_initial_bases_of_explicit_error {B C : ℕ}
    (herror :
      ∀ y : ℝ,
        2 ^ 24 ≤ y →
          ∀ Q a : ℕ,
            2 ≤ Q →
              (Q : ℝ) ≤ y →
              a.Coprime Q →
              |AnalyticNumberTheory.AGP.thetaInProgressionReal y Q a - y / (Q.totient : ℝ)| ≤
                8 * Real.sqrt y * Real.log y ^ 2) :
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart (1 / 128) 1 256 (by decide) (Nat.primesLE B)
        (max B C) 0 65536
    let X := (NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
    let T := ⌊(1 / 128 : ℝ) * (2 ^ u : ℝ) ^ 2 / (20 * 1 * (u : ℝ) * Real.log 2)⌋₊
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 *
              (⌊(((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ))⌋₊ + 1)) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have h :=
    bounded_initial_bases_of_theta (B := B) (C := C) (c₀ := 1 / 128) (by norm_num only)
      (by norm_num only) le_rfl (AnalyticNumberTheory.AGP.narrowTheta_of_explicit_error herror)
  simpa only [pow_one, Nat.cast_one, Nat.mul_one] using h

/-- The explicit progression psi estimate yields the finite witness bound
with primorial exponent one and no exceptional moduli. The comparison of the
error terms and the correction from prime powers are supplied by the narrow
theta module. -/
theorem bounded_initial_bases_of_ehp {B C : ℕ}
    (hψ :
      ∀ y : ℝ,
        2 ^ 24 ≤ y →
          ∀ q a : ℕ,
            3 ≤ q →
              (q : ℝ) ≤ y →
              a.Coprime q →
              |AnalyticNumberTheory.AGP.psiInProgression y q a - y / (q.totient : ℝ)| ≤
                AnalyticNumberTheory.AGP.ehpPsiError y q) :
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart (1 / 128) 1 256 (by decide) (Nat.primesLE B)
        (max B C) 0 65536
    let X := (NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
    let T := ⌊(1 / 128 : ℝ) * (2 ^ u : ℝ) ^ 2 / (20 * 1 * (u : ℝ) * Real.log 2)⌋₊
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 *
              (⌊(((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ))⌋₊ + 1)) ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) :=
  bounded_initial_bases_of_explicit_error
    (AnalyticNumberTheory.AGP.theta_error_of_explicit_psi fun y hy q a hq hqy ha ↦
      (hψ y hy q a hq hqy ha).trans (AnalyticNumberTheory.AGP.ehpPsiError_le hy hq hqy))

/-- Under GRH, the explicit narrow theta estimate gives a bounded initial-base
Carmichael witness with primorial exponent one and no exceptional moduli. -/
theorem bounded_initial_bases_of_GRH {B C : ℕ}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart (1 / 128) 1 256 (by decide) (Nat.primesLE B)
        (max B C) 0 65536
    let X := (NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
    let T := ⌊(1 / 128 : ℝ) * (2 ^ u : ℝ) ^ 2 / (20 * 1 * (u : ℝ) * Real.log 2)⌋₊
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 *
              (⌊(((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ))⌋₊ + 1)) ∧
        Nat.IsCarmichael n ∧ ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) :=
  bounded_initial_bases_of_explicit_error
    (AnalyticNumberTheory.AGP.theta_error_of_explicit_psi
      (AnalyticNumberTheory.AGP.explicit_psi_of_GRH hg))

/-- The GRH construction has a natural-number upper bound for every base cutoff
and lower cutoff. Use the integer seed exponent, the cubic seed count bound,
and log Q ≤ Q to eliminate real floors from the size estimate. -/
theorem bounded_initial_bases_integer_of_GRH (B C : ℕ)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    let W := Nat.primesLE B
    let u :=
      max (max 10 (max 1 (max 65536 (max (max B C) (max (W.sup id) (18000000 ^ 2))))))
        (5120 * max (40 * (W.card + 21) + 1) (max (4 * 4 ^ (4 * 256)) 2))
    let Q := ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ 5
    let M := (2 ^ u) ^ 3
    ∃ n : ℕ,
      C < n ∧
        n ≤ (4 * Q ^ (M + 1)) ^ (5 * (Q ^ 3 * M + 1)) ∧
        Nat.IsCarmichael n ∧
        ∀ b ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  intro W u Q M
  have hstart := AnalyticNumberTheory.AGP.primorial_seed_integer_bound W (max B C)
  obtain ⟨X, T, _, hu, hX, hlow, hHuge, hCW, hBox, hCube, hTail, hD, hSeed⟩ :=
    AnalyticNumberTheory.AGP.primorial_seed_scale_at (by norm_num only : (0 : ℝ) < 1 / 128) le_rfl
      (by decide : 60 ≤ 256) W (max B C) 0 65536 (by norm_num only) hstart
  obtain ⟨n, hn, hbound, hcar, hpass⟩ :=
    bounded_initial_bases_at_primorial (by norm_num only : (0 : ℝ) < 1 / 128) (by norm_num only)
      le_rfl hu hD hX hlow hHuge ((le_max_left _ _).trans hCW) hSeed hCube hTail
      (by simpa only [W, Nat.primesLE_card_eq_primeCounting] using hBox)
      (AnalyticNumberTheory.AGP.narrowTheta_of_GRH hg)
  have hQ : X ^ 5 = Q := by rw [hX, pow_one]
  rw [hQ] at hbound
  have hpos : 0 < Q := hQ ▸ Nat.pow_pos ((by decide : 0 < 18000000 ^ 2).trans_le hHuge)
  have hf : ⌊(Q : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log Q⌋₊ ≤ Q ^ 3 * M := by
    apply Nat.floor_le_of_le
    push_cast
    have hl := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hpos)
    have ht : ((T + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hCube
    have h₁ :=
      mul_le_mul_of_nonneg_left (hl.trans (sub_le_self _ zero_le_one))
        (mul_nonneg (sq_nonneg (Q : ℝ)) (Nat.cast_nonneg (T + 1)))
    have h₂ := mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg Q) 3)
    push_cast at h₁ h₂
    linarith only [h₁, h₂]
  refine ⟨n, hn, hbound.trans ?_, hcar, hpass⟩
  apply
    (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hpos (Nat.add_le_add_right hCube 1))) _).trans
  apply Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos hpos))
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left 5 (Nat.add_le_add_right hf 1)

/-- For every base and lower cutoff, the unconditional integer-height conductor-four
estimate supplies a Carmichael witness within the displayed primorial bound. -/
theorem bounded_initial_bases_at_integer_height (B C : ℕ) :
    let H : ℕ := (17252352 * 7680) ^ 2
    let g := 1 / (8 * AnalyticNumberTheory.AGP.conductorFourPoleScale ((H + 1 : ℕ) : ℝ))
    let mass := AnalyticNumberTheory.DirichletLFunction.conductor4_mass_bound g
    let Y :=
      max 4
        (AnalyticNumberTheory.DirichletLFunction.fixedHalfErrorCutoff (1 / (3 * 7680)) g mass
          (2 * Real.log 2 * mass) AnalyticNumberTheory.DirichletLFunction.halfRemainderCoeff)
    let ε := Real.log (5 / 4) / 512
    let A := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityExponent
    let C₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.familyDensityCoeff
    let B₀ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let b := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleExponent A B₀ ε
    let σ := AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let K := AnalyticNumberTheory.DirichletLFunction.localMultiplicityCoeff
    let R :=
      AnalyticNumberTheory.DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2)
        AnalyticNumberTheory.DirichletLFunction.halfRemainderCoeff K K (ε / 3)
    let J := 8 * b
    let D := ⌈C₀ * Real.exp A⌉₊
    let X₀ := AnalyticNumberTheory.AGP.narrowThetaStart b (max R (max 4 Y)) ((2 : ℝ) ^ 64)
    let c₀ := (1 / 128 : ℝ) / 2 ^ D
    let u :=
      AnalyticNumberTheory.AGP.primorialSeedStart c₀ J 256 (by decide) (Nat.primesLE B) (max B C) D
        X₀
    let X := ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J
    let T := ⌊c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2)⌋₊
    ∃ n : ℕ,
      C < n ∧
        n ≤
          (4 * (X ^ 5) ^ (T + 2)) ^
            (5 * J *
              (Nat.floor (((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ)) +
                1)) ∧
        Nat.IsCarmichael n ∧
        ∀ a ∈ Finset.Icc 1 B, PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨hJ, hSupply⟩ := AnalyticNumberTheory.AGP.narrowTheta_at_integer_height
  have hp (D : ℕ) : 0 < (2 : ℝ) ^ D := pow_pos (by norm_num only) _
  refine
    bounded_initial_bases_of_theta (div_pos (by norm_num only) (hp _)) ?_
      ((by decide : 1 ≤ 2).trans hJ) hSupply
  rw [div_mul_cancel₀ _ (hp _).ne']

end PseudoPrime.PrimeTest.MillerRabin.AGP
