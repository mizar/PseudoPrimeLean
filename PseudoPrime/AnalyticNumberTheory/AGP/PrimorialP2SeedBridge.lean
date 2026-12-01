/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.P2SeedScale
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialSeedCount

/-! # P2 primorial seed bridge -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At a prescribed primorial scale, the initial count margin and bound on
discarded seed primes yield the squarefree seed tail. The local theta supply
gives the initial count, and the cutoff estimates control the tail. -/
theorem primorial_seed_tail_at {c₀ : ℝ} {J R : ℕ} (hJ : 1 ≤ J) (hR : 60 ≤ R) (u D X₀ X T : ℕ)
    (hD : D < Nat.primeCounting (2 ^ u)) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128)
    (hseedMargin :
      (T : ℝ) < reliableProp15Coefficient c₀ 1 (X ^ 5) * ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ))
    (hHuge : 18000000 ^ 2 ≤ X) (hX₀ : X₀ ≤ X)
    (hNJ : ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J ≤ X)
    (hcountTail : 2 * Nat.primeCounting (R * (T + 1)) ≤ T + 1)
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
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
    ∃ E : Finset ℕ,
      E.card ≤ D ∧
        ∃ k,
          k ∈ positiveCoprimeParameters 1 (X ^ 3) ∧
            ∃ (S : Finset ℕ) (L : ℕ),
              S.card = T + 1 ∧
                (∀ p ∈ S,
                  Nat.Prime p ∧
                    p ≤ X ^ 5 ∧
                    ∃ d,
                      d ∣ (PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id ∧
                        p = d * k + 1) ∧
                L = (S.filter (fun p ↦ R * S.card < p)).prod id ∧
                Squarefree L ∧
                L.primeFactors = S.filter (fun p ↦ R * S.card < p) ∧
                (∑ p ∈ (L.primeFactors : Finset ℕ), (p : ℝ)⁻¹) ≤ (1 / (R : ℝ)) ∧
                ArithmeticFunction.carmichael L ∣
                  k * (PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id ∧
                S.card ≤ 2 * (S.filter (fun p ↦ R * S.card < p)).card ∧
                L ≤ (X ^ 5) ^ (T + 1) ∧
                (∀ r, r ∣ L → Nat.Prime r → r ≤ X ^ 5) ∧
                ArithmeticFunction.carmichael L ≤ (X ^ 5) ^ 2 ∧
                2 < L ∧ 3 ≤ ArithmeticFunction.carmichael L := by
  exact
    exists_seed_tail_modulus_of_count_margin ((by decide : 4 < 60).trans_le hR) (2 ^ u) J D X₀ X T
      c₀ hJ hD hfactor hseedMargin hHuge hX₀ hNJ hSupply hcountTail

/-- Starting exponent for the primorial seed with bases `W`, lower target `C`,
exception budget `D`, and theta threshold `X₀`. -/
noncomputable def primorialSeedStart (c₀ : ℝ) (J R : ℕ) (hR : 0 < R) (W : Finset ℕ) (C D X₀ : ℕ) :
    ℕ :=
  let q₀ := max (D + 1) (max X₀ (max C (max (W.sup id) (18000000 ^ 2))))
  p2ConcentrationStart c₀ J W.card q₀ R hR

/-- Choose a primorial scale satisfying the seed-box inequality, the initial
count margin, and the tail count for the chosen cutoff. -/
theorem primorial_seed_scale_at {c₀ : ℝ} {J R : ℕ} (hc₀ : 0 < c₀) (hJ : 1 ≤ J) (hR : 60 ≤ R)
    (W : Finset ℕ) (C D X₀ : ℕ) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) {u : ℕ}
    (hu : primorialSeedStart c₀ J R ((by decide : 0 < 60).trans_le hR) W C D X₀ ≤ u) :
    ∃ X T : ℕ,
      T = ⌊c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2)⌋₊ ∧
        10 ≤ u ∧
        X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J ∧
        X₀ ≤ X ∧
        18000000 ^ 2 ≤ X ∧
        max C (W.sup id) ≤ X ^ 5 ∧
        10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
            ((2 : ℝ) ^ W.card * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
                Real.log ((X ^ 5 : ℕ) : ℝ) +
              ((X ^ 5 : ℕ) : ℝ)) <
          c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2) ∧
        T + 1 ≤ (2 ^ u) ^ 3 ∧
        2 * Nat.primeCounting (R * (T + 1)) ≤ T + 1 ∧
        D < Nat.primeCounting (2 ^ u) ∧
        (T : ℝ) <
          reliableProp15Coefficient c₀ 1 (X ^ 5) * ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ) := by
  let q₀ := max (D + 1) (max X₀ (max C (max (W.sup id) (18000000 ^ 2))))
  obtain ⟨q, t, hu10, _, hq₀u, hq, ht, _, htail, hseed, hbox⟩ :=
    p2_concentration_at (w := W.card) hc₀ hJ q₀ ((by decide : 0 < 60).trans_le hR) hu
  let N := (PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
  let X := N ^ J
  let T := Nat.floor (c₀ * (2 ^ u : ℝ) ^ 2 / (20 * (J : ℝ) * (u : ℝ) * Real.log 2))
  have hpi := primeCounting_two_pow_lower hu10
  have hNlower : 2 ^ (3 * u) ≤ N :=
    calc
      2 ^ (3 * u) ≤ 2 ^ Nat.primeCounting (2 ^ u) :=
        Nat.pow_le_pow_right (Nat.le_of_lt Nat.one_lt_two) hpi
      _ ≤ N := PseudoPrime.AnalyticNumberTheory.AGP.primeProductLE_ge_two_pow_primeCounting _
  have hcube := powTwo_ge_cube hu10
  have huCube : u ≤ u ^ 3 := Nat.le_self_pow (Nat.succ_ne_zero 2) u
  have huTwo : u ≤ 2 ^ u := le_trans huCube hcube
  have huThree : u ≤ 3 * u := by
    calc
      u ≤ u * 3 := Nat.le_mul_of_pos_right u (Nat.succ_pos 2)
      _ = 3 * u := Nat.mul_comm u 3
  have hpow : 2 ^ u ≤ 2 ^ (3 * u) := Nat.pow_le_pow_right (Nat.le_of_lt Nat.one_lt_two) huThree
  have huN : u ≤ N := le_trans huTwo (le_trans hpow hNlower)
  have hq₀rest₁ : max X₀ (max C (max (W.sup id) (18000000 ^ 2))) ≤ u :=
    le_trans (le_max_right _ _) hq₀u
  have hq₀rest₂ : max C (max (W.sup id) (18000000 ^ 2)) ≤ u := le_trans (le_max_right _ _) hq₀rest₁
  have hq₀rest₃ : max (W.sup id) (18000000 ^ 2) ≤ u := le_trans (le_max_right _ _) hq₀rest₂
  have hDplus : D + 1 ≤ u := le_trans (le_max_left _ _) hq₀u
  have hX₀u : X₀ ≤ u := le_trans (le_max_left _ _) hq₀rest₁
  have hCu : C ≤ u := le_trans (le_max_left _ _) hq₀rest₂
  have hWsupU : W.sup id ≤ u := le_trans (le_max_left _ _) hq₀rest₃
  have hCWu : max C (W.sup id) ≤ u := max_le hCu hWsupU
  have hHugeu : 18000000 ^ 2 ≤ u := le_trans (le_max_right _ _) hq₀rest₃
  have hD : D < Nat.primeCounting (2 ^ u) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hDplus) (le_trans huThree hpi)
  have hNX : N ≤ X := Nat.le_self_pow (Nat.ne_of_gt hJ) N
  have hHuge : 18000000 ^ 2 ≤ X := le_trans hHugeu (le_trans huN hNX)
  have hX₀ : X₀ ≤ X := le_trans hX₀u (le_trans huN hNX)
  have hXpow : X ≤ X ^ 5 := Nat.le_self_pow (Nat.succ_ne_zero 4) X
  have hCW : max C (W.sup id) ≤ X ^ 5 := le_trans hCWu (le_trans huN (le_trans hNX hXpow))
  have hqX : q = X ^ 5 :=
    calc
      q = (N ^ 5) ^ J := hq
      _ = (N ^ J) ^ 5 := by
        calc
          (N ^ 5) ^ J = N ^ (5 * J) := (Nat.pow_mul N 5 J).symm
          _ = N ^ (J * 5) := congrArg (fun e : ℕ ↦ N ^ e) (Nat.mul_comm 5 J)
          _ = (N ^ J) ^ 5 := Nat.pow_mul N J 5
      _ = X ^ 5 := rfl
  have htT : t = T + 1 := by simpa only [T] using ht
  have hseedMargin :
    (T : ℝ) <
      reliableProp15Coefficient c₀ 1 (X ^ 5) * ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ) := by
    simpa only [T, hqX] using hseed
  have hcountTail : 2 * Nat.primeCounting (R * (T + 1)) ≤ T + 1 := by simpa only [htT] using htail
  have hpowD : (1 : ℝ) ≤ (2 : ℝ) ^ D := by
    exact_mod_cast Nat.one_le_pow D 2 (by norm_num only : 0 < 2)
  have hc₀small : c₀ ≤ 1 / 128 := by
    calc
      c₀ = c₀ * 1 := by ring
      _ ≤ c₀ * (2 : ℝ) ^ D := mul_le_mul_of_nonneg_left hpowD hc₀.le
      _ ≤ 1 / 128 := hfactor
  have huR : (10 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu10
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hu4 : (1 : ℝ) ≤ (u : ℝ) ^ 4 := one_le_pow₀ (le_trans (by norm_num only : (1 : ℝ) ≤ 10) huR)
  have hlogu : (69 / 100 : ℝ) ≤ Real.log 2 * (u : ℝ) ^ 4 :=
    calc
      69 / 100 = (69 / 100) * 1 := by ring
      _ ≤ Real.log 2 * 1 := mul_le_mul_of_nonneg_right hlog2 (by norm_num only)
      _ ≤ Real.log 2 * (u : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hu4 (le_of_lt (Real.log_pos (by norm_num only)))
  have hparam : c₀ < 20 * Real.log 2 * (u : ℝ) ^ 4 := by
    exact lt_of_le_of_lt hc₀small (by nlinarith only [hlogu])
  have hJpos : 0 < J := hJ
  have huOne : 1 ≤ u := le_trans (by norm_num only : 1 ≤ 10) hu10
  have hTcube :=
    p2_full_divisor_seed_count_succ_le_cube (c₀ := c₀) (J := J) (u := u) (z := 2 ^ u) (T := T) hc₀
      hJpos huOne rfl (powTwo_ge_cube hu10) hparam (by simp only [T, Nat.cast_pow, Nat.cast_ofNat])
  refine ⟨X, T, rfl, hu10, ?_, hX₀, hHuge, hCW, ?_, hTcube, hcountTail, hD, hseedMargin⟩
  · rfl
  · simpa only [T, hqX, htT, Nat.cast_add, Nat.cast_one] using hbox

/-- Choose a primorial scale satisfying the seed-box inequality, the initial
count margin, and the tail count for the chosen cutoff. -/
private theorem exists_primorial_seed_scale {c₀ : ℝ} {J R : ℕ} (hc₀ : 0 < c₀) (hJ : 1 ≤ J)
    (hR : 60 ≤ R) (W : Finset ℕ) (C D X₀ : ℕ) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) :
    ∃ u X T,
      10 ≤ u ∧
        X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J ∧
        X₀ ≤ X ∧
        18000000 ^ 2 ≤ X ∧
        max C (W.sup id) ≤ X ^ 5 ∧
        10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
            ((2 : ℝ) ^ W.card * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
                Real.log ((X ^ 5 : ℕ) : ℝ) +
              ((X ^ 5 : ℕ) : ℝ)) <
          c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2) ∧
        T + 1 ≤ (2 ^ u) ^ 3 ∧
        2 * Nat.primeCounting (R * (T + 1)) ≤ T + 1 ∧
        D < Nat.primeCounting (2 ^ u) ∧
        (T : ℝ) <
          reliableProp15Coefficient c₀ 1 (X ^ 5) * ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ) := by
  obtain ⟨X, T, _, h⟩ := primorial_seed_scale_at hc₀ hJ hR W C D X₀ hfactor le_rfl
  exact ⟨_, X, T, h⟩

/--
Inputs: a P2 scale lower bound, a primorial count margin, and a fixed-scale theta supply.

Claim: one P2 scale yields the cutoff, source-count margin, and tail-prime data for the
primorial seed construction.

Proof: choose the P2 exponent above the exceptional-count, theta, finite-base, and modulus
cutoffs; convert the scale output into the primorial hypotheses and apply the tail constructor.

Role: connects the P2 concentration scale to the first-stage primorial seed modulus.
-/
theorem exists_primorial_seed_tail_of_p2_scale {c₀ : ℝ} {J R : ℕ} (hc₀ : 0 < c₀) (hJ : 1 ≤ J)
    (hR : 60 ≤ R) (W : Finset ℕ) (C D X₀ : ℕ) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128)
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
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
    ∃ u X T,
      10 ≤ u ∧
        X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J ∧
        X₀ ≤ X ∧
        18000000 ^ 2 ≤ X ∧
        max C (W.sup id) ≤ X ^ 5 ∧
        10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
            ((2 : ℝ) ^ W.card * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
                Real.log ((X ^ 5 : ℕ) : ℝ) +
              ((X ^ 5 : ℕ) : ℝ)) <
          c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2) ∧
        T + 1 ≤ (2 ^ u) ^ 3 ∧
        2 * Nat.primeCounting (R * (T + 1)) ≤ T + 1 ∧
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            ∃ k,
              k ∈ positiveCoprimeParameters 1 (X ^ 3) ∧
                ∃ (S : Finset ℕ) (L : ℕ),
                  S.card = T + 1 ∧
                    (∀ p ∈ S,
                      Nat.Prime p ∧
                        p ≤ X ^ 5 ∧
                        ∃ d,
                          d ∣ (PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id ∧
                            p = d * k + 1) ∧
                    L = (S.filter (fun p ↦ R * S.card < p)).prod id ∧
                    Squarefree L ∧
                    L.primeFactors = S.filter (fun p ↦ R * S.card < p) ∧
                    (∑ p ∈ (L.primeFactors : Finset ℕ), (p : ℝ)⁻¹) ≤ (1 / (R : ℝ)) ∧
                    ArithmeticFunction.carmichael L ∣
                      k * (PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id ∧
                    S.card ≤ 2 * (S.filter (fun p ↦ R * S.card < p)).card ∧
                    L ≤ (X ^ 5) ^ (T + 1) ∧
                    (∀ r, r ∣ L → Nat.Prime r → r ≤ X ^ 5) ∧
                    ArithmeticFunction.carmichael L ≤ (X ^ 5) ^ 2 ∧
                    2 < L ∧ 3 ≤ ArithmeticFunction.carmichael L := by
  obtain ⟨u, X, T, hu, hX, hX₀, hHuge, hCW, hbox, hcube, htail, hD, hmargin⟩ :=
    exists_primorial_seed_scale hc₀ hJ hR W C D X₀ hfactor
  exact
    ⟨u, X, T, hu, hX, hX₀, hHuge, hCW, hbox, hcube, htail,
      primorial_seed_tail_at hJ hR u D X₀ X T hD hfactor hmargin hHuge hX₀ (le_of_eq hX.symm) htail
        hSupply⟩

/-- Construct full-divisor data and retain the bound on the Carmichael exponent
from the seed multiplier and its primorial predecessor divisors. -/
theorem full_divisor_data_with_lambda {c₀ : ℝ} {J R : ℕ} (hc₀ : 0 < c₀) (hJ : 1 ≤ J) (hR : 60 ≤ R)
    (W : Finset ℕ) (C D X₀ u X T : ℕ) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hu10 : 10 ≤ u)
    (hXdef : X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J)
    (hD : D < Nat.primeCounting (2 ^ u)) (hX₀ : X₀ ≤ X) (hHuge : 18000000 ^ 2 ≤ X)
    (hCW : max C (W.sup id) ≤ X ^ 5)
    (hseedMargin :
      (T : ℝ) < reliableProp15Coefficient c₀ 1 (X ^ 5) * ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ))
    (hbox :
      10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
          ((2 : ℝ) ^ W.card * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
              Real.log ((X ^ 5 : ℕ) : ℝ) +
            ((X ^ 5 : ℕ) : ℝ)) <
        c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2))
    (hTcube : T + 1 ≤ (2 ^ u) ^ 3) (hcountTail : 2 * Nat.primeCounting (R * (T + 1)) ≤ T + 1)
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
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
    ∃ Y : ℕ,
      ∃ aux : AGPProgressionAuxiliaryData W C c₀ X₀ R,
        2 ^ 56 ≤ Y ∧
          aux.x = Y ^ 5 ∧
          aux.q ≤ Y ∧
          X₀ ≤ Y ∧
          (∀ d, d ∣ aux.L → (4 * d) ^ J ≤ Y) ∧
          aux.L ≤ (X ^ 5) ^ (T + 1) ∧
          ArithmeticFunction.carmichael aux.L ≤ (X ^ 5) ^ 2 ∧
          Y = (4 * X ^ 5 * aux.L) ^ J ∧
          ArithmeticFunction.carmichael aux.L ≤
            ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ (3 * J + 1) ∧
          (∀ p,
            p ∣ aux.L →
              p.Prime →
              p ≤ ((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ (3 * J + 1) + 1) ∧
          aux.q = X ^ 5 := by
  have htail :=
    primorial_seed_tail_at hJ hR u D X₀ X T hD hfactor hseedMargin hHuge hX₀ (le_of_eq hXdef.symm)
      hcountTail hSupply
  rcases htail with
    ⟨E, hEcard, k, hk, S, L, hScard, hS, hL, hSquarefree, hLprimeFactors, hReciprocal,
      hCarmichaelDiv, hTailCard, _hLBoundTail, _hFactorTail, _hCarmichaelUpperTail, hLlarge,
      hCarmichaelLower⟩
  let N := (PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id
  let q := X ^ 5
  have hJpos : 0 < J := hJ
  have hNpos : 0 < N := PseudoPrime.NumberTheory.PrimeProducts.primeProductLE_pos _
  have hpi := primeCounting_two_pow_lower hu10
  have hNlower : 2 ^ (3 * u) ≤ N :=
    calc
      2 ^ (3 * u) ≤ 2 ^ Nat.primeCounting (2 ^ u) :=
        Nat.pow_le_pow_right (Nat.le_of_lt Nat.one_lt_two) hpi
      _ ≤ N := PseudoPrime.AnalyticNumberTheory.AGP.primeProductLE_ge_two_pow_primeCounting _
  have hNleX : N ≤ X := by
    rw [hXdef]
    dsimp only [N]
    exact Nat.le_self_pow (Nat.ne_of_gt hJpos) _
  have hXpos : 0 < X := lt_of_lt_of_le hNpos hNleX
  have hqpos : 0 < q := Nat.pow_pos hXpos
  have hqTwo : 2 ≤ q := by
    have hNtwo : 2 ≤ N := le_trans (Nat.le_self_pow (by omega : 3 * u ≠ 0) 2) hNlower
    calc
      2 ≤ X := le_trans hNtwo hNleX
      _ ≤ X ^ 5 := Nat.le_self_pow (by norm_num only : 5 ≠ 0) X
      _ = q := rfl
  have hzCube : (2 ^ u) ^ 3 = 2 ^ (3 * u) := by
    calc
      (2 ^ u) ^ 3 = 2 ^ (u * 3) := (Nat.pow_mul 2 u 3).symm
      _ = 2 ^ (3 * u) := congrArg (fun n : ℕ ↦ 2 ^ n) (Nat.mul_comm u 3)
  have hTleX : T + 1 ≤ X := by
    calc
      T + 1 ≤ (2 ^ u) ^ 3 := hTcube
      _ = 2 ^ (3 * u) := hzCube
      _ ≤ N := hNlower
      _ ≤ X := hNleX
  have hTpower : (T + 1) ^ 4 ≤ q := by
    calc
      (T + 1) ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hTleX 4
      _ ≤ X ^ 5 := Nat.pow_le_pow_right hXpos (by norm_num only : 4 ≤ 5)
      _ = q := rfl
  have hSArithmetic :
    ∀ p ∈ S,
      Nat.Prime p ∧ p ≤ q ∧ ∃ d, d ∣ N ∧ d ≤ reliableProp15DivisorCutoff q ∧ p = d * k + 1 := by
    intro p hp
    rcases hS p hp with ⟨hpPrime, hpBound, d, hdN, hpEq⟩
    refine ⟨hpPrime, hpBound, d, hdN, ?_, hpEq⟩
    calc
      d ≤ N := Nat.le_of_dvd hNpos hdN
      _ ≤ X := hNleX
      _ ≤ reliableProp15DivisorCutoff q := by
        rw [show q = X ^ 5 by rfl, prop15Cutoff_fifthPower_eq_square X hXpos]
        exact Nat.le_self_pow (by norm_num only : 2 ≠ 0) X
  have hkParts := Finset.mem_filter.mp hk
  have hkInterval := Finset.mem_Icc.mp hkParts.1
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num only : 0 < 1) hkInterval.1
  have hkpow : k ^ 5 ≤ q ^ 3 := by
    calc
      k ^ 5 ≤ (X ^ 3) ^ 5 := Nat.pow_le_pow_left hkInterval.2 5
      _ = X ^ (3 * 5) := (Nat.pow_mul X 3 5).symm
      _ = X ^ (5 * 3) := congrArg (fun n : ℕ ↦ X ^ n) (by omega)
      _ = (X ^ 5) ^ 3 := Nat.pow_mul X 5 3
      _ = q ^ 3 := rfl
  have hNleq : N ≤ q := le_trans hNleX (Nat.le_self_pow (by norm_num only : 5 ≠ 0) X)
  have hcountTail' : 2 * Nat.primeCounting (R * S.card) ≤ S.card := by
    simpa only [hScard] using hcountTail
  have hReciprocal' : (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (R : ℝ)⁻¹ := by
    simpa only [one_div, Nat.cast_ofNat] using hReciprocal
  have hTailArithmetic :
    Nat.Coprime L 4 ∧
      L.primeFactors.card ^ 4 ≤ q ∧
      (∀ r, r ∣ L → Nat.Prime r → r ≤ q) ∧
      2 < L ∧
      3 ≤ ArithmeticFunction.carmichael L ∧
      ReliableProp15ModFourInput L q ∧ L ≤ q ^ (T + 1) ∧ ArithmeticFunction.carmichael L ≤ q ^ 2 :=
    @seed_modulus_arithmetic_cutoff R hR q N T k S L hqTwo hNpos hNleq hkpos hkpow hScard hTpower
      hSArithmetic hL hSquarefree hLprimeFactors hReciprocal' hCarmichaelDiv hcountTail'
  rcases hTailArithmetic with
    ⟨_hCoprimeFour, _hFactorCount, hFactorBound, hLlarge', hCarmichaelLower', hProp15Input, hLBound,
      hCarmichaelUpper⟩
  let Y := (4 * q * L) ^ J
  have hYbounds :=
    fullDivisorScale_arithmetic_bounds q L J hqpos (lt_trans (by norm_num only : 0 < 2) hLlarge')
      hJpos
  have hYlarge : X₀ ≤ Y ^ 5 := by
    calc
      X₀ ≤ X := hX₀
      _ ≤ q := by
        dsimp only [q]; exact Nat.le_self_pow (by norm_num only : 5 ≠ 0) X
      _ ≤ Y := hYbounds.1
      _ ≤ Y ^ 5 := Nat.le_self_pow (by norm_num only : 5 ≠ 0) Y
  have hqleY5 : q ≤ Y ^ 5 := le_trans hYbounds.1 (Nat.le_self_pow (by norm_num only : 5 ≠ 0) Y)
  have hqLarge : 2 ^ 56 ≤ q := by
    calc
      2 ^ 56 ≤ (18000000 ^ 2) ^ 5 := by norm_num only
      _ ≤ X ^ 5 := Nat.pow_le_pow_left hHuge 5
      _ = q := rfl
  have hScaleLower : 2 ^ 56 ≤ Y := le_trans hqLarge hYbounds.1
  have hProp15InputY : ReliableProp15ModFourInput L (Y ^ 5) :=
    reliableProp15ModFourInput_mono hProp15Input hqleY5
  let aux : AGPProgressionAuxiliaryData W C c₀ X₀ R :=
    auxiliaryData_of_full_divisor_seed_with_cutoff (R := R) hc₀ hqTwo hLlarge' (Nat.succ_pos T)
      hJpos rfl hYlarge hProp15InputY hReciprocal hCW hFactorBound hCarmichaelLower' hScard
      hLprimeFactors hTailCard hLBound hCarmichaelUpper hbox
  have hSharp : ArithmeticFunction.carmichael L ≤ N ^ (3 * J + 1) := by
    calc
      _ ≤ k * N := Nat.le_of_dvd (Nat.mul_pos hkpos hNpos) hCarmichaelDiv
      _ ≤ X ^ 3 * N := Nat.mul_le_mul_right N hkInterval.2
      _ = _ := by rw [hXdef, ← pow_mul, Nat.mul_comm J 3, pow_succ]
  have hPrimeSharp : ∀ p, p ∣ L → p.Prime → p ≤ N ^ (3 * J + 1) + 1 := by
    intro p hd hp
    have hm := (Nat.mem_primeFactors.mpr ⟨hp, hd, (Nat.zero_lt_two.trans hLlarge').ne'⟩)
    rw [hLprimeFactors] at hm
    obtain ⟨_, _, d, hdN, hpEq⟩ := hS p (Finset.mem_filter.mp hm).1
    rw [hpEq]
    apply Nat.add_le_add_right
    calc
      d * k ≤ N * X ^ 3 := Nat.mul_le_mul (Nat.le_of_dvd hNpos hdN) hkInterval.2
      _ = _ := by rw [mul_comm N, hXdef, ← pow_mul, Nat.mul_comm J 3, pow_succ]
  refine
    ⟨Y, aux, hScaleLower, ?_, ?_, ?_, ?_, hLBound, hCarmichaelUpper, rfl, hSharp, hPrimeSharp, rfl⟩
  · dsimp only [aux, auxiliaryData_of_full_divisor_seed_with_cutoff]
  · dsimp only [aux, auxiliaryData_of_full_divisor_seed_with_cutoff]
    exact hYbounds.1
  · calc
      X₀ ≤ X := hX₀
      _ ≤ q := by
        dsimp only [q]; exact Nat.le_self_pow (by norm_num only : 5 ≠ 0) X
      _ ≤ Y := hYbounds.1
  · intro d hd
    dsimp only [aux, auxiliaryData_of_full_divisor_seed_with_cutoff] at hd ⊢
    exact hYbounds.2.2 d hd

/-- Construct the second-stage progression data from explicit primorial cutoff
inequalities. The resulting scale and modulus bounds retain the parameters
needed to bound the Carmichael witness. -/
theorem full_divisor_data_at {c₀ : ℝ} {J R : ℕ} (hc₀ : 0 < c₀) (hJ : 1 ≤ J) (hR : 60 ≤ R)
    (W : Finset ℕ) (C D X₀ u X T : ℕ) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128) (hu10 : 10 ≤ u)
    (hXdef : X = ((PseudoPrime.NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id) ^ J)
    (hD : D < Nat.primeCounting (2 ^ u)) (hX₀ : X₀ ≤ X) (hHuge : 18000000 ^ 2 ≤ X)
    (hCW : max C (W.sup id) ≤ X ^ 5)
    (hseedMargin :
      (T : ℝ) < reliableProp15Coefficient c₀ 1 (X ^ 5) * ((2 ^ Nat.primeCounting (2 ^ u) : ℕ) : ℝ))
    (hbox :
      10 * (J : ℝ) * (((T + 1 : ℕ) : ℝ) + 3) * Real.log ((X ^ 5 : ℕ) : ℝ) *
          ((2 : ℝ) ^ W.card * ((X ^ 5 : ℕ) : ℝ) ^ 2 * ((T + 1 : ℕ) : ℝ) *
              Real.log ((X ^ 5 : ℕ) : ℝ) +
            ((X ^ 5 : ℕ) : ℝ)) <
        c₀ * (2 : ℝ) ^ Nat.floor (((T + 1 : ℕ) : ℝ) / 2))
    (hTcube : T + 1 ≤ (2 ^ u) ^ 3) (hcountTail : 2 * Nat.primeCounting (R * (T + 1)) ≤ T + 1)
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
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
    ∃ Y : ℕ,
      ∃ aux : AGPProgressionAuxiliaryData W C c₀ X₀ R,
        2 ^ 56 ≤ Y ∧
          aux.x = Y ^ 5 ∧
          aux.q ≤ Y ∧
          X₀ ≤ Y ∧
          (∀ d, d ∣ aux.L → (4 * d) ^ J ≤ Y) ∧
          aux.L ≤ (X ^ 5) ^ (T + 1) ∧
          ArithmeticFunction.carmichael aux.L ≤ (X ^ 5) ^ 2 ∧ Y = (4 * X ^ 5 * aux.L) ^ J := by
  obtain ⟨Y, aux, hY, hx, hq, hX, hdiv, hL, hLambda, hYeq, _, _, _⟩ :=
    full_divisor_data_with_lambda hc₀ hJ hR W C D X₀ u X T hfactor hu10 hXdef hD hX₀ hHuge hCW
      hseedMargin hbox hTcube hcountTail hSupply
  exact ⟨Y, aux, hY, hx, hq, hX, hdiv, hL, hLambda, hYeq⟩

/--
Inputs: a P2 scale and its primorial seed-tail construction under fixed-scale theta supply.

Claim: these data yield `AGPProgressionAuxiliaryData` at a larger full-divisor scale.

Proof: first obtain the modulus-four input and size bounds from the specified cutoff tail data,
then use the boxed P2 inequality in the full-divisor auxiliary constructor.

Role: connects the primorial seed stage to the progression-count interface.
-/
theorem exists_full_divisor_data_of_p2_primorial {c₀ : ℝ} {J R : ℕ} (hc₀ : 0 < c₀) (hJ : 1 ≤ J)
    (hR : 60 ≤ R) (W : Finset ℕ) (C D X₀ : ℕ) (hfactor : c₀ * (2 : ℝ) ^ D ≤ 1 / 128)
    (hSupply :
      ∀ Z : ℕ,
        X₀ ≤ Z →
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
    ∃ Y : ℕ,
      ∃ aux : AGPProgressionAuxiliaryData W C c₀ X₀ R,
        2 ^ 56 ≤ Y ∧ aux.x = Y ^ 5 ∧ aux.q ≤ Y ∧ X₀ ≤ Y ∧ ∀ d, d ∣ aux.L → (4 * d) ^ J ≤ Y := by
  obtain ⟨u, X, T, hu10, hXdef, hX₀, hHuge, hCW, hbox, hTcube, hcountTail, hD, hseedMargin⟩ :=
    exists_primorial_seed_scale hc₀ hJ hR W C D X₀ hfactor
  obtain ⟨Y, aux, hY, hx, hq, hX₀Y, hdiv, _, _, _⟩ :=
    full_divisor_data_at hc₀ hJ hR W C D X₀ u X T hfactor hu10 hXdef hD hX₀ hHuge hCW hseedMargin
      hbox hTcube hcountTail hSupply
  exact ⟨Y, aux, hY, hx, hq, hX₀Y, hdiv⟩

/-- At the GRH seed parameters, the logarithmic concentration scale is bounded
by integer arithmetic in the factor count, the starting scale, and the tail cutoff. -/
theorem p2_log_gap_integer_bound (w U H : ℕ) :
    p2LogGapStart (1 / 128) 1 w U H ≤
      max U (5120 * max (40 * (w + 21) + 1) (max H 2)) := by
  let C := 40 * (1 : ℝ) * ((2 : ℝ) ^ w + 1) / (1 / 128)
  let K := max (40 * (w + 21) + 1) (max H 2)
  have hp : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num only)
  have hpow : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num only)
  have hc : 1 ≤ C := by dsimp only [C]; linarith only [hpow]
  have hu : C ≤ (2 : ℝ) ^ (w + 14) := by
    rw [pow_add]; dsimp only [C]; norm_num only; linarith only [hpow]
  have hl := Real.log_le_log (zero_lt_one.trans_le hc) hu
  rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hl
  have hd : 7 + |Real.log C| / Real.log 2 ≤ (w : ℝ) + 21 := by
    rw [abs_of_nonneg (Real.log_nonneg hc)]
    linarith only [(div_le_iff₀ hp).mpr hl]
  have hK : max (40 * (7 + |Real.log C| / Real.log 2) * (1 : ℝ) + 1)
      (max (H : ℝ) 2) ≤ (K : ℝ) := by
    dsimp only [K]
    push_cast
    exact max_le_max (by linarith only [hd]) le_rfl
  have htwo : 2 ≤ K := (le_max_right H 2).trans (le_max_right _ _)
  have hceil : ⌈(1 / 128 : ℝ) / (20 * Real.log 2)⌉₊ ≤ 1 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (mul_pos (by norm_num only) hp)).mpr
    norm_num only [Nat.cast_one, one_mul]
    linarith only [Real.log_two_gt_d9]
  apply max_le_max le_rfl
  apply max_le
  · exact (Nat.add_le_add_right hceil 1).trans
      (htwo.trans (Nat.le_mul_of_pos_left K (by decide)))
  · apply Nat.ceil_le.mpr
    change _ ≤ ((5120 * K : ℕ) : ℝ)
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hh := mul_le_mul_of_nonneg_right hK hp.le
    have hk := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg K)
    simp only [Nat.cast_one]
    dsimp only [C] at hh
    linarith only [hh, hk]

/-- In the explicit GRH construction, the primorial seed start is bounded by a
natural-number expression in the prescribed bases and lower cutoff. -/
theorem primorial_seed_integer_bound (W : Finset ℕ) (C : ℕ) :
    primorialSeedStart (1 / 128) 1 256 (by decide) W C 0 65536 ≤
      max (max 10 (max 1 (max 65536 (max C (max (W.sup id) (18000000 ^ 2))))))
        (5120 * max (40 * (W.card + 21) + 1) (max (4 * 4 ^ (4 * 256)) 2)) :=
  p2_log_gap_integer_bound W.card _ _

end PseudoPrime.AnalyticNumberTheory.AGP
