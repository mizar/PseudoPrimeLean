/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.SeedCoefficientBounds
public import PseudoPrime.AnalyticNumberTheory.AGP.UnconditionalNarrowThetaSupply
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialProgressionCountData
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import PseudoPrime.AnalyticNumberTheory.AGP.DistributionErrorTransfer
import PseudoPrime.AnalyticNumberTheory.AGP.ThirdDivisorCount
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.Bound
import PseudoPrime.AnalyticNumberTheory.DirichletL.ConductorPrimeFactors
import PseudoPrime.AnalyticNumberTheory.DirichletL.ShortIntervalPsiGRH

/-! # Explicit absorption of a square-root progression error -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- For positive `x` with `log x ≥ 10^8`, the cubic Taylor term for `sqrt x`
bounds the relative theta error under RH by one part in two million. -/
theorem theta_relative_error_at (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hl : 100000000 ≤ Real.log x) : |Chebyshev.theta x - x| ≤ x / 2000000 := by
  let L := Real.log x
  have hL : 0 < L := lt_of_lt_of_le (by norm_num only) hl
  have hcut : (2657 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp L
    rw [Real.exp_log hx] at h
    linarith only [hl, h]
  have hθ := (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mp (ThetaLeeNosal.theta_lee_nosal_of_RH hRH hcut)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (le_trans (by norm_num only) hl)
  have hπ : (1 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
  have hquot : L * (L - Real.log L) / (8 * Real.pi) ≤ L ^ 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
    nlinarith only [mul_nonneg hL.le hlog, mul_le_mul_of_nonneg_left hπ (sq_nonneg L)]
  have hTaylor := Real.pow_div_factorial_le_exp (L / 2) (div_nonneg hL.le (by norm_num only)) 3
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hTaylor
  rw [Real.exp_half, Real.exp_log hx] at hTaylor
  have hsqrt : 2000000 * L ^ 2 ≤ Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_right hl (sq_nonneg L)
    nlinarith only [h, hTaylor, sq_nonneg L]
  refine hθ.trans ((mul_le_mul_of_nonneg_right hquot (Real.sqrt_nonneg x)).trans ?_)
  have h := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg x)
  nlinarith only [h, Real.sq_sqrt hx.le]

/-- At natural scales with logarithm at least `10^8`, the RH theta estimate
gives a weighted prime-count lower bound by assigning each prime weight `log z`. -/
theorem prime_count_log_lower_at (hRH : RiemannHypothesis) {z : ℕ} (hz : 0 < z)
    (hl : 100000000 ≤ Real.log z) :
    (1 - 1 / 1000000 : ℝ) * z ≤ (Nat.primeCounting z : ℝ) * Real.log z := by
  have h := (abs_le.mp (theta_relative_error_at hRH (Nat.cast_pos.mpr hz) hl)).1
  exact
    (show (1 - 1 / 1000000 : ℝ) * z ≤ Chebyshev.theta z by
          linarith only [h, Nat.cast_nonneg (α := ℝ) z]).trans
      (Chebyshev.theta_le_pi_mul_log z)

/-- Under RH, for natural scales with logarithm at least `10^19`, the
weighted prime count is at most `(1 + 1/100000) * z`. Split the primes
at `exp((1 - 1/1000000) * log z)` and absorb the small-prime term by Taylor. -/
theorem prime_count_log_upper_at (hRH : RiemannHypothesis) {z : ℕ} (hz : 0 < z)
    (hl : 10000000000000000000 ≤ Real.log z) :
    (Nat.primeCounting z : ℝ) * Real.log z ≤ (1 + 1 / 100000 : ℝ) * z := by
  let L := Real.log (z : ℝ)
  let ε : ℝ := 1 / 1000000
  let y := Real.exp ((1 - ε) * L)
  have hz₀ : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hL : 0 < L := lt_of_lt_of_le (by norm_num only) hl
  have hy : 1 < y := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num only [ε]) hL)
  have he : y * Real.exp (ε * L) = z := by
    dsimp only [y]
    rw [← Real.exp_add, show (1 - ε) * L + ε * L = L by ring, Real.exp_log hz₀]
  have hyz : y ≤ z := by
    rw [← he]
    exact
      le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num only [ε]) hL.le))
  have hsmall : y * L ≤ ε * z := by
    have hTaylor :=
      Real.pow_div_factorial_le_exp (ε * L) (mul_nonneg (by norm_num only [ε]) hL.le) 2
    norm_num only [ε, Nat.factorial, Nat.cast_ofNat] at hTaylor
    have h := mul_le_mul_of_nonneg_right hl hL.le
    have hbound : L ≤ ε * Real.exp (ε * L) := by
      dsimp only [ε]
      nlinarith only [h, hTaylor, hL.le]
    rw [← he]
    simpa only [mul_left_comm ε y, ← mul_assoc] using
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
  have htheta :=
    (abs_le.mp
        (theta_relative_error_at hRH hz₀
          ((by norm_num only : (100000000 : ℝ) ≤ 10000000000000000000).trans hl))).2
  have hlarge : Chebyshev.theta z / Real.log y * L ≤ (1 + 1 / 200000 : ℝ) * z := by
    change Chebyshev.theta z / Real.log (Real.exp ((1 - ε) * L)) * L ≤ _
    rw [Real.log_exp, mul_comm _ L, ← mul_div_assoc,
      div_le_iff₀ (mul_pos (by norm_num only [ε]) hL)]
    have h := mul_le_mul_of_nonneg_right htheta hL.le
    dsimp only [ε]
    nlinarith only [h, mul_nonneg hz₀.le hL.le]
  refine (mul_le_mul_of_nonneg_right (prime_count_le_split hy hyz) hL.le).trans ?_
  rw [add_mul]
  dsimp only [ε] at hsmall
  linarith only [hsmall, hlarge, hz₀.le]

/-- For real cutoffs above `2^24`, RH supplies the principal contribution
needed in a uniform progression estimate. The principal primitive character
has conductor one, so its Mangoldt sum is the Chebyshev psi function. -/
private theorem primitive_principal_error (hRH : RiemannHypothesis) {d : ℕ} [NeZero d]
    (hp : (1 : DirichletCharacter ℂ d).IsPrimitive) {y : ℝ} (hy : 2 ^ 24 ≤ y) :
    ‖Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ d) - (y : ℂ)‖ ≤
      2 * Real.sqrt y * Real.log y ^ 2 := by
  have hd : (1 : ℕ) = d :=
    (DirichletCharacter.conductor_one (R := ℂ) (n := d)).symm.trans
      ((DirichletCharacter.isPrimitive_def (1 : DirichletCharacter ℂ d)).mp hp)
  subst d
  have he :
    Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ 1) = (Chebyshev.psi y : ℂ) := by
    unfold Arithmetic.characterMangoldtSum Chebyshev.psi
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hy₀ := (by norm_num only : (0 : ℝ) < 2 ^ 24).trans_le hy
  have h :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hy₀)).mp
      (Arithmetic.psi_lee_nosal_of_RH hRH ((by norm_num only : (101 : ℝ) ≤ 2 ^ 24).trans hy))
  have hl₁ : (1 : ℝ) ≤ Real.log y := by
    have h := Real.log_le_log (by norm_num only : (0 : ℝ) < 2 ^ 24) hy
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  have hn :=
    mul_le_mul_of_nonneg_left (sub_le_self (Real.log y) (Real.log_nonneg hl₁))
      (zero_le_one.trans hl₁)
  have hπ : (1 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
  have hupper := div_le_self (sq_nonneg (Real.log y)) hπ
  have hsq : Real.log y * (Real.log y - Real.log (Real.log y)) ≤ Real.log y ^ 2 := by
    simpa only [pow_two] using hn
  have hb :=
    mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hsq (mul_nonneg (by norm_num only) Real.pi_pos.le)).trans hupper)
      (Real.sqrt_nonneg y)
  nlinarith only [h, hb, mul_nonneg (Real.sqrt_nonneg y) (sq_nonneg (Real.log y))]

/-- Under RH, only the nonprincipal primitive sums are needed to obtain
the coefficient-three progression error. Each missing Euler prime costs
at most `log y`, and their total is absorbed by one unit of the error scale. -/
theorem explicit_psi_of_nonprincipal_bounds (hRH : RiemannHypothesis) (y : ℝ) (hy : 2 ^ 24 ≤ y)
    (q a : ℕ) (hq₀ : 0 < q) (hqy : (q : ℝ) ≤ y) (ha : a.Coprime q)
    (hχ :
      ∀ d : ℕ,
        d ∣ q →
          ∀ χ : DirichletCharacter ℂ d,
            χ.IsPrimitive →
              χ ≠ 1 → ‖Arithmetic.characterMangoldtSum y χ‖ ≤ 2 * Real.sqrt y * Real.log y ^ 2) :
    |psiInProgression y q a - y / (q.totient : ℝ)| ≤ 3 * Real.sqrt y * Real.log y ^ 2 := by
  classical
  have hy₁ : (1 : ℝ) ≤ y := (by norm_num only : (1 : ℝ) ≤ 2 ^ 24).trans hy
  have hs :=
    psi_error_le_of_primitive_errors hq₀ ha hy₁ (R := 2 * Real.sqrt y * Real.log y ^ 2)
      (fun d hd χ hp ↦ by
        by_cases h : χ = 1
        · subst χ
          let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hq₀).ne'⟩
          rw [ite_eq_left rfl]
          exact primitive_principal_error hRH hp hy
        · rw [ite_eq_right h, sub_zero]
          exact hχ d hd χ hp h)
  have hqcast : (0 : ℝ) < q := Nat.cast_pos.mpr hq₀
  have hl₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog := Real.log_le_log hqcast hqy
  have hcard := DirichletL.card_primeFactors_le_log_div_log_two hq₀
  have hc : (q.primeFactors.card : ℝ) ≤ 2 * Real.log y := by
    have h := (le_div_iff₀ (show 0 < Real.log 2 by linarith only [hl₂])).mp hcard
    nlinarith only [h, hlog,
      mul_nonneg (Nat.cast_nonneg q.primeFactors.card : (0 : ℝ) ≤ _) (sub_nonneg.mpr hl₂)]
  have hroot := Real.sqrt_le_sqrt hy
  rw [show (2 : ℝ) ^ 24 = 4096 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)] at hroot
  have htwice : (2 : ℝ) ≤ Real.sqrt y := (by norm_num only : (2 : ℝ) ≤ 4096).trans hroot
  have hcost := mul_le_mul_of_nonneg_right hc (Real.log_nonneg hy₁)
  have hscale := mul_le_mul_of_nonneg_right htwice (sq_nonneg (Real.log y))
  exact hs.trans (by nlinarith only [hcost, hscale])

/-- GRH supplies the coefficient-three progression error above `2^24`
for every reduced residue class of a positive modulus up to the cutoff.
The nonprincipal primitive sums use the short-interval zero formula. -/
theorem explicit_psi_pos_of_GRH (hg : GRH.GeneralizedRiemannHypothesis) (y : ℝ) (hy : 2 ^ 24 ≤ y)
    (q a : ℕ) (hq₀ : 0 < q) (hqy : (q : ℝ) ≤ y) (ha : a.Coprime q) :
    |psiInProgression y q a - y / (q.totient : ℝ)| ≤ 3 * Real.sqrt y * Real.log y ^ 2 := by
  apply explicit_psi_of_nonprincipal_bounds hg.riemann y hy q a hq₀ hqy ha
  intro d hd χ hp hne
  have hd₀ := Nat.pos_of_dvd_of_pos hd hq₀
  let : NeZero d := ⟨hd₀.ne'⟩
  have hd₁ : 2 ≤ d := by
    by_contra! h
    have he : d = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h) hd₀
    subst d
    exact hne (Subsingleton.elim _ _)
  exact
    DirichletL.characterMangoldt_le_two_GRH hd₁ hg hp hne hy
      ((Nat.cast_le.mpr (Nat.le_of_dvd hq₀ hd)).trans hqy)

/-- The coefficient-three progression error restricted to moduli at least
three gives the input used by the explicit narrow theta estimate. -/
theorem explicit_psi_of_GRH (hg : GRH.GeneralizedRiemannHypothesis) (y : ℝ) (hy : 2 ^ 24 ≤ y)
    (q a : ℕ) (hq : 3 ≤ q) (hqy : (q : ℝ) ≤ y) (ha : a.Coprime q) :
    |psiInProgression y q a - y / (q.totient : ℝ)| ≤ 3 * Real.sqrt y * Real.log y ^ 2 :=
  explicit_psi_pos_of_GRH hg y hy q a ((by decide : 0 < 3).trans_le hq) hqy ha

/-- Under GRH the uniform half-main-term theta lower bound holds eventually
at each fixed distribution exponent below one half, including modulus one. -/
theorem eventually_theta_of_GRH (hg : GRH.GeneralizedRiemannHypothesis) {α : ℝ} (hα : α < 1 / 2) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ q a : ℕ,
        0 < q →
          (q : ℝ) ≤ y ^ α →
          a.Coprime q → y / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal y q a := by
  apply eventually_theta_of_psi_error (A := 3) (by norm_num only) hα
  filter_upwards [Filter.eventually_ge_atTop ((2 : ℝ) ^ 24)] with y hy
  intro q a hq hqy ha
  have hy₁ := (by norm_num only : (1 : ℝ) ≤ 2 ^ 24).trans hy
  have hqy' :=
    hqy.trans
      ((Real.rpow_le_rpow_of_exponent_le hy₁ (show α ≤ 1 by linarith only [hα])).trans_eq
        (Real.rpow_one _))
  have he := explicit_psi_pos_of_GRH hg y hy q a hq hqy' ha
  have hl := Real.log_nonneg hy₁
  exact
    he.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (le_add_of_nonneg_left zero_le_one) 2)
        (mul_nonneg (by norm_num only) (Real.sqrt_nonneg y)))

/-- Under GRH, every positive rate below the entropy of the selected fraction yields
squarefree seed moduli for all sufficiently large admissible seed counts. Their prime
factors exceed the trimming cutoff and their Carmichael function divides the shared
quotient times the primorial. -/
theorem eventually_seed_modulus_GRH (hg : GRH.GeneralizedRiemannHypothesis) {r b θ η : ℝ} {C : ℕ}
    (hC : 0 < C) (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b) (hbe : b < seedEntropy r) (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) (hη : 0 < η) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp ((r / θ + η) * (z : ℝ))
        let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
        ∀ t : ℕ,
          t₀ ≤ t →
            (t : ℝ) ≤ Real.exp (b * ((z : ℝ) / Real.log z)) →
            ∃ k L : ℕ,
              0 < k ∧
                k ≤ ⌈X ^ (1 - θ)⌉₊ ∧
                Squarefree L ∧
                t ≤ 2 * L.primeFactors.card ∧
                L.primeFactors.card ≤ t ∧
                (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                ArithmeticFunction.carmichael L ∣ k * N ∧
                ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (eventually_theta_of_GRH hg hθ')
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (eventually_primeCounting_mul_le_half C hC)
  refine ⟨max 1 t₀, ?_⟩
  filter_upwards [eventually_shared_seed_primes hr hr₁ hb hbe hθ (by linarith only [hθ']) hη
      hY] with
    z hseed
  dsimp only at hseed ⊢
  intro t ht htarget
  exact
    seed_modulus_at hC ((le_max_left 1 t₀).trans ht) (ht₀ t ((le_max_right 1 t₀).trans ht))
      (hseed t htarget)

/-- Every coefficient above the golden-ratio threshold admits a GRH seed modulus
with both a strict seed-count margin and a strict size margin at the same scale. -/
theorem exists_seed_modulus_scale_GRH (hg : GRH.GeneralizedRiemannHypothesis) {A : ℝ} {C : ℕ}
    (hC : 0 < C) (hA : 1 / Real.log Real.goldenRatio < A) :
    ∃ r b θ η K : ℝ,
      r ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        0 < θ ∧
          θ < 1 / 2 ∧
            0 < η ∧
              0 < b ∧
                0 < K ∧
                  1 < b * K ∧
                    (1 + (1 - θ) * (r / θ + η)) * K < A ∧
                      ∃ t₀ : ℕ,
                        ∀ᶠ z : ℕ in Filter.atTop,
                          let X := Real.exp ((r / θ + η) * (z : ℝ))
                          let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
                          ∀ t : ℕ,
                            t₀ ≤ t →
                              (t : ℝ) ≤ Real.exp (b * ((z : ℝ) / Real.log z)) →
                              ∃ k L : ℕ,
                                0 < k ∧
                                  k ≤ ⌈X ^ (1 - θ)⌉₊ ∧
                                  Squarefree L ∧
                                  t ≤ 2 * L.primeFactors.card ∧
                                  L.primeFactors.card ≤ t ∧
                                  (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                                  ArithmeticFunction.carmichael L ∣ k * N ∧
                                  ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  obtain ⟨r, hr, θ, α, η, K, ht, ht', hα, hα', hη, hlow, hhigh⟩ := exists_grh_seed_parameters hA
  have hr₁ : r < 1 := hr.2.trans (by norm_num only)
  have he : 0 < seedEntropy r := by
    unfold seedEntropy
    exact
      neg_pos.mpr
        (add_neg (mul_neg_of_pos_of_neg hr.1 (Real.log_neg hr.1 hr₁))
          (mul_neg_of_pos_of_neg (sub_pos.mpr hr₁)
            (Real.log_neg (sub_pos.mpr hr₁) (sub_lt_self _ hr.1))))
  have hb := mul_pos hα he
  exact
    ⟨r, α * seedEntropy r, θ, η, K, hr, ht, ht', hη, hb,
      pos_of_mul_pos_right (zero_lt_one.trans hlow) hb.le, hlow, hhigh,
      eventually_seed_modulus_GRH hg hC hr.1 hr₁ hb (mul_lt_of_lt_one_left he hα') ht ht' hη⟩

/-- At any GRH distribution exponent below one half, the seed modulus has both
the concentration bound and enough fixed-factor divisors for the second-stage sieve. -/
theorem eventually_second_stage_GRH (hg : GRH.GeneralizedRiemannHypothesis) {r b θ η ε : ℝ} {C : ℕ}
    (hC : 0 < C) (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b) (hbe : b < seedEntropy r) (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp ((r / θ + η) * (z : ℝ))
        ∀ t : ℕ,
          t₀ ≤ t →
            (t : ℝ) ≤ Real.exp (b * ((z : ℝ) / Real.log z)) →
            ∃ L : ℕ,
              Squarefree L ∧
                t ≤ 2 * L.primeFactors.card ∧
                L.primeFactors.card ≤ t ∧
                (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
                (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
                  Real.exp ((1 + (1 - θ) * (r / θ + η) + ε) * (z : ℝ)) ∧
                (∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊) ∧
                ∀ s : ℕ, L.primeFactors.card.choose s ≤ (restrictedDivisors L (⌊X⌋₊ ^ s)).card := by
  obtain ⟨t₀, ht₀⟩ := eventually_seed_modulus_GRH hg hC hr hr₁ hb hbe hθ hθ' hη
  refine ⟨t₀, ?_⟩
  filter_upwards [ht₀,
    eventually_seed_concentration (b := b) (add_pos (div_pos hr hθ) hη).le
      (show 0 ≤ 1 - θ by linarith only [hθ']) hε] with
    z hm hc
  dsimp only at hm hc ⊢
  intro t ht hT
  obtain ⟨k, L, hk, hkX, hsq, hhalf, hcard, hrec, hd, hp⟩ := hm t ht hT
  refine
    ⟨L, hsq, hhalf, hcard, hrec,
      hc k L hk hkX hd hsq ((Nat.cast_le.mpr hcard).trans hT)
        (fun p h => (Nat.cast_le.mpr (hp p h).2).trans (Nat.floor_le (Real.exp_pos _).le)),
      hp, ?_⟩
  exact fun s => choose_le_seed_power_count hsq (fun p h => (hp p h).2)

/-- At logarithmic scale at least ten million the exponent gap
`1/2 - 4999/10000` absorbs the square-root logarithmic error.
The degree-eight lower bound for the exponential suffices. -/
private theorem distribution208_absorbs {L : ℝ} (hL : 10000000 ≤ L) :
    42 * L ^ 2 ≤ Real.exp (L / 10000) := by
  have hL₀ : 0 ≤ L := (by norm_num only : (0 : ℝ) ≤ 10000000).trans hL
  have h8 := Real.pow_div_factorial_le_exp (L / 10000) (div_nonneg hL₀ (by norm_num only)) 8
  have h6 := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 10000000) hL 6
  have h := mul_le_mul_of_nonneg_right h6 (sq_nonneg L)
  calc
    _ ≤ (L / 10000) ^ 8 / ((8 : ℕ).factorial : ℝ) := by
      norm_num only [Nat.factorial, Nat.cast_ofNat] at h ⊢
      nlinarith only [h, sq_nonneg L]
    _ ≤ _ := h8

/-- At every cutoff at least `exp(10000000)`, GRH gives the half-main-term
theta lower bound at distribution exponent `4999/10000`.
This is an explicit analytic starting point for the coefficient-2.08 construction. -/
theorem theta_at_distribution208 (hg : GRH.GeneralizedRiemannHypothesis) {y : ℝ}
    (hy : Real.exp 10000000 ≤ y) {q a : ℕ} (hq : 0 < q) (hmod : (q : ℝ) ≤ y ^ (4999 / 10000 : ℝ))
    (ha : a.Coprime q) : y / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal y q a := by
  have hy₀ := (Real.exp_pos _).trans_le hy
  have hL : 10000000 ≤ Real.log y := (Real.le_log_iff_exp_le hy₀).mpr hy
  have hy24 : 2 ^ 24 ≤ y := by
    apply (Real.log_le_log_iff (by norm_num only) hy₀).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [hL, Real.log_two_lt_d9]
  have hy₁ := (by norm_num only : (1 : ℝ) ≤ 2 ^ 24).trans hy24
  have hqy :=
    hmod.trans
      ((Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num only : (4999 / 10000 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hψ := abs_le.mp (explicit_psi_pos_of_GRH hg y hy24 q a hq hqy ha)
  have hθ := (psi_sub_thetaInProgression_bounds y q a hy₁).2
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφy := (Nat.cast_le.mpr (Nat.totient_le q)).trans hmod
  have h := mul_le_mul_of_nonneg_right (distribution208_absorbs hL) (Real.sqrt_nonneg y)
  rw [show Real.exp (Real.log y / 10000) = y ^ (1 / 10000 : ℝ) by
      rw [Real.rpow_def_of_pos hy₀]; congr 1; ring,
    Real.sqrt_eq_rpow, ← Real.rpow_add hy₀,
    show (1 / 10000 + 1 / 2 : ℝ) = 1 - 4999 / 10000 by norm_num only, Real.rpow_sub hy₀,
    Real.rpow_one] at h
  have hbudget := h.trans (div_le_div_of_nonneg_left hy₀.le hφ hφy)
  have hsq : (1 : ℝ) ≤ Real.log y ^ 2 :=
    one_le_pow₀ ((by norm_num only : (1 : ℝ) ≤ 10000000).trans hL)
  have hcost := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg y)
  rw [← Real.sqrt_eq_rpow] at hbudget
  have hhalf : y / (2 * (q.totient : ℝ)) = (y / (q.totient : ℝ)) / 2 := by
    rw [div_div, mul_comm (q.totient : ℝ)]
  rw [hhalf]
  nlinarith only [hψ.1, hθ, hbudget, hcost]

/-- Under GRH, at primorial scales `z ≥ 4` with `log z ≥ 10^19`, the
three-eighths divisor count and the progression theta bound give seed primes
at one quotient for every target up to the stated exponential. -/
theorem eighths_seed_primes_at_GRH (hg : GRH.GeneralizedRiemannHypothesis) {z : ℕ} (hz : 4 ≤ z)
    (hl : 10000000000000000000 ≤ Real.log z) :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∀ T : ℕ,
      (T : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z)) →
        ∃ k : ℕ,
          0 < k ∧
            k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
            ∃ P : Finset ℕ,
              T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊X⌋₊ ∧ ∃ d, d ∣ N ∧ p = d * k + 1 := by
  have hzpos : 0 < z := (by decide : 0 < 4).trans_le hz
  have hz₀ : (0 : ℝ) < z := Nat.cast_pos.mpr hzpos
  have hl' : (100000000 : ℝ) ≤ Real.log z :=
    (by norm_num only : (100000000 : ℝ) ≤ 10000000000000000000).trans hl
  have hlarge : Real.log z ≤ (z : ℝ) := (Real.log_le_sub_one_of_pos hz₀).trans (by linarith only)
  have hcut :
    Real.exp 10000000 ≤
      Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ)) ^ (1 - 4999 / 10000 : ℝ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_le_exp]
    linarith only [hl, hlarge]
  refine
    eighths_seed_primes_at hz (le_trans (by norm_num only) hl') hcut
      (fun y hy d a hd hmod ha ↦ theta_at_distribution208 hg hy hd hmod ha) ?_
  · apply eighths_count_margin_at ((by decide : 2 ≤ 4).trans hz)
    let H := seedEntropy (3 / 8)
    have hH : 0 < H := (by norm_num only : (0 : ℝ) < 1323 / 2000).trans seedEntropy_three_eighths
    have hupper := prime_count_log_upper_at hg.riemann hzpos hl
    have hlower := prime_count_log_lower_at hg.riemann hzpos hl'
    apply eighths_entropy_at hz
    · exact hupper.trans (by nlinarith only [hz₀.le])
    · have hcancel : H / 100000 / (2 * H) = 1 / 200000 := by
        rw [div_mul_eq_div_div, div_right_comm (H / 100000), div_right_comm H 100000 H,
          div_self hH.ne']
        norm_num only
      rw [show seedEntropy (3 / 8) = H from rfl, hcancel]
      exact
        (by nlinarith only [hz₀.le] : (1 - 1 / 200000 : ℝ) * z ≤ (1 - 1 / 1000000 : ℝ) * z).trans
          hlower
    · have hTaylor :=
        Real.pow_div_factorial_le_exp (Real.log z)
          (zero_le_one.trans (le_trans (by norm_num only) hl')) 3
      norm_num only [Nat.factorial, Nat.cast_ofNat, Real.exp_log hz₀] at hTaylor
      have h := mul_le_mul_of_nonneg_right hl' (sq_nonneg (Real.log z))
      have herr : Real.log z ^ 2 ≤ (1 / 10000000 : ℝ) * z := by
        nlinarith only [h, hTaylor, sq_nonneg (Real.log z)]
      refine herr.trans (mul_le_mul_of_nonneg_right ?_ hz₀.le)
      change (1 / 10000000 : ℝ) ≤ H / 100000 / (2 * (8 * H + 2))
      apply (le_div_iff₀ (show 0 < 2 * (8 * H + 2) by linarith only [hH])).mpr
      change _ ≤ seedEntropy (3 / 8) / 100000
      dsimp only [H]
      linarith only [seedEntropy_three_eighths]

/-- At the indicated cutoff, the RH upper bound on the weighted prime count
shows that at most half the sample size is lost by discarding primes at most `C*t`. -/
theorem seed_cutoff_count_at_RH (hRH : RiemannHypothesis) {C t : ℕ} (hC : 0 < C) (ht : 0 < t)
    (hl : 10000000000000000000 ≤ Real.log (C * t : ℕ))
    (hCLog : 4 * (C : ℝ) ≤ Real.log (C * t : ℕ)) : 2 * Nat.primeCounting (C * t) ≤ t := by
  have hlogpos : 0 < Real.log (C * t : ℕ) := lt_of_lt_of_le (by norm_num only) hl
  have hcount :
    (Nat.primeCounting (C * t) : ℝ) * Real.log (C * t : ℕ) ≤ (1 + 1 / 100000 : ℝ) * ((C : ℝ) * t) :=
    (prime_count_log_upper_at hRH (Nat.mul_pos hC ht) hl).trans_eq
      (congrArg ((1 + 1 / 100000 : ℝ) * ·) (Nat.cast_mul C t))
  have h := mul_le_mul_of_nonneg_right hCLog (Nat.cast_nonneg t)
  have hnonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) t)
  have hle : (2 * (Nat.primeCounting (C * t) : ℝ)) ≤ t :=
    le_of_mul_le_mul_right (by nlinarith only [h, hcount, hnonneg]) hlogpos
  exact_mod_cast hle

/-- Under GRH, a primorial scale and a seed cutoff satisfying the displayed log
bounds yield a squarefree auxiliary modulus for every positive sample size
within the exponential seed-prime budget. -/
theorem eighths_seed_modulus_at_GRH (hg : GRH.GeneralizedRiemannHypothesis) {z C t : ℕ} (hz : 4 ≤ z)
    (hC : 0 < C) (ht : 0 < t) (hzLog : 10000000000000000000 ≤ Real.log z)
    (htLog : 10000000000000000000 ≤ Real.log (C * t : ℕ))
    (hCLog : 4 * (C : ℝ) ≤ Real.log (C * t : ℕ))
    (htarget :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      (t : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z))) :
      let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      ∃ k L : ℕ,
      0 < k ∧
        k ≤ ⌈X ^ (1 - 4999 / 10000 : ℝ)⌉₊ ∧
        Squarefree L ∧
        t ≤ 2 * L.primeFactors.card ∧
        L.primeFactors.card ≤ t ∧
        (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
        ArithmeticFunction.carmichael L ∣ k * N ∧ ∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊ := by
  exact
    eighths_seed_modulus_at hC ht (seed_cutoff_count_at_RH hg.riemann hC ht htLog hCLog)
      (eighths_seed_primes_at_GRH hg hz hzLog t htarget)

/-- Under GRH, the explicit seed-modulus cutoffs also give the divisor counts
and the concentration bound for the second stage, with slack `1/300000`. -/
theorem eighths_second_stage_at_GRH (hg : GRH.GeneralizedRiemannHypothesis) {z C t : ℕ} (hz : 4 ≤ z)
    (hC : 0 < C) (ht : 0 < t) (hzLog : 10000000000000000000 ≤ Real.log z)
    (htLog : 10000000000000000000 ≤ Real.log (C * t : ℕ))
    (hCLog : 4 * (C : ℝ) ≤ Real.log (C * t : ℕ))
    (htarget :
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      (t : ℝ) ≤ Real.exp ((β / (52 / 25) + 1 / 20000) * (z / Real.log z))) :
      let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
      let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
      ∃ L : ℕ,
      Squarefree L ∧
        t ≤ 2 * L.primeFactors.card ∧
        L.primeFactors.card ≤ t ∧
        (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
        (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
          Real.exp ((β + 1 / 300000) * (z : ℝ)) ∧
        (∀ p ∈ L.primeFactors, C * t < p ∧ p ≤ ⌊X⌋₊) ∧
        ∀ s : ℕ, L.primeFactors.card.choose s ≤ (restrictedDivisors L (⌊X⌋₊ ^ s)).card := by
  refine
    eighths_second_stage_data_at htarget
      (eighths_seed_modulus_at_GRH hg hz hC ht hzLog htLog hCLog htarget) ?_
  have hz₀ : (0 : ℝ) < z := Nat.cast_pos.mpr ((by decide : 0 < 4).trans_le hz)
  have hlarge : Real.log z ≤ (z : ℝ) := (Real.log_le_sub_one_of_pos hz₀).trans (by linarith only)
  have hl : (100000000 : ℝ) ≤ Real.log z :=
    (by norm_num only : (100000000 : ℝ) ≤ 10000000000000000000).trans hzLog
  refine
    eighths_carmichael_log_product_at (ε := 1 / 300000) (by norm_num only)
      ((by decide : 1 ≤ 4).trans hz) ?_ ?_ ?_ ?_
  · linarith only [hlarge, hl]
  · rw [log_primorial_eq_theta]
    have hθ := (abs_le.mp (theta_relative_error_at hg.riemann hz₀ hl)).2
    linarith only [hθ, hz₀.le]
  · apply max_le
    · linarith only [hl]
    · linarith only [hl]
  · have hTaylor :=
      Real.pow_div_factorial_le_exp (Real.log z)
        (zero_le_one.trans (le_trans (by norm_num only) hl)) 3
    norm_num only [Nat.factorial, Nat.cast_ofNat, Real.exp_log hz₀] at hTaylor
    have h := mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log z))
    nlinarith only [h, hTaylor, sq_nonneg (Real.log z)]

/-- Under GRH, the modulus-four theta bound applies at every fifth-power
scale `u ≥ exp(10^7)`. Its logarithm absorbs the fixed factor four. -/
theorem theta_four_fifth_power_GRH (hg : GRH.GeneralizedRiemannHypothesis) {u : ℕ}
    (hu : Real.exp 10000000 ≤ (u : ℝ)) :
    ∀ d a : ℕ,
      0 < d →
        d ≤ u ^ 2 →
        a.Coprime (d * 4) →
        ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
          thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4) a := by
  have hu₀ := (Real.exp_pos _).trans_le hu
  have huLog := (Real.le_log_iff_exp_le hu₀).mpr hu
  have hfour : (4 : ℝ) ≤ (u : ℝ) ^ (5 * (4999 / 10000 : ℝ) - 2) := by
    rw [Real.rpow_def_of_pos hu₀, ← Real.log_le_log_iff (by norm_num only) (Real.exp_pos _),
      Real.log_exp, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only, Real.log_pow, Nat.cast_ofNat]
    linarith only [huLog, Real.log_two_lt_d9]
  have hmax : max 1 (Real.exp 10000000) ≤ (u : ℝ) :=
    max_le ((Real.one_le_exp (by norm_num only)).trans hu) hu
  exact
    theta_four_fifth_power_at (by norm_num only) hfour hmax
      (fun y hy d a hd hmod ha ↦ theta_at_distribution208 hg hy hd hmod ha)

/-- For general seed rates under GRH, the two-stage sieve produces primes congruent
to three modulo four as soon as the binomial count covers the requested targets. -/
theorem eventually_two_stage_sieve_GRH (hg : GRH.GeneralizedRiemannHypothesis) {r b θ η ε B : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b) (hbe : b < seedEntropy r) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ t₀ : ℕ,
      ∀ᶠ z : ℕ in Filter.atTop,
        let x := ⌊Real.exp ((r / θ + η) * (z : ℝ))⌋₊
        let R := Real.exp ((1 + (1 - θ) * (r / θ + η) + ε) * (z : ℝ))
        ∀ t s : ℕ,
          t₀ ≤ t →
            2 ≤ s →
              (t : ℝ) ≤ Real.exp (b * (z / Real.log z)) →
                let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
                (∀ M T q : ℕ,
                    t ≤ 2 * M →
                      (T : ℝ) ≤ Real.exp (B * s) →
                      (q : ℝ) ≤ Real.exp (B * s) →
                      16 * (T : ℝ) * Real.log ((u ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < (M.choose s : ℝ)) →
                  ∀ T q : ℕ,
                    (T : ℝ) ≤ Real.exp (B * s) →
                      (q : ℝ) ≤ Real.exp (B * s) →
                      ∃ L,
                        2 < L ∧
                          3 ≤ ArithmeticFunction.carmichael L ∧
                          (∀ p ∈ L.primeFactors, p ≤ x) ∧
                          (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ R ∧
                          ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
                            ∃ P : Finset ℕ,
                              T < P.card ∧
                                ∀ p ∈ P,
                                  Nat.Prime p ∧
                                    p ≤ u ^ 5 ∧
                                    p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  obtain ⟨t₀, hm⟩ := eventually_second_stage_GRH hg (C := 60) (by decide) hr hr₁ hb hbe hθ hθ' hη hε
  have hx :=
    tendsto_nat_floor_atTop.comp
      (Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (add_pos (div_pos hr hθ) hη)))
  refine ⟨max 2 t₀, ?_⟩
  filter_upwards [hm, hx.eventually_ge_atTop (2 ^ 56),
    hx.eventually_ge_atTop ⌈Real.exp 10000000⌉₊] with z hm hx₁ hx₂
  dsimp only at hm ⊢
  intro t s ht hs hT hmargin
  obtain ⟨L, hsq, hhalf, _, hrec, hc, hp, _⟩ := hm t ((le_max_right _ _).trans ht) hT
  apply
    two_stage_primes_at hx₁ hs ((le_max_left _ _).trans ht) ⟨L, hsq, hhalf, hrec, hc, hp⟩ _ hmargin
  exact fun u hu =>
    theta_four_fifth_power_GRH hg ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hx₂.trans hu)))

/-- Under GRH, two distinct positive rates below entropy give the second-stage primes
at every fixed nonnegative target exponent. The larger rate counts seed factors and
the smaller rate selects factors, absorbing the sieve loss. -/
theorem eventually_two_stage_primes_GRH (hg : GRH.GeneralizedRiemannHypothesis) {r b θ η ε B : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hb : 0 < b) (hbe : b < seedEntropy r) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hη : 0 < η) (hε : 0 < ε) (hB : 0 ≤ B) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let x := ⌊Real.exp ((r / θ + η) * (z : ℝ))⌋₊
      let R := Real.exp ((1 + (1 - θ) * (r / θ + η) + ε) * (z : ℝ))
      let s := ⌊Real.exp (b * ((z : ℝ) / Real.log z))⌋₊
      let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
      ∀ T q : ℕ,
        (T : ℝ) ≤ Real.exp (B * s) →
          (q : ℝ) ≤ Real.exp (B * s) →
          ∃ L,
            2 < L ∧
              3 ≤ ArithmeticFunction.carmichael L ∧
              (∀ p ∈ L.primeFactors, p ≤ x) ∧
              (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤ R ∧
              ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
                ∃ P : Finset ℕ,
                  T < P.card ∧
                    ∀ p ∈ P,
                      Nat.Prime p ∧
                        p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  obtain ⟨a, hba, ha⟩ := exists_between hbe
  obtain ⟨t₀, ht⟩ :=
    eventually_two_stage_sieve_GRH (B := B) hg hr hr₁ (hb.trans hba) ha hθ hθ' hη hε
  filter_upwards [ht, eventually_seed_sieve_margin (add_pos (div_pos hr hθ) hη).le hb hba hB,
    eventually_floor_exp_scale_ge (hb.trans hba), eventually_floor_exp_scale_ge hb,
    Filter.eventually_ge_atTop (max t₀ 2)] with z ht hm hza hzb hz
  dsimp only at ht hm ⊢
  exact
    ht _ _ (((le_max_left _ _).trans hz).trans hza) (((le_max_right _ _).trans hz).trans hzb)
      (Nat.floor_le (Real.exp_pos _).le) hm

/-- At a fixed primorial scale under GRH, the explicit seed and theta estimates
supply both stages at the indicated logarithmic cutoff for `0 ≤ B ≤ 3`. -/
theorem eighths_two_stage_at_GRH (hg : GRH.GeneralizedRiemannHypothesis) {B : ℝ} {z : ℕ}
    (hB : 0 ≤ B) (hB₃ : B ≤ 3) (hz : 5 ≤ z) (hzLog : 10000000000000000000 ≤ Real.log z) :
    let w := (z : ℝ) / Real.log z
    let β := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
    let s := ⌊Real.exp ((β / (52 / 25) + 1 / 40000) * w)⌋₊
    let x := ⌊Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))⌋₊
    let u := ⌈Real.sqrt (x : ℝ)⌉₊ ^ s
    ∀ T q : ℕ,
      (T : ℝ) ≤ Real.exp (B * s) →
        (q : ℝ) ≤ Real.exp (B * s) →
        ∃ L,
          2 < L ∧
            3 ≤ ArithmeticFunction.carmichael L ∧
            (∀ p ∈ L.primeFactors, p ≤ x) ∧
            (ArithmeticFunction.carmichael L : ℝ) * Real.log (L : ℝ) ≤
              Real.exp ((β + 1 / 300000) * (z : ℝ)) ∧
            ∃ k ∈ positiveCoprimeParameters L (u ^ 3),
              ∃ P : Finset ℕ,
                T < P.card ∧
                  ∀ p ∈ P,
                    Nat.Prime p ∧
                      p ≤ u ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ u ^ 2 ∧ p = d * k + 1 := by
  let β : ℝ := 1 + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000)
  let A := β / (52 / 25) + 1 / 20000
  let b := β / (52 / 25) + 1 / 40000
  let X := Real.exp ((3750 / 4999 + 1 / 100000) * (z : ℝ))
  let t := ⌊Real.exp (A * (z / Real.log z))⌋₊
  have hz₂ := (by decide : 2 ≤ 5).trans hz
  have hz₀ : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le hz₂)
  have hl : (100000000 : ℝ) ≤ Real.log z :=
    (by norm_num only : (100000000 : ℝ) ≤ 10000000000000000000).trans hzLog
  have hsq := eighths_log_sq_at (Nat.zero_lt_two.trans_le hz₂) hl
  have habs {r : ℝ} (hr : 1 / 10000000 ≤ r) := hsq.trans (mul_le_mul_of_nonneg_right hr hz₀.le)
  have ht := floor_exp_scale_ge_at hz₂ (habs (show 1 / 10000000 ≤ A by norm_num only [A, β]))
  have hs := floor_exp_scale_ge_at hz₂ (habs (show 1 / 10000000 ≤ b by norm_num only [b, β]))
  have ht₂ := hz₂.trans ht
  have hs₂ := hz₂.trans hs
  have htz : (z : ℝ) ≤ (60 * t : ℕ) := by
    exact_mod_cast ht.trans (Nat.le_mul_of_pos_left t (by decide : 0 < 60))
  have htLog := hzLog.trans (Real.log_le_log hz₀ htz)
  have hxExp : Real.exp (10000000 + 1) ≤ X := by
    apply Real.exp_le_exp.mpr
    have h := Real.log_le_sub_one_of_pos hz₀
    linarith only [hzLog, h]
  have hxLog : Real.exp 10000000 ≤ (⌊X⌋₊ : ℕ) := by
    rw [Real.exp_add] at hxExp
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 : ℝ)) (Real.exp_pos 10000000).le
    have hpos := Real.one_le_exp (by norm_num only : (0 : ℝ) ≤ 10000000)
    have hround := Nat.lt_floor_add_one X
    linarith only [hxExp, h, hpos, hround]
  have hpow : (2 : ℝ) ^ 56 ≤ Real.exp 10000000 := by
    rw [← Real.log_le_log_iff (by norm_num only) (Real.exp_pos _), Real.log_exp, Real.log_pow,
      Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hx₅₆ : 2 ^ 56 ≤ ⌊X⌋₊ := by exact_mod_cast hpow.trans hxLog
  have hmargin := eighths_sieve_margin_at hB hB₃ hz hl
  refine
    eighths_two_stage_primes_at hx₅₆ hs₂ ht₂ ?_
      (fun u hu ↦ theta_four_fifth_power_GRH hg (hxLog.trans (by exact_mod_cast hu))) hmargin
  obtain ⟨L, hsq, hhalf, _, hrec, hconc, hp, _⟩ :=
    eighths_second_stage_at_GRH hg ((by decide : 4 ≤ 5).trans hz) (by decide : 0 < 60)
      ((by decide : 0 < 2).trans_le ht₂) hzLog htLog
      ((by norm_num only : (4 : ℝ) * (60 : ℕ) ≤ 10000000000000000000).trans htLog)
      (Nat.floor_le (Real.exp_pos _).le)
  exact ⟨L, hsq, hhalf, hrec, hconc, hp⟩

/-- The modulus-dependent remainder in Ernvall-Hytönen and Palojärvi's
Theorem 3 (arXiv:2003.01925), with the three cutoffs on natural moduli. -/
noncomputable def ehpPsiRemainder (q : ℕ) : ℝ :=
  let t := Real.log (q : ℝ)
  if q < 400000 then 0.014 * Real.sqrt q * t + 0.034 * Real.sqrt q + 3.679 * t + 263.886
  else
    if q < 10 ^ 29 then 1.858 * t ^ 2 + 3.679 * t + 104.626
    else (0.297 * Real.log t + 0.603) * t ^ 2 + 3.679 * t + 104.626

/-- The explicit upper bound for the progression psi error in Theorem 3 of
arXiv:2003.01925. The cutoff is real and the modulus is natural. -/
noncomputable def ehpPsiError (y : ℝ) (q : ℕ) : ℝ :=
  let l := Real.log y
  let t := Real.log (q : ℝ)
  let s := Real.sqrt y
  (1 / (8 * Real.pi * q.totient) + 1 / (6 * Real.pi)) * s * l ^ 2 + (0.184 * t + 8.250) * s * l +
    (5.314 * t + 124.318) * s +
    (5.048 * t ^ 2 + 109.573 * t + 725.316) * (s / l) +
    (2.015 * t + 0.5) * l +
    ehpPsiRemainder q

/-- For `l ≥ 16` and `0 ≤ t ≤ l`, the three lower-order square-root terms
in the explicit psi bound together cost at most `5/2 * s * l^2`. -/
private theorem ehp_sqrt_terms_le {l t s : ℝ} (hl : 16 ≤ l) (ht : 0 ≤ t) (htl : t ≤ l)
    (hs : 0 ≤ s) :
    (0.184 * t + 8.250) * s * l + (5.314 * t + 124.318) * s +
        (5.048 * t ^ 2 + 109.573 * t + 725.316) * (s / l) ≤
      (5 / 2 : ℝ) * s * l ^ 2 := by
  have hl₀ : 0 < l := (by norm_num only : (0 : ℝ) < 16).trans_le hl
  have h₁ : (0.184 * t + 8.250) ≤ 0.7 * l := by linarith only [hl, htl]
  have h₂ : (5.314 * t + 124.318) ≤ 0.82 * l ^ 2 := by
    nlinarith only [hl, htl, mul_nonneg hl₀.le (sub_nonneg.mpr hl)]
  have h₃ : (5.048 * t ^ 2 + 109.573 * t + 725.316) ≤ 0.93 * l ^ 3 := by
    have hp := pow_le_pow_left₀ ht htl 2
    have hm := mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hl)
    have hs := mul_nonneg hl₀.le (sub_nonneg.mpr hl)
    nlinarith only [hl, htl, hp, hm, hs]
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hs) hl₀.le
  have hb := mul_le_mul_of_nonneg_right h₂ hs
  have hc := mul_le_mul_of_nonneg_right h₃ (div_nonneg hs hl₀.le)
  have he : 0.93 * l ^ 3 * (s / l) = 0.93 * s * l ^ 2 := by
    rw [pow_succ, ← mul_assoc, mul_assoc _ l, mul_div_cancel₀ _ hl₀.ne']
    ring
  rw [he] at hc
  nlinarith only [ha, hb, hc, mul_nonneg hs (sq_nonneg l)]

/-- With `3 ≤ q ≤ y` and `y ≥ 2^24`, all three branches of the
modulus remainder cost at most one tenth of the square-root log-square scale. -/
private theorem ehp_remainder_le {q : ℕ} {y : ℝ} (hq : 3 ≤ q) (hqy : (q : ℝ) ≤ y)
    (hl : 16 ≤ Real.log y) (hs : 4096 ≤ Real.sqrt y) :
    ehpPsiRemainder q ≤ 0.1 * Real.sqrt y * Real.log y ^ 2 := by
  let l := Real.log y
  let t := Real.log (q : ℝ)
  let s := Real.sqrt y
  have hl₀ : 0 ≤ l := by linarith only [hl]
  have hq₁ : (1 : ℝ) < q := Nat.one_lt_cast.mpr ((by decide : 1 < 3).trans_le hq)
  have ht : 0 < t := Real.log_pos hq₁
  have htl : t ≤ l := Real.log_le_log (zero_lt_one.trans hq₁) hqy
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg y
  have hp := pow_le_pow_left₀ ht.le htl 2
  have hsl : l ≤ s / 16 := by
    have hlog :=
      Real.log_le_sub_one_of_pos
        (show 0 < s / 4096 by
          exact div_pos ((by norm_num only : (0 : ℝ) < 4096).trans_le hs) (by norm_num only))
    have hy : 0 < y := (zero_lt_one.trans hq₁).trans_le hqy
    rw [Real.log_div (Real.sqrt_pos.mpr hy).ne' (by norm_num only), Real.log_sqrt hy.le,
      show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num only, Real.log_pow, Nat.cast_ofNat] at hlog
    change 4096 ≤ s at hs
    change l / 2 - 12 * Real.log 2 ≤ s / 2 ^ 12 - 1 at hlog
    linarith only [hlog, hs, Real.log_two_lt_d9]
  have hA :=
    mul_le_mul_of_nonneg_left
      (show l ≤ l ^ 2 / 16 by nlinarith only [mul_nonneg hl₀ (sub_nonneg.mpr hl)]) hs₀
  have hB := mul_le_mul_of_nonneg_right hs (sq_nonneg l)
  have hC : (256 : ℝ) ≤ l ^ 2 := by
    exact (by norm_num only : (256 : ℝ) = 16 ^ 2) ▸ pow_le_pow_left₀ (by norm_num only) hl 2
  have hD := mul_le_mul_of_nonneg_left hC hs₀
  have hE : l ≤ l ^ 2 / 16 := by nlinarith only [mul_nonneg hl₀ (sub_nonneg.mpr hl)]
  unfold ehpPsiRemainder
  change
    (if q < 400000 then 0.014 * Real.sqrt q * t + 0.034 * Real.sqrt q + 3.679 * t + 263.886
      else
        if q < 10 ^ 29 then 1.858 * t ^ 2 + 3.679 * t + 104.626
        else (0.297 * Real.log t + 0.603) * t ^ 2 + 3.679 * t + 104.626) ≤
      0.1 * s * l ^ 2
  change 4096 ≤ s at hs
  split
  · have hsq := Real.sqrt_le_sqrt hqy
    have hst : Real.sqrt q * t ≤ s * l := mul_le_mul hsq htl ht.le hs₀
    nlinarith only [hst, hsq, htl, hA, hB, hC, hD, hE]
  · split
    · nlinarith only [hp, htl, hB, hC, hE]
    · have hlog : Real.log t ≤ l := by linarith only [Real.log_le_sub_one_of_pos ht, htl]
      have hF : (0.297 * Real.log t + 0.603) * t ^ 2 ≤ (0.297 * (s / 16) + 0.603) * l ^ 2 := by
        exact mul_le_mul (by linarith only [hlog, hsl]) hp (sq_nonneg t) (by linarith only [hs₀])
      nlinarith only [hF, htl, hB, hC, hE]

/-- At `y ≥ 2^24` with `3 ≤ q ≤ y`, Theorem 3's explicit right-hand
side is bounded by `3 * sqrt y * log y ^ 2`. The remainder is bounded
uniformly across its three modulus ranges. -/
theorem ehpPsiError_le {y : ℝ} {q : ℕ} (hy : 2 ^ 24 ≤ y) (hq : 3 ≤ q) (hqy : (q : ℝ) ≤ y) :
    ehpPsiError y q ≤ 3 * Real.sqrt y * Real.log y ^ 2 := by
  have hlog := Real.log_le_log (by norm_num only : (0 : ℝ) < 2 ^ 24) hy
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hl : (16 : ℝ) ≤ Real.log y := by linarith only [hlog, Real.log_two_gt_d9]
  have hs := Real.sqrt_le_sqrt hy
  rw [show (2 : ℝ) ^ 24 = 4096 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)] at hs
  have hqPos : 0 < q := (by decide : 0 < 3).trans_le hq
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hqPos
  have ht := Real.log_nonneg hq₁
  have htl := Real.log_le_log (zero_lt_one.trans_le hq₁) hqy
  have hs₀ := Real.sqrt_nonneg y
  have hl₀ : 0 ≤ Real.log y := by linarith only [hl]
  have hφ : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hqPos)
  have hπ₁ : (24 : ℝ) ≤ 8 * Real.pi * q.totient := by
    nlinarith only [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hφ)]
  have hπ₂ : (18 : ℝ) ≤ 6 * Real.pi := by linarith only [Real.pi_gt_three]
  have hc : 1 / (8 * Real.pi * q.totient) + 1 / (6 * Real.pi) ≤ (1 / 10 : ℝ) := by
    have h₁ := one_div_le_one_div_of_le (by norm_num only : (0 : ℝ) < 24) hπ₁
    have h₂ := one_div_le_one_div_of_le (by norm_num only : (0 : ℝ) < 18) hπ₂
    linarith only [h₁, h₂]
  have hmain :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs₀) (sq_nonneg (Real.log y))
  have hlinear :
    (2.015 * Real.log (q : ℝ) + 0.5) * Real.log y ≤ 0.1 * Real.sqrt y * Real.log y ^ 2 := by
    have h :=
      mul_le_mul_of_nonneg_right
        (show 2.015 * Real.log (q : ℝ) + 0.5 ≤ 3 * Real.log y by linarith only [hl, htl]) hl₀
    nlinarith only [h, mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log y))]
  unfold ehpPsiError
  nlinarith only [hmain, hlinear, ehp_sqrt_terms_le hl ht htl hs₀, ehp_remainder_le hq hqy hl hs,
    mul_nonneg hs₀ (sq_nonneg (Real.log y))]

/-- The reduced theta sum modulo two splits into the two odd classes modulo four,
by partitioning its prime summation set according to the residue modulo four. -/
private theorem theta_two_eq_add_four (y : ℝ) {a : ℕ} (ha : a.Coprime 2) :
    thetaInProgressionReal y 2 a = thetaInProgressionReal y 4 1 + thetaInProgressionReal y 4 3 := by
  have ha₂ := Nat.odd_iff.mp (Nat.coprime_two_right.mp ha)
  unfold thetaInProgressionReal
  rw [←
    Finset.sum_union
      (by
        rw [Finset.disjoint_left]
        intro p hp₁ hp₃
        simp only [Finset.mem_filter] at hp₁ hp₃
        exact (by decide : 1 % 4 ≠ 3 % 4) (hp₁.1.2.symm.trans hp₃.1.2))]
  congr 1
  apply Finset.ext
  intro p
  simp only [Finset.mem_union, Finset.mem_filter, ha₂]
  norm_num only [Nat.reduceMod]
  rw [Nat.odd_mod_four_iff, and_or_left, or_and_right]

/-- For `y ≥ 2^24`, a centered psi bound with coefficient `K` gives
the theta bound with coefficient `K + 1` in the same class. The extra
unit covers the prime powers removed from psi. -/
private theorem theta_error_of_psi_at {K y : ℝ} (hy : 2 ^ 24 ≤ y) (q a : ℕ)
    (hψ : |psiInProgression y q a - y / (q.totient : ℝ)| ≤ K * Real.sqrt y * Real.log y ^ 2) :
    |thetaInProgressionReal y q a - y / (q.totient : ℝ)| ≤
      (K + 1) * Real.sqrt y * Real.log y ^ 2 := by
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 2 ^ 24).trans hy
  have hl := Real.log_le_log (by norm_num only : (0 : ℝ) < 2 ^ 24) hy
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hl₁ : (16 : ℝ) ≤ Real.log y := by linarith only [hl, Real.log_two_gt_d9]
  have hl₂ : (18 : ℝ) ≤ Real.log y ^ 2 := by nlinarith only [hl₁, sq_nonneg (Real.log y - 16)]
  have hcost := mul_le_mul_of_nonneg_right hl₂ (Real.sqrt_nonneg y)
  have hunit := mul_nonneg (Real.sqrt_nonneg y) (sq_nonneg (Real.log y))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hψ
  obtain ⟨hp₀, hp₁⟩ := psi_sub_thetaInProgression_bounds y q a hy₁
  rw [add_mul, add_mul, one_mul]
  exact abs_le.mpr ⟨by linarith only [hlo, hp₁, hcost], by linarith only [hhi, hp₀, hunit]⟩

/-- Under GRH, the reduced classes of every positive modulus `q ≤ y`
have theta error at most `4 * sqrt y * (log y)^2` for `y ≥ 2^24`.
Apply the explicit psi estimate and remove the prime powers. -/
theorem theta_error_pos_of_GRH (hG : GRH.GeneralizedRiemannHypothesis) {y : ℝ} (hy : 2 ^ 24 ≤ y)
    {q a : ℕ} (hq : 0 < q) (hqy : (q : ℝ) ≤ y) (ha : a.Coprime q) :
    |thetaInProgressionReal y q a - y / (q.totient : ℝ)| ≤ 4 * Real.sqrt y * Real.log y ^ 2 := by
  have h := theta_error_of_psi_at hy q a (explicit_psi_pos_of_GRH hG y hy q a hq hqy ha)
  norm_num only at h
  exact h

/-- Above `2^24`, a square-root psi error with constant three in the reduced classes
of moduli `3 ≤ q ≤ y` gives the theta error with constant eight for `2 ≤ q ≤ y`.
The higher prime powers cost at most one unit, and modulus two uses both odd
classes modulo four. This transfers the explicit estimate used for narrow theta. -/
theorem theta_error_of_explicit_psi
    (hψ :
      ∀ y : ℝ,
        2 ^ 24 ≤ y →
          ∀ q a : ℕ,
            3 ≤ q →
              (q : ℝ) ≤ y →
              a.Coprime q →
              |psiInProgression y q a - y / (q.totient : ℝ)| ≤ 3 * Real.sqrt y * Real.log y ^ 2)
    (y : ℝ) (hy : 2 ^ 24 ≤ y) (q a : ℕ) (hq : 2 ≤ q) (hqy : (q : ℝ) ≤ y) (ha : a.Coprime q) :
    |thetaInProgressionReal y q a - y / (q.totient : ℝ)| ≤ 8 * Real.sqrt y * Real.log y ^ 2 := by
  have hunit := mul_nonneg (Real.sqrt_nonneg y) (sq_nonneg (Real.log y))
  have hfour (m b : ℕ) (hm : 3 ≤ m) (hmy : (m : ℝ) ≤ y) (hb : b.Coprime m) :
    |thetaInProgressionReal y m b - y / (m.totient : ℝ)| ≤ 4 * Real.sqrt y * Real.log y ^ 2 := by
    have h := theta_error_of_psi_at hy m b (hψ y hy m b hm hmy hb)
    norm_num only at h
    exact h
  by_cases he : q = 2
  · subst q
    have h4 : (4 : ℝ) ≤ y := (by norm_num only : (4 : ℝ) ≤ 2 ^ 24).trans hy
    have h₁ := abs_le.mp (hfour 4 1 (by decide) h4 (by decide))
    have h₃ := abs_le.mp (hfour 4 3 (by decide) h4 (by decide))
    have ht₂ : ((Nat.totient 2 : ℕ) : ℝ) = 1 := by exact_mod_cast (by decide : Nat.totient 2 = 1)
    have ht₄ : ((Nat.totient 4 : ℕ) : ℝ) = 2 := by exact_mod_cast (by decide : Nat.totient 4 = 2)
    rw [ht₄] at h₁ h₃
    rw [theta_two_eq_add_four y ha, ht₂, div_one]
    exact abs_le.mpr ⟨by linarith only [h₁.1, h₃.1], by linarith only [h₁.2, h₃.2]⟩
  · have h := hfour q a (Nat.lt_of_le_of_ne hq (Ne.symm he)) hqy ha
    exact h.trans (by linarith only [hunit])

/-- The logarithmic square at `Z ≥ 65536` satisfies the explicit
absorption bound. Compare `log Z` with the tangent bound for the logarithm
at the square-root ratio to `65536`. -/
private theorem narrow_log_square_le {Z : ℝ} (hZ : 65536 ≤ Z) : 512 * Real.log Z ^ 2 ≤ Z := by
  have hZ₀ : 0 < Z := (by norm_num only : (0 : ℝ) < 65536).trans_le hZ
  let v := Real.sqrt Z / 256
  have hs := Real.sq_sqrt hZ₀.le
  have hv : 1 ≤ v := by
    have h := Real.sqrt_le_sqrt hZ
    rw [show (65536 : ℝ) = 256 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)] at h
    exact (one_le_div (by norm_num only : (0 : ℝ) < 256)).mpr h
  have hv₀ := zero_lt_one.trans_le hv
  have hlog₂lo : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog₂hi : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hlogv : Real.log Z = 16 * Real.log 2 + 2 * Real.log v := by
    dsimp only [v]
    rw [Real.log_div (Real.sqrt_pos.mpr hZ₀).ne' (by norm_num only), Real.log_sqrt hZ₀.le,
      show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num only, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  have hl := Real.log_le_sub_one_of_pos hv₀
  have hvL :=
    mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 16 * Real.log 2 - 2 by linarith only [hlog₂lo])
  have hlog : Real.log Z ≤ (56 / 5 : ℝ) * v := by
    have h := mul_le_mul_of_nonneg_right hlog₂hi hv₀.le
    nlinarith only [hlogv, hl, hvL, h]
  have hlog₀ : 0 ≤ Real.log Z := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 65536).trans hZ)
  have hsq := pow_le_pow_left₀ hlog₀ hlog 2
  have hvSq : v ^ 2 = Z / 65536 := by
    dsimp only [v]
    rw [div_pow, hs]
    norm_num only
  rw [mul_pow, hvSq] at hsq
  linarith only [hsq, hZ₀.le]

/-- The explicit theta error `8*sqrt(x)*log(x)^2`, for reduced classes
with modulus at least two, suffices for the narrow estimate at
`J=1`, with no exceptions and starting scale `65536`. -/
theorem narrowTheta_of_explicit_error
    (herror :
      ∀ y : ℝ,
        2 ^ 24 ≤ y →
          ∀ Q a : ℕ,
            2 ≤ Q →
              (Q : ℝ) ≤ y →
              a.Coprime Q →
              |thetaInProgressionReal y Q a - y / (Q.totient : ℝ)| ≤
                8 * Real.sqrt y * Real.log y ^ 2) :
    NarrowThetaSupply 1 0 65536 := by
  intro Z hZ
  refine ⟨∅, by decide, fun e he => (Finset.notMem_empty e he).elim, ?_⟩
  intro m d a hm hd _ hQ hQZ ha _
  rw [pow_one] at hQZ
  let y : ℝ := (d * Z ^ 3 : ℕ)
  have hZr : (65536 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZ₁ : (1 : ℝ) ≤ Z := (by norm_num only : (1 : ℝ) ≤ 65536).trans hZr
  have hZ₀ := zero_lt_one.trans_le hZ₁
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm₁ : 1 ≤ m := hm.elim (fun h => h ▸ le_rfl) (fun h => h ▸ (by decide : 1 ≤ 4))
  have hm₄ : (m : ℝ) ≤ 4 := by
    rcases hm with rfl | rfl <;> norm_num only [Nat.cast_ofNat, Nat.cast_one]
  have hdm : d ≤ d * m := by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left d hm₁)
  have hdZ : d ≤ Z := hdm.trans hQZ
  have hyEq : y = (d : ℝ) * (Z : ℝ) ^ 3 := by simp only [y, Nat.cast_mul, Nat.cast_pow]
  have hyLower : (Z : ℝ) ^ 3 ≤ y := by
    rw [hyEq]
    exact le_mul_of_one_le_left (pow_nonneg hZ₀.le _) hd₁
  have hy : 0 < y := (pow_pos hZ₀ 3).trans_le hyLower
  have hyBig : 2 ^ 24 ≤ y :=
    (show (2 : ℝ) ^ 24 ≤ 65536 ^ 3 by norm_num only).trans
      ((pow_le_pow_left₀ (by norm_num only) hZr 3).trans hyLower)
  have hQy : ((d * m : ℕ) : ℝ) ≤ y :=
    (Nat.cast_le.mpr hQZ).trans ((le_self_pow₀ hZ₁ (by decide : 3 ≠ 0)).trans hyLower)
  have hφ : (0 : ℝ) < (d * m).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.zero_lt_one.trans hQ))
  have he := herror y hyBig (d * m) a hQ hQy ha
  have hlog :=
    Real.log_le_log hy
      (show y ≤ (Z : ℝ) ^ 4
        by
        rw [hyEq, show (Z : ℝ) ^ 4 = (Z : ℝ) * (Z : ℝ) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdZ) (pow_nonneg hZ₀.le _))
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hlog₀ : 0 ≤ Real.log y := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 2 ^ 24).trans hyBig)
  have hlogSq := pow_le_pow_left₀ hlog₀ hlog 2
  have hmsq : (m : ℝ) * (m : ℝ) * (d : ℝ) ≤ 4 * (Z : ℝ) := by
    have hdm : (d : ℝ) * (m : ℝ) ≤ Z := by exact_mod_cast hQZ
    calc
      _ = (m : ℝ) * ((d : ℝ) * (m : ℝ)) := by ring
      _ ≤ 4 * (Z : ℝ) :=
        mul_le_mul hm₄ hdm (mul_nonneg hd₀.le (Nat.cast_nonneg _)) (by norm_num only)
  have hms := Real.sqrt_le_sqrt hmsq
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ← pow_two,
    Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)]] at hms
  have hφb : ((d * m).totient : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
    rw [mul_comm (m : ℝ) (d : ℝ)]
    exact_mod_cast Nat.totient_le (d * m)
  have hφs : ((d * m).totient : ℝ) ≤ 2 * Real.sqrt Z * Real.sqrt d := by
    refine hφb.trans ?_
    have h := mul_le_mul_of_nonneg_right hms (Real.sqrt_nonneg d)
    rw [mul_assoc, ← sq, Real.sq_sqrt hd₀.le] at h
    exact h
  have hsY : Real.sqrt y = Real.sqrt d * ((Z : ℝ) * Real.sqrt Z) := by
    rw [hyEq, Real.sqrt_mul hd₀.le, show (Z : ℝ) ^ 3 = (Z : ℝ) ^ 2 * Z by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hZ₀.le]
  have hbudget : 16 * ((d * m).totient : ℝ) * Real.log y ^ 2 ≤ Real.sqrt y := by
    rw [hsY]
    calc
      _ ≤ 16 * (2 * Real.sqrt Z * Real.sqrt d) * (4 * Real.log Z) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hφs (by norm_num only)) hlogSq (sq_nonneg _)
          (mul_nonneg (by norm_num only)
            (mul_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
      _ = (Real.sqrt d * Real.sqrt Z) * (512 * Real.log Z ^ 2) := by ring
      _ ≤ (Real.sqrt d * Real.sqrt Z) * Z :=
        mul_le_mul_of_nonneg_left (narrow_log_square_le hZr)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by ring
  have herr : 8 * Real.sqrt y * Real.log y ^ 2 ≤ y / (2 * ((d * m).totient : ℝ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num only) hφ)).mpr
    have h := mul_le_mul_of_nonneg_right hbudget (Real.sqrt_nonneg y)
    rw [← sq, Real.sq_sqrt hy.le] at h
    nlinarith only [h]
  have hhalf :
    y / (2 * ((d * m).totient : ℝ)) + y / (2 * ((d * m).totient : ℝ)) =
      y / ((d * m).totient : ℝ) := by
    rw [← add_div, ← two_mul, mul_div_mul_left _ _ (by norm_num only)]
  linarith only [(abs_le.mp he).1, herr, hhalf]

/-- The explicit square-root theta error supplies the primorial progression
count data at exponent one, with an empty exceptional set at every scale. -/
theorem countData_of_explicit_theta_error
    (herror :
      ∀ y : ℝ,
        2 ^ 24 ≤ y →
          ∀ Q a : ℕ,
            2 ≤ Q →
              (Q : ℝ) ≤ y →
              a.Coprime Q →
              |thetaInProgressionReal y Q a - y / (Q.totient : ℝ)| ≤
                8 * Real.sqrt y * Real.log y ^ 2) :
    AGPProgressionCountDataExists :=
  countData_of_primorial_powTwo_theta 1 0 65536 le_rfl (narrowTheta_of_explicit_error herror)

/-- The explicit psi estimate above `2^24` supplies primorial count data with
exponent one and no exceptions, by transferring to the narrow theta estimate. -/
theorem countData_of_explicit_psi_error
    (hψ :
      ∀ y : ℝ,
        2 ^ 24 ≤ y →
          ∀ q a : ℕ,
            3 ≤ q →
              (q : ℝ) ≤ y →
              a.Coprime q →
              |psiInProgression y q a - y / (q.totient : ℝ)| ≤ 3 * Real.sqrt y * Real.log y ^ 2) :
    AGPProgressionCountDataExists :=
  countData_of_explicit_theta_error (theta_error_of_explicit_psi hψ)

/-- Under GRH the narrow theta estimate holds at exponent one, with no
exceptional moduli and starting scale `65536`. -/
theorem narrowTheta_of_GRH (hg : GRH.GeneralizedRiemannHypothesis) : NarrowThetaSupply 1 0 65536 :=
  narrowTheta_of_explicit_error (theta_error_of_explicit_psi (explicit_psi_of_GRH hg))

/-- The explicit bound of Ernvall-Hytönen and Palojärvi, supplied for the
reduced classes with `3 ≤ q ≤ y` and `y ≥ 2^24`, yields progression count
data via the square-root log-square comparison and the prime-power correction. -/
theorem countData_of_ehp_psi_error
    (hψ :
      ∀ y : ℝ,
        2 ^ 24 ≤ y →
          ∀ q a : ℕ,
            3 ≤ q →
              (q : ℝ) ≤ y →
              a.Coprime q → |psiInProgression y q a - y / (q.totient : ℝ)| ≤ ehpPsiError y q) :
    AGPProgressionCountDataExists :=
  countData_of_explicit_psi_error fun y hy q a hq hqy ha =>
    (hψ y hy q a hq hqy ha).trans (ehpPsiError_le hy hq hqy)

end PseudoPrime.AnalyticNumberTheory.AGP
