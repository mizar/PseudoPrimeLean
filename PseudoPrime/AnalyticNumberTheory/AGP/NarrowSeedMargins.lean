/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialSeedCount
public import PseudoPrime.AnalyticNumberTheory.AGP.UnconditionalNarrowThetaSupply
import PseudoPrime.AnalyticNumberTheory.AGP.ThirdDivisorCount

/-! # Finite seed and divisor margins from narrow theta supply -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Under narrow theta supply, the primorial margin (22.12) produces exactly s
large seed primes at scale X. Removing exceptional factors costs at most D in the
divisor-count exponent. Both the product and its totient are bounded by R^s. -/
theorem exact_seed_of_narrow_margin {J D Xθ z X s : ℕ} (hJ : 1 ≤ J)
    (hsupply : NarrowThetaSupply J D Xθ) (hz : 2 ≤ z) (hπ : D < Nat.primeCounting z) (hX : Xθ ≤ X) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let R := N * X ^ 3
    N ^ J ≤ X →
      ((s + Nat.primeCounting (60 * s) - 1 : ℕ) : ℝ) <
          ((2 ^ (Nat.primeCounting z - D) - 1 : ℕ) : ℝ) / (2 * Real.log R) →
        ∃ P : Finset ℕ,
          P.card = s ∧
            (∀ p ∈ P, p.Prime ∧ 60 * s < p ∧ p ≤ R) ∧
              let L := P.prod id
              Squarefree L ∧
                L.primeFactors = P ∧
                L ≤ R ^ s ∧
                L.totient ≤ R ^ s ∧
                ArithmeticFunction.carmichael L ≤ R ∧ (∑ p ∈ P, ((p : ℝ) - 1)⁻¹) ≤ 1 / 60 := by
  intro N R hNX hm
  have hN := NumberTheory.PrimeProducts.primeProductLE_pos z
  have hsq := (NumberTheory.PrimeProducts.primeProductLE_data z).1
  have htwo :=
    NumberTheory.PrimeProducts.primeProductLE_dvd_of_squarefree_le Nat.prime_two.squarefree hz
  have hXpos := (pow_pos hN J).trans_le hNX
  have hR : 1 < R := (Nat.le_of_dvd hN htwo).trans (Nat.le_mul_of_pos_right N (pow_pos hXpos 3))
  obtain ⟨E, hE, htheta⟩ :=
    primorial_seed_theta_of_modulus_supply N J D Xθ hN hsq hJ hsupply X hX hNX
  have hf := exceptionalFreePartForModulus_properties N E 1 hN.ne' hsq
  let A := (restrictedDivisors (exceptionalFreePartForModulus N E 1) N).filter (fun d ↦ 1 < d)
  have ha :=
    exceptional_free_nontrivial_card_lower N E D (Nat.primeCounting z - D) hN hsq hE
      (primorial_seed_source_count_of_prime_count_lower z D hπ).2
  have hc : 2 ^ (Nat.primeCounting z - D) - 1 ≤ A.card := Nat.sub_le_iff_le_add.mpr ha
  apply exact_seed_of_direct_theta A hN hXpos hR
  · intro d ho
    obtain ⟨hr, h₁⟩ := Finset.mem_filter.mp ho
    exact ⟨Nat.zero_lt_one.trans h₁, ((mem_restrictedDivisors hf.1.ne_zero).mp hr).1.trans hf.2.2.1⟩
  · intro d ho
    simpa only [Nat.mul_one] using htheta d ho
  · exact
      hm.trans_le
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc)
          (mul_nonneg (by norm_num only) (Real.log_pos (Nat.one_lt_cast.mpr hR)).le))

/-- At the second narrow-theta scale, retain the divisors of the exceptional-free
part of the seed, omitting L itself. The remaining proper labels satisfy the
modulus-four theta bound and lose at most one divisor beyond the exceptional loss. -/
theorem proper_divisors_of_narrow_supply {J D Xθ L Y s : ℕ} (hsupply : NarrowThetaSupply J D Xθ)
    (hY : Xθ ≤ Y) (hpow : (4 * L) ^ J ≤ Y) (hsq : Squarefree L) (hL4 : L.Coprime 4)
    (hs : L.primeFactors.card = s) :
    ∃ A : Finset ℕ,
      2 ^ (s - D) - 1 ≤ A.card ∧
        (∀ d ∈ A, 0 < d ∧ d ∣ L ∧ d < L) ∧
        ∀ d ∈ A,
          ∀ hd4 : d.Coprime 4,
            ((d * Y ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              thetaInProgressionReal ((d * Y ^ 3 : ℕ) : ℝ) (d * 4)
                (progressionCoprimeResidue d 4 3 hd4) := by
  obtain ⟨E, hE, he, ht⟩ := hsupply Y hY
  let F := exceptionalFreePartForModulus L E 4
  have hf := exact_seed_exceptional_divisor_lower E 4 hsq hs
  have hL := Nat.pos_of_ne_zero hsq.ne_zero
  have hbase : 2 ^ (s - D) ≤ F.divisors.card :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hE s)).trans hf.2.2
  have hc : F.divisors.card - 1 ≤ (F.divisors.erase L).card := by
    by_cases h : L ∈ F.divisors
    · exact (Finset.card_erase_of_mem h).ge
    · rw [Finset.erase_eq_of_notMem h]
      exact Nat.sub_le _ _
  have hd {d : ℕ} (ho : d ∈ F.divisors.erase L) :=
    (Nat.mem_divisors.mp (Finset.mem_of_mem_erase ho)).1
  have hdiv {d : ℕ} (ho : d ∈ F.divisors.erase L) := (hd ho).trans hf.1
  refine ⟨F.divisors.erase L, (Nat.sub_le_sub_right hbase 1).trans hc, ?_, ?_⟩
  · intro d ho
    exact
      ⟨Nat.pos_of_dvd_of_pos (hdiv ho) hL, hdiv ho,
        lt_of_le_of_ne (Nat.le_of_dvd hL (hdiv ho)) (Finset.ne_of_mem_erase ho)⟩
  · intro d ho hd4
    have hp := Nat.pos_of_dvd_of_pos (hdiv ho) hL
    have hdm := Nat.mul_le_mul_right 4 (Nat.le_of_dvd hL (hdiv ho))
    rw [Nat.mul_comm L 4] at hdm
    exact
      ht 4 d _ (Or.inr rfl) hp hd4 ((by decide : 1 < 4).trans_le (Nat.le_mul_of_pos_left 4 hp))
        ((Nat.pow_le_pow_left hdm J).trans hpow)
        (progressionCoprimeResidue_spec d 4 3 hd4 (by decide)).2.2
        (exceptionalFreePartForModulus_divisors_avoid L E 4 hsq.ne_zero hsq (fun e hm ↦ (he e hm).1)
          (fun e hm ↦ (he e hm).2) hL4 d (hd ho))

/-- The two narrow-supply calls produce a seed and a compatible proper-divisor
family at the prescribed scales. The second exceptional set may depend on Y. -/
theorem seed_divisors_of_narrow_margins {J D Xθ z X Y s : ℕ} (hJ : 1 ≤ J)
    (hsupply : NarrowThetaSupply J D Xθ) (hz : 2 ≤ z) (hs : 0 < s) (hπ : D < Nat.primeCounting z)
    (hX : Xθ ≤ X) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let R := N * X ^ 3
    Xθ ≤ Y →
      (4 * R ^ s) ^ J ≤ Y →
      N ^ J ≤ X →
      ((s + Nat.primeCounting (60 * s) - 1 : ℕ) : ℝ) <
        ((2 ^ (Nat.primeCounting z - D) - 1 : ℕ) : ℝ) / (2 * Real.log R) →
      ∃ L : ℕ,
        2 < L ∧
          L.Coprime 4 ∧
          L.primeFactors.card = s ∧
          L ≤ R ^ s ∧
          L.totient ≤ R ^ s ∧
          3 ≤ ArithmeticFunction.carmichael L ∧
          ArithmeticFunction.carmichael L ≤ R ∧
          (∑ p ∈ L.primeFactors, ((p : ℝ) - 1)⁻¹) ≤ 1 / 60 ∧
          ∃ A : Finset ℕ,
            2 ^ (s - D) - 1 ≤ A.card ∧
              (∀ d ∈ A, 0 < d ∧ d ∣ L ∧ d < L) ∧
              ∀ d ∈ A,
                ∀ hd4 : d.Coprime 4,
                  ((d * Y ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
                    thetaInProgressionReal ((d * Y ^ 3 : ℕ) : ℝ) (d * 4)
                      (progressionCoprimeResidue d 4 3 hd4) := by
  intro N R hY hpow hNX hm
  obtain ⟨P, hc, hp, hsq, hf, hLR, hφ, hlam, hrec⟩ :=
    exact_seed_of_narrow_margin hJ hsupply hz hπ hX hNX hm
  let L := P.prod id
  have hL := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (hc ▸ hs)
  have hrL := Nat.dvd_of_mem_primeFactors (hf ▸ hr)
  have hrbig : 4 < r := by linarith only [(hp r hr).2.1, hs]
  have hLtwo := (by decide : 2 < 4).trans (hrbig.trans_le (Nat.le_of_dvd hL hrL))
  have hLd := ArithmeticFunction.carmichael_dvd hrL
  rw [ArithmeticFunction.carmichael_of_prime (hp r hr).1] at hLd
  have hLower :=
    (Nat.sub_le_sub_right hrbig.le 1).trans
      (Nat.le_of_dvd
        (Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _)
          (Nat.totient_pos.mpr hL))
        hLd)
  have hcop : L.Coprime 4 := by
    by_contra hn
    obtain ⟨q, hq, hqL, hq4⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, hqL, hsq.ne_zero⟩
    rw [hf] at hmem
    linarith only [(hp q hmem).2.1, hs, Nat.le_of_dvd (by decide : 0 < 4) hq4]
  have hcard : L.primeFactors.card = s := hf ▸ hc
  refine ⟨L, hLtwo, hcop, hcard, hLR, hφ, hLower, hlam, hf ▸ hrec, ?_⟩
  exact
    proper_divisors_of_narrow_supply hsupply hY
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hLR) J).trans hpow) hsq hcop hcard

/-- The least even scale above the narrow-supply, sieve and seed-modulus thresholds. -/
def mixedSeedScale (J Xθ R s : ℕ) : ℕ :=
  let M := max (max (2 ^ 56) Xθ) ((4 * R ^ s) ^ J)
  if Even M then M else M + 1

/-- Rounding the largest threshold up to even increases it by at most one. -/
theorem mixedSeedScale_bounds (J Xθ R s : ℕ) :
    let M := max (max (2 ^ 56) Xθ) ((4 * R ^ s) ^ J)
    let Y := mixedSeedScale J Xθ R s
    Even Y ∧ M ≤ Y ∧ Y ≤ M + 1 := by
  intro M Y
  change Even (if Even M then M else M + 1) ∧ _
  by_cases h : Even M
  · simpa only [Y, mixedSeedScale, show max (max (2 ^ 56) Xθ) ((4 * R ^ s) ^ J) = M from rfl,
      ite_eq_left h] using ⟨h, le_refl M, Nat.le_succ M⟩
  · simpa only [Y, mixedSeedScale, show max (max (2 ^ 56) Xθ) ((4 * R ^ s) ^ J) = M from rfl,
      ite_eq_right h] using ⟨Nat.even_add_one.mpr h, Nat.le_succ M, le_refl (M + 1)⟩

/-- The second-stage sieve retains at least 251/(1050 log Y) per proper divisor
when J ≥ 2 and the seed modulus threshold fits the scale Y. -/
theorem mixedSeedScale_margin {J R s Y : ℕ} (hJ : 2 ≤ J) (hR : 2 ≤ R) (hY : 1 < Y)
    (hpow : (4 * R ^ s) ^ J ≤ Y) :
    251 / (1050 * Real.log Y) ≤
      1 / ((s : ℝ) * Real.log R + 3 * Real.log Y) - 7 / (150 * Real.log Y) := by
  have hr := (by decide : 0 < 2).trans_le hR
  have hrp := pow_pos hr s
  have hy := Real.log_pos (Nat.one_lt_cast.mpr hY)
  have hx := Real.log_nonneg (Nat.one_le_cast.mpr hr)
  have hb : (R ^ s) ^ 2 ≤ Y :=
    ((Nat.pow_le_pow_right hrp hJ).trans
          (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) J)).trans
      hpow
  have hl := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hrp 2)) (Nat.cast_le (α := ℝ).mpr hb)
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have ht := mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) hx
  have hd : 0 < (s : ℝ) * Real.log R + 3 * Real.log Y := by linarith only [ht, hy]
  have hfrac :=
    one_div_le_one_div_of_le hd
      (show (s : ℝ) * Real.log R + 3 * Real.log Y ≤ 7 / 2 * Real.log Y by linarith only [hl])
  apply le_trans _ (sub_le_sub_right hfrac _)
  apply le_of_eq
  rw [← div_div, ← div_div, ← div_div, ← sub_div]
  ring

/-- Once the seed threshold dominates the fixed cutoffs, its factor four makes it
even for positive J, so rounding adds nothing to the second-stage scale. -/
theorem mixedSeedScale_eq_pow {J Xθ R s : ℕ} (hJ : 0 < J) (h : max (2 ^ 56) Xθ ≤ (4 * R ^ s) ^ J) :
    mixedSeedScale J Xθ R s = (4 * R ^ s) ^ J := by
  have he := ((by decide : Even (4 : ℕ)).mul_right (R ^ s)).pow_of_ne_zero hJ.ne'
  simp only [mixedSeedScale, max_eq_right h, ite_eq_left he]

/-- For R tending to infinity and eventually positive seed sizes, the logarithm of
the second-stage scale is exactly J(log 4 + s log R) beyond a fixed threshold. -/
theorem eventually_log_mixedSeedScale {ι : Type*} {l : Filter ι} {R s : ι → ℕ} {J : ℕ} (Xθ : ℕ)
    (hJ : 0 < J) (hR : Filter.Tendsto R l Filter.atTop) (hs : ∀ᶠ i in l, 0 < s i) :
    ∀ᶠ i in l,
      Real.log (mixedSeedScale J Xθ (R i) (s i)) = J * (Real.log 4 + s i * Real.log (R i)) := by
  filter_upwards [hR.eventually_ge_atTop (max (2 ^ 56) Xθ), hs] with i hi hsi
  have hr := (by decide : 0 < (2 : ℕ) ^ 56).trans_le ((le_max_left _ _).trans hi)
  have hpow :=
    (Nat.le_self_pow hsi.ne' (R i)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_self_pow hJ.ne' _))
  rw [mixedSeedScale_eq_pow hJ (hi.trans hpow)]
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow,
    Real.log_mul (by norm_num only : (4 : ℝ) ≠ 0) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne'))]

/-- If log R ≤ ρz eventually, the logarithm of the chosen even scale is at most
J(log 4 + ρ)zs eventually. This bounds the second-stage cost in terms of the first seed. -/
theorem eventually_mixedSeedScale_cost {R s : ℕ → ℕ} {J : ℕ} (Xθ : ℕ) {ρ : ℝ} (hJ : 0 < J)
    (hR : Filter.Tendsto R Filter.atTop Filter.atTop) (hs : ∀ᶠ z : ℕ in Filter.atTop, 0 < s z)
    (hr : ∀ᶠ z : ℕ in Filter.atTop, Real.log (R z) ≤ ρ * z) :
    ∀ᶠ z : ℕ in Filter.atTop,
      Real.log (mixedSeedScale J Xθ (R z) (s z)) ≤ J * (Real.log 4 + ρ) * z * s z := by
  filter_upwards [eventually_log_mixedSeedScale Xθ hJ hR hs, hr, hs,
    Filter.eventually_ge_atTop (1 : ℕ)] with z he hl hsz hz
  have hzs :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast (α := ℝ).mpr hz)
      (Nat.one_le_cast (α := ℝ).mpr hsz)
  have h₁ := mul_le_mul_of_nonneg_left hzs (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4))
  have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (s z) : (0 : ℝ) ≤ s z)
  rw [he]
  calc
    _ ≤ (J : ℝ) * ((Real.log 4 + ρ) * z * s z) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) (Nat.cast_nonneg J)
    _ = _ := by ring

/-- At the rounded exponential seed scales, the logarithm of x^s Y^3 is eventually
bounded by exp(εz) for every positive ε. The fixed supply constants are uniform in z. -/
theorem eventually_mixed_seed_subexp {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hε : 0 < ε) {J : ℕ}
    (hJ : 0 < J) (Xθ : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      s * Real.log x + 3 * Real.log (mixedSeedScale J Xθ x s) ≤ Real.exp (ε * z) := by
  let s (z : ℕ) := ⌊Real.exp (a * (z / Real.log z))⌋₊
  let x (z : ℕ) := ⌊Real.exp (ρ * (z : ℝ))⌋₊
  have hx :=
    tendsto_nat_floor_atTop.comp
      (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ))
  have hs : ∀ᶠ z : ℕ in Filter.atTop, 0 < s z := by
    filter_upwards [eventually_floor_exp_scale_ge ha, Filter.eventually_ge_atTop (1 : ℕ)] with z hz
      hpos using hpos.trans hz
  have hl : ∀ᶠ z : ℕ in Filter.atTop, Real.log (x z) ≤ ρ * z := by
    filter_upwards [hx.eventually_ge_atTop 1] with z hz
    exact
      (Real.log_le_log (Nat.cast_pos.mpr hz) (Nat.floor_le (Real.exp_pos _).le)).trans_eq
        (Real.log_exp _)
  let C := ρ + 3 * J * (Real.log 4 + ρ)
  have hc :=
    (Real.tendsto_exp_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
            (half_pos hε))).eventually_ge_atTop
      C
  filter_upwards [eventually_mixedSeedScale_cost Xθ hJ hx hs hl, hl, hc,
    eventually_linear_exp_le (b := a) (half_pos hε)] with z hy hlog hC hg
  change Real.log (mixedSeedScale J Xθ (x z) (s z)) ≤ J * (Real.log 4 + ρ) * z * s z at hy
  change C ≤ Real.exp (ε / 2 * (z : ℝ)) at hC
  have hsz :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le)
          (Nat.cast_nonneg z : (0 : ℝ) ≤ z)).trans
      hg
  change (s z : ℝ) * Real.log (x z) + 3 * Real.log (mixedSeedScale J Xθ (x z) (s z)) ≤ _
  calc
    _ ≤ C * ((z : ℝ) * s z) := by
      dsimp only [C]
      linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (s z)), hy]
    _ ≤ _ :=
      (mul_le_mul hC hsz (mul_nonneg (Nat.cast_nonneg z) (Nat.cast_nonneg (s z)))
            (Real.exp_pos _).le).trans_eq
        (by
          rw [← Real.exp_add]; congr 1; ring)

/-- At the rounded seed scales, the logarithm of the second-stage sieve denominator
is eventually bounded by εz for every ε > 0. -/
theorem eventually_log_mixed_seed_cost {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hε : 0 < ε) {J : ℕ}
    (hJ : 0 < J) (Xθ : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      Real.log (s * Real.log x + 3 * Real.log (mixedSeedScale J Xθ x s)) ≤ ε * z := by
  filter_upwards [eventually_mixed_seed_subexp ha hρ hε hJ Xθ] with z hz
  let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
  let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
  have hX := Real.one_le_exp (mul_nonneg hρ.le (Nat.cast_nonneg z))
  have hx : 1 ≤ x := Nat.le_floor (by simpa only [Nat.cast_one] using hX)
  have hy :=
    ((le_max_left (2 ^ 56) Xθ).trans (le_max_left _ _)).trans (mixedSeedScale_bounds J Xθ x s).2.1
  have hpos := Real.log_pos (Nat.one_lt_cast.mpr ((by decide : 1 < (2 : ℕ) ^ 56).trans_le hy))
  have hn := mul_nonneg (Nat.cast_nonneg s) (Real.log_nonneg (Nat.one_le_cast.mpr hx))
  exact
    (Real.log_le_log
          (by linarith only [hn, hpos] :
            0 < (s : ℝ) * Real.log x + 3 * Real.log (mixedSeedScale J Xθ x s))
          hz).trans_eq
      (Real.log_exp _)

/-- With product cap at most exp((β + ε)z), the mixed second-stage witness
bound is at most exp(exp((β + 2ε)z)) eventually. The threshold works for every
admissible cap K at once. -/
theorem eventually_mixed_witness_size {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hε : 0 < ε) (β : ℝ)
    {J : ℕ} (hJ : 0 < J) (Xθ : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let s := ⌊Real.exp (a * (z / Real.log z))⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := mixedSeedScale J Xθ x s
      ∀ K : ℕ,
        (K : ℝ) ≤ Real.exp ((β + ε) * z) →
          (((x ^ s * Y ^ 3) ^ K : ℕ) : ℝ) ≤ Real.exp (Real.exp ((β + 2 * ε) * z)) := by
  filter_upwards [eventually_mixed_seed_subexp ha hρ hε hJ Xθ] with z hz
  intro s x Y K hK
  have hX := Real.one_le_exp (mul_nonneg hρ.le (Nat.cast_nonneg z))
  have hx : 1 ≤ x := Nat.le_floor (by simpa only [Nat.cast_one] using hX)
  have hy :=
    ((le_max_left (2 ^ 56) Xθ).trans (le_max_left _ _)).trans (mixedSeedScale_bounds J Xθ x s).2.1
  have hy' : 0 < Y := (by decide : 0 < (2 : ℕ) ^ 56).trans_le hy
  apply
    (Real.log_le_iff_le_exp
        (Nat.cast_pos.mpr (pow_pos (Nat.mul_pos (pow_pos hx s) (pow_pos hy' 3)) K))).mp
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hy'.ne')),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  calc
    _ ≤ (K : ℝ) * Real.exp (ε * z) := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg K)
    _ ≤ Real.exp ((β + ε) * z) * Real.exp (ε * z) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]; congr 1; ring

/-- The net second-stage allowance, including the logarithmic sieve denominator,
eventually dominates exp(B exp(b z/log z)) at every rate b below the seed rate. -/
theorem eventually_mixed_net_growth {a b ρ : ℝ} (hb : 0 < b) (hba : b < a) (hρ : 0 < ρ) (B : ℝ)
    {J : ℕ} (hJ : 0 < J) (D Xθ : ℕ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let w := (z : ℝ) / Real.log z
      let t := ⌊Real.exp (a * w)⌋₊
      let x := ⌊Real.exp (ρ * (z : ℝ))⌋₊
      let Y := mixedSeedScale J Xθ x t
      Real.exp (B * Real.exp (b * w)) <
        251 / (1050 * Real.log Y) * ((2 ^ (t / 2 - D) - 1 : ℕ) : ℝ) := by
  filter_upwards [eventually_mixed_divisor_growth hb hba (B + 4) D,
    eventually_mixed_seed_subexp (hb.trans hba) hρ zero_lt_one hJ Xθ,
    eventually_floor_exp_scale_ge hb, Filter.eventually_ge_atTop (1 : ℕ)] with z hg hs hz hz₁
  intro w t x Y
  let E := Real.exp (b * w)
  have hE : (z : ℝ) ≤ E := (Nat.cast_le.mpr hz).trans (Nat.floor_le (Real.exp_pos _).le)
  have hE₁ := (Nat.one_le_cast (α := ℝ).mpr hz₁).trans hE
  have hxp := Real.one_le_exp (mul_nonneg hρ.le (Nat.cast_nonneg z))
  have hx : 1 ≤ x := Nat.le_floor (by simpa only [Nat.cast_one] using hxp)
  have hY :=
    ((le_max_left (2 ^ 56) Xθ).trans (le_max_left _ _)).trans (mixedSeedScale_bounds J Xθ x t).2.1
  have hlog := Real.log_pos (Nat.one_lt_cast.mpr ((by decide : 1 < (2 : ℕ) ^ 56).trans_le hY))
  have hl : Real.log Y ≤ Real.exp z := by
    change (t : ℝ) * Real.log x + 3 * Real.log Y ≤ Real.exp (1 * (z : ℝ)) at hs
    rw [one_mul] at hs
    linarith only [hs, hlog,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Real.log_nonneg (Nat.one_le_cast.mpr hx))]
  have h8 : 8 ≤ Real.exp 3 := by
    have h2 : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    have h := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2) h2 3
    rw [← Real.exp_natCast_mul] at h
    norm_num only [Nat.cast_ofNat, mul_one, Nat.reducePow] at h
    exact h
  have hh := mul_le_mul h8 hl hlog.le (Real.exp_pos _).le
  rw [← Real.exp_add] at hh
  have hden := hh.trans (Real.exp_le_exp.mpr (show 3 + (z : ℝ) ≤ 4 * E by linarith only [hE, hE₁]))
  have hm := mul_le_mul_of_nonneg_left hden (Real.exp_pos (B * E)).le
  rw [← Real.exp_add, ← add_mul] at hm
  have hfinal := hm.trans_lt hg
  rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos (by norm_num only) hlog)]
  linarith only [hfinal, mul_pos (Real.exp_pos (B * E)) hlog]

end PseudoPrime.AnalyticNumberTheory.AGP
