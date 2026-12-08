/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.LargeSieve

/-! # Large sieve and cutoff lemmas for Vaughan's Type II term -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- The Ramanujan sum is one at modulus one by periodicity and its value at zero. -/
private theorem ramanujan_at_one (n : ℕ) : ramanujanSum 1 n = 1 := by
  have h := ramanujan_mod_shift 1 0 n
  simpa only [mul_one, zero_add, ramanujanSum_zero, Nat.totient_one, Nat.cast_one] using h

/-- Bound the primitive-character second moment with weights `q / φ(q)`.
The coefficients are supported below `N` and the moduli in `Q` are at most `R`.
Use the level sieve with one conductor per level and complementary modulus one. -/
public theorem scaled_sieve (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) {R : ℕ} (hR : 0 < R)
    (hQR : ∀ q ∈ Q, q ≤ R) (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) (a : ℕ → ℂ) :
    (∑ q ∈ Q.attach,
        (q.val : ℝ) / (q.val.totient : ℝ) * polyMeanSquare q.val (hQ q.val q.property) S a) ≤
      (2 * (N : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let F (h : ℕ) : Finset ℕ := {h}
  have hmem (h q : ℕ) (hq : q ∈ F h) : q = h := Finset.mem_singleton.mp hq
  have h :=
    ramanujanLevels_sieve Q hQ F (fun _ _ ↦ 1) (fun h _ q hq ↦ (hmem h q hq).symm ▸ dvd_refl q)
      (fun h _ q hq ↦ (Nat.mul_one q).trans (hmem h q hq))
      (fun h hh q hq ↦ (hmem h q hq).symm ▸ hQ h hh) (fun _ _ _ _ ↦ Nat.zero_lt_one)
      (fun _ _ q _ ↦ Nat.coprime_one_right q) R hR hQR N S hS a
  refine (le_of_eq ?_).trans h
  symm
  apply Finset.sum_congr rfl
  intro t _
  let s : { q // q ∈ F t.val } := ⟨t.val, Finset.mem_singleton_self _⟩
  refine (Finset.sum_eq_single s ?_ ?_).trans ?_
  · intro i _ hi
    exact (hi (Subtype.ext (hmem t.val i.val i.property))).elim
  · exact fun hnot ↦ (hnot (Finset.mem_attach _ _)).elim
  · dsimp only [s]
    simp only [ramanujan_at_one, mul_one]

/-- Bound the square of the weighted mean of a product of two character sums
over a rectangle. Cauchy–Schwarz separates the factors, and the weighted
large sieve bounds each factor by its coefficient energy. -/
public theorem rect_mean_sq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) {R : ℕ} (hR : 0 < R)
    (hQR : ∀ q ∈ Q, q ≤ R) (N M : ℕ) (S T : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hT : T ⊆ Finset.range M) (a b : ℕ → ℂ) :
    (∑ q ∈ Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ χ ∈ primitiveCharacters q, ‖(∑ n ∈ S, a n * χ n) * (∑ m ∈ T, b m * χ m)‖) ^
        2 ≤
      ((2 * (N : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2) *
        ((2 * (M : ℝ) + 3 * ((R * R : ℕ) : ℝ)) * ∑ m ∈ T, ‖b m‖ ^ 2) := by
  classical
  let P := Q.attach.sigma (fun q ↦ primitiveCharacters q.val)
  let w (p : Σ q : { q // q ∈ Q }, DirichletCharacter ℂ q.val) :=
    (p.1.val : ℝ) / (p.1.val.totient : ℝ)
  let A (p : Σ q : { q // q ∈ Q }, DirichletCharacter ℂ q.val) := ∑ n ∈ S, a n * p.2 n
  let B (p : Σ q : { q // q ∈ Q }, DirichletCharacter ℂ q.val) := ∑ m ∈ T, b m * p.2 m
  have hw p : 0 ≤ w p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul P (r := fun p ↦ w p * ‖A p * B p‖) (f := fun p ↦
      w p * Complex.normSq (A p)) (g := fun p ↦ w p * Complex.normSq (B p))
      (fun p _ ↦ mul_nonneg (hw p) (Complex.normSq_nonneg _))
      (fun p _ ↦ mul_nonneg (hw p) (Complex.normSq_nonneg _))
      (fun p _ ↦ by
        rw [norm_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        ring_nf
        exact le_rfl)
  simp only [P, Finset.sum_sigma, w, A, B, ← Finset.mul_sum] at hh
  change
    _ ≤
      (∑ q ∈ Q.attach,
          (q.val : ℝ) / (q.val.totient : ℝ) * polyMeanSquare q.val (hQ q.val q.property) S a) *
        (∑ q ∈ Q.attach,
          (q.val : ℝ) / (q.val.totient : ℝ) * polyMeanSquare q.val (hQ q.val q.property) T b) at hh
  rw [← Finset.sum_attach Q]
  exact
    hh.trans
      (mul_le_mul (scaled_sieve Q hQ hR hQR N S hS a) (scaled_sieve Q hQ hR hQR M T hT b)
        (Finset.sum_nonneg fun q _ ↦
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (polyMeanSquare_nonneg (hQ q.val q.property) T b))
        (mul_nonneg
          (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Encode a positive integer by flooring its logarithm multiplied by `2 * (X + 1)`.
The scale makes sums of two indices determine product cutoffs at integers up to `X`. -/
@[expose]
public noncomputable def logCutoffIndex (X n : ℕ) : ℕ :=
  ⌊(2 * ((X : ℝ) + 1)) * Real.log n⌋₊

/-- Consecutive positive integers have logarithms separated by at least the reciprocal
of the larger integer, by applying `log t ≤ t - 1` to their quotient. -/
private theorem log_nat_gap {y : ℕ} (hy : 0 < y) :
    Real.log y + 1 / ((y : ℝ) + 1) ≤ Real.log ((y : ℝ) + 1) := by
  have hy₀ : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hp : 0 < (y : ℝ) + 1 := add_pos hy₀ zero_lt_one
  have h := Real.log_le_sub_one_of_pos (div_pos hy₀ hp)
  rw [Real.log_div hy₀.ne' hp.ne'] at h
  have he : (y : ℝ) / ((y : ℝ) + 1) - 1 = -(1 / ((y : ℝ) + 1)) := by
    rw [div_sub_one hp.ne', ← neg_div]
    congr 1
    ring
  rw [he] at h
  linarith only [h]

/-- For positive factors, a product cutoff at `0 < y ≤ X` is exactly an additive cutoff
on the two indices. The scaled gap from `y` to `y + 1` absorbs both flooring errors. -/
public theorem log_cutoff_iff {X y m n : ℕ} (hy : 0 < y) (hyX : y ≤ X) (hm : 0 < m) (hn : 0 < n) :
    logCutoffIndex X m + logCutoffIndex X n ≤ logCutoffIndex X y ↔ m * n ≤ y := by
  let K := 2 * ((X : ℝ) + 1)
  have hK : 0 ≤ K := mul_nonneg (by norm_num only) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hμ (i : ℕ) : 0 ≤ K * Real.log i := mul_nonneg hK (Real.log_natCast_nonneg _)
  have hc : Real.log ((m * n : ℕ) : ℝ) = Real.log m + Real.log n := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne')]
  change ⌊K * Real.log m⌋₊ + ⌊K * Real.log n⌋₊ ≤ ⌊K * Real.log y⌋₊ ↔ _
  constructor
  · intro hab
    by_contra hmny
    have hnext : y + 1 ≤ m * n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hmny)
    have hlog : Real.log ((y : ℝ) + 1) ≤ Real.log ((m * n : ℕ) : ℝ) := by
      have hcast : ((y : ℝ) + 1) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hnext
      exact Real.log_le_log (add_pos (Nat.cast_pos.mpr hy) zero_lt_one) hcast
    have hgap := mul_le_mul_of_nonneg_left ((log_nat_gap hy).trans hlog) hK
    have htwo : 2 ≤ K / ((y : ℝ) + 1) := by
      apply (le_div_iff₀ (add_pos (Nat.cast_pos.mpr hy) zero_lt_one)).mpr
      exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hyX) le_rfl) (by norm_num only)
    rw [hc, mul_add, mul_add, mul_one_div] at hgap
    have hf := (Nat.le_floor_iff (hμ y)).mp hab
    rw [Nat.cast_add] at hf
    linarith only [hgap, htwo, hf, Nat.lt_floor_add_one (K * Real.log m),
      Nat.lt_floor_add_one (K * Real.log n)]
  · intro hab
    apply (Nat.le_floor_iff (hμ y)).mpr
    rw [Nat.cast_add]
    refine (add_le_add (Nat.floor_le (hμ m)) (Nat.floor_le (hμ n))).trans ?_
    rw [← mul_add, ← hc]
    exact
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hm hn)) (Nat.cast_le.mpr hab)) hK

/-- For positive factors bounded by `X`, the sum of their indices is below
`4 * (X + 1)^2`. This allows an additive cutoff on this cyclic group without wraparound. -/
public theorem log_index_add_lt {X m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmX : m ≤ X) (hnX : n ≤ X) :
    logCutoffIndex X m + logCutoffIndex X n < 4 * (X + 1) ^ 2 := by
  let K := 2 * ((X : ℝ) + 1)
  have hK : 0 ≤ K := mul_nonneg (by norm_num only) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hbound (p : ℕ) (hp : 0 < p) (hpX : p ≤ X) : (logCutoffIndex X p : ℝ) ≤ K * X := by
    change (⌊K * Real.log p⌋₊ : ℝ) ≤ _
    refine (Nat.floor_le (mul_nonneg hK (Real.log_natCast_nonneg _))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK
    linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp),
      (Nat.cast_le.mpr hpX : (p : ℝ) ≤ X)]
  have h : ((logCutoffIndex X m + logCutoffIndex X n : ℕ) : ℝ) < ((4 * (X + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    dsimp only [K] at hbound
    nlinarith only [hbound m hm hmX, hbound n hn hnX, Nat.cast_nonneg (α := ℝ) X]
  exact_mod_cast h

/-- The indicator of the representatives from zero through `t` in the cyclic group. -/
@[expose]
public noncomputable def cyclicPrefix {D : ℕ} (t : ℕ) (j : ZMod D) : ℂ :=
  if j.val ≤ t then 1 else 0

/-- A coefficient of the inverse Fourier expansion of the cyclic prefix. -/
@[expose]
public noncomputable def prefixFourier {D : ℕ} [NeZero D] (t : ℕ) (b : ZMod D) : ℂ :=
  (D : ℂ)⁻¹ * ZMod.dft (cyclicPrefix t) b

/-- Invert the Fourier transform of the cyclic prefix. -/
private theorem prefix_fourier_eq {D : ℕ} [NeZero D] (t : ℕ) (k : ZMod D) :
    cyclicPrefix t k = ∑ b : ZMod D, prefixFourier t b * ZMod.stdAddChar (k * b) := by
  have h := congrFun (ZMod.dft.symm_apply_apply (cyclicPrefix (D := D) t)) k
  rw [ZMod.invDFT_apply] at h
  rw [← h, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [prefixFourier, smul_eq_mul, mul_comm b k]
  ring

/-- Expand the product cutoff as a sum of separated additive phases. Both factors are positive
and at most `X`. The size bound on the cyclic group prevents their indices from wrapping. -/
public theorem product_cutoff_dft {D X y m n : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D) (hy : 0 < y)
    (hyX : y ≤ X) (hm : 0 < m) (hn : 0 < n) (hmX : m ≤ X) (hnX : n ≤ X) :
    (if m * n ≤ y then (1 : ℂ) else 0) =
      ∑ b : ZMod D,
        prefixFourier (logCutoffIndex X y) b *
          (ZMod.stdAddChar ((logCutoffIndex X m : ZMod D) * b) *
            ZMod.stdAddChar ((logCutoffIndex X n : ZMod D) * b)) := by
  let k : ZMod D := ((logCutoffIndex X m + logCutoffIndex X n : ℕ) : ZMod D)
  have hk : k.val = logCutoffIndex X m + logCutoffIndex X n := by
    change (((logCutoffIndex X m + logCutoffIndex X n : ℕ) : ZMod D)).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((log_index_add_lt hm hn hmX hnX).trans_le hD)]
  have h := prefix_fourier_eq (logCutoffIndex X y) k
  simp only [cyclicPrefix, hk, log_cutoff_iff hy hyX hm hn] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro b _
  rw [show k = (logCutoffIndex X m : ZMod D) + (logCutoffIndex X n : ZMod D) from Nat.cast_add ..,
    add_mul, AddChar.map_add_eq_mul]

/-- Separate the product-truncated bilinear sum into products of two ordinary sums.
The coefficient of each frequency depends on the cutoff, while the two twisted
coefficient sequences depend only on the frequency and the common bound `X`. -/
public theorem bilinear_cutoff_dft {D X y : ℕ} [NeZero D] (hD : 4 * (X + 1) ^ 2 ≤ D) (hy : 0 < y)
    (hyX : y ≤ X) (S T : Finset ℕ) (hS : S ⊆ Finset.Icc 1 X) (hT : T ⊆ Finset.Icc 1 X)
    (a c : ℕ → ℂ) :
    (∑ m ∈ S, ∑ n ∈ T, (if m * n ≤ y then (1 : ℂ) else 0) * (a m * c n)) =
      ∑ b : ZMod D,
        prefixFourier (logCutoffIndex X y) b *
          ((∑ m ∈ S, a m * ZMod.stdAddChar ((logCutoffIndex X m : ZMod D) * b)) *
            ∑ n ∈ T, c n * ZMod.stdAddChar ((logCutoffIndex X n : ZMod D) * b)) := by
  let A (b : ZMod D) (m : ℕ) := a m * ZMod.stdAddChar ((logCutoffIndex X m : ZMod D) * b)
  let B (b : ZMod D) (n : ℕ) := c n * ZMod.stdAddChar ((logCutoffIndex X n : ZMod D) * b)
  let K (b : ZMod D) := prefixFourier (logCutoffIndex X y) b
  calc
    _ = ∑ m ∈ S, ∑ n ∈ T, ∑ b : ZMod D, K b * (A b m * B b n) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hm₁, hmX⟩ := Finset.mem_Icc.mp (hS hm)
      obtain ⟨hn₁, hnX⟩ := Finset.mem_Icc.mp (hT hn)
      rw [product_cutoff_dft hD hy hyX hm₁ hn₁ hmX hnX, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [K, A, B]
      ring
    _ = ∑ b : ZMod D, ∑ m ∈ S, ∑ n ∈ T, K b * (A b m * B b n) := by
      simp_rw [Finset.sum_comm (s := T) (t := Finset.univ)]
      exact Finset.sum_comm
    _ = _ := by
      change _ = ∑ b : ZMod D, K b * ((∑ m ∈ S, A b m) * ∑ n ∈ T, B b n)
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
