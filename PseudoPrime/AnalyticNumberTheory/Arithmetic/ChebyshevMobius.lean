/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import all PseudoPrime.Analysis.LogAtanhTicks
import PseudoPrime.Combinatorics.StirlingBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-! # Möbius inversion for finite Chebyshev anchor bounds -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

private theorem sum_over_products {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A) :
    (∑ t ∈ Finset.Ioc 0 n, ∑ p ∈ t.divisorsAntidiagonal, f p.1 p.2) =
      ∑ d ∈ Finset.Ioc 0 n, ∑ m ∈ Finset.Ioc 0 (n / d), f d m := by
  rw [← Finset.sum_sigma (f := fun a : Σ _ : ℕ, ℕ × ℕ ↦ f a.2.1 a.2.2), ←
    Finset.sum_sigma (f := fun a : Σ _ : ℕ, ℕ ↦ f a.1 a.2)]
  apply Finset.sum_bij (fun a _ ↦ ⟨a.2.1, a.2.2⟩)
  · rintro ⟨t, d, m⟩ ht
    obtain ⟨htn, hpair⟩ := Finset.mem_sigma.mp ht
    have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hpair)
    have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hpair)
    have hdm : d * m ≤ n :=
      (Nat.mem_divisorsAntidiagonal.mp hpair).1.le.trans (Finset.mem_Ioc.mp htn).2
    exact
      Finset.mem_sigma.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hd, (Nat.le_mul_of_pos_right d hm).trans hdm⟩,
          Finset.mem_Ioc.mpr ⟨hm, (Nat.le_div_iff_mul_le hd).mpr ((Nat.mul_comm m d).trans_le hdm)⟩⟩
  · rintro ⟨t, p⟩ ht ⟨u, q⟩ hu h
    have hpair : p = q := Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
    have ht' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ht).2).1
    have hu' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hu).2).1
    subst q
    exact Sigma.ext (ht'.symm.trans hu') HEq.rfl
  · rintro ⟨d, m⟩ hp
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hp
    have hd' := (Finset.mem_Ioc.mp hd).1
    have hm' := Finset.mem_Ioc.mp hm
    have hpos := Nat.mul_pos hd' hm'.1
    have hdm := (Nat.mul_comm d m).le.trans ((Nat.le_div_iff_mul_le hd').mp hm'.2)
    exact
      ⟨⟨d * m, d, m⟩,
        Finset.mem_sigma.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hpos, hdm⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩,
        rfl⟩
  · exact fun _ _ ↦ rfl

private theorem sum_hyperbola_tail {A : Type*} [AddCommMonoid A] (n k : ℕ) (f : ℕ → ℕ → A) :
    (∑ d ∈ Finset.Ioc k n, ∑ m ∈ Finset.Ioc 0 (n / d), f d m) =
      ∑ m ∈ Finset.Ioc 0 (n / (k + 1)), ∑ d ∈ Finset.Ioc k (n / m), f d m := by
  rw [← Finset.sum_sigma (f := fun a : Σ _ : ℕ, ℕ ↦ f a.1 a.2), ←
    Finset.sum_sigma (f := fun a : Σ _ : ℕ, ℕ ↦ f a.2 a.1)]
  have hforward {d m : ℕ} (hd : d ∈ Finset.Ioc k n) (hm : m ∈ Finset.Ioc 0 (n / d)) :
    m ∈ Finset.Ioc 0 (n / (k + 1)) ∧ d ∈ Finset.Ioc k (n / m) := by
    obtain ⟨hkd, _⟩ := Finset.mem_Ioc.mp hd
    obtain ⟨hm₀, hmb⟩ := Finset.mem_Ioc.mp hm
    have hprod := (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hkd)).mp hmb
    have hcut := (Nat.mul_le_mul_left m (Nat.succ_le_of_lt hkd)).trans hprod
    exact
      ⟨Finset.mem_Ioc.mpr ⟨hm₀, (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hcut⟩,
        Finset.mem_Ioc.mpr
          ⟨hkd, (Nat.le_div_iff_mul_le hm₀).mpr ((Nat.mul_comm d m).le.trans hprod)⟩⟩
  apply Finset.sum_bij (fun a _ ↦ ⟨a.2, a.1⟩)
  · intro a ha
    have h := Finset.mem_sigma.mp ha
    exact Finset.mem_sigma.mpr (hforward h.1 h.2)
  · intro a _ b _ h
    exact congrArg (fun c : Σ _ : ℕ, ℕ ↦ (⟨c.2, c.1⟩ : Σ _ : ℕ, ℕ)) h
  · rintro ⟨m, d⟩ h
    obtain ⟨hm, hd⟩ := Finset.mem_sigma.mp h
    have hm₀ := (Finset.mem_Ioc.mp hm).1
    obtain ⟨hkd, hdb⟩ := Finset.mem_Ioc.mp hd
    have hprod := (Nat.le_div_iff_mul_le hm₀).mp hdb
    have hd₀ := Nat.zero_lt_of_lt hkd
    exact
      ⟨⟨d, m⟩,
        Finset.mem_sigma.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hkd, (Nat.le_mul_of_pos_right d hm₀).trans hprod⟩,
            Finset.mem_Ioc.mpr
              ⟨hm₀, (Nat.le_div_iff_mul_le hd₀).mpr ((Nat.mul_comm m d).le.trans hprod)⟩⟩,
        rfl⟩
  · exact fun _ _ ↦ rfl

/-- The Mertens prefix at `n` is the integer sum of the Möbius function over
positive integers through `n`. Prefix differences supply the weights of
the quotient blocks in the finite Chebyshev sum. -/
public def mobiusPrefix (n : ℕ) : ℤ :=
  ∑ d ∈ Finset.Ioc 0 n, ArithmeticFunction.moebius d

/-- The difference of two Mertens prefixes is the sum over the intervening
Möbius interval. Segmented evaluators use this to supply prefix increments. -/
public theorem mobius_prefix_sub {a b : ℕ} (h : a ≤ b) :
    mobiusPrefix b - mobiusPrefix a = ∑ d ∈ Finset.Ioc a b, ArithmeticFunction.moebius d := by
  unfold mobiusPrefix
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) h, add_sub_cancel_left]

/-- Two consecutive Mertens prefixes recover their intervening Möbius
value. Verified prefix tables can therefore supply the Möbius lookup. -/
public theorem mobius_prefix_adjacent (n : ℕ) :
    mobiusPrefix (n + 1) - mobiusPrefix n = ArithmeticFunction.moebius (n + 1) := by
  rw [mobius_prefix_sub (Nat.le_succ n), Nat.Ioc_succ_singleton, Finset.sum_singleton]

/-- Recover an individual Möbius value from adjacent entries of a
proposed Mertens table. Only positive indices are used in the sums. -/
@[expose]
public def mobiusFromPrefix (values : ℕ → ℤ) (m : ℕ) : ℤ :=
  values m - values (m - 1)

/-- Correct prefix entries through `bound` suffice to recover each
positive Möbius value through that bound. -/
public theorem mobius_from_prefix_eq {bound : ℕ} (values : ℕ → ℤ)
    (h : ∀ m ≤ bound, values m = mobiusPrefix m) {m : ℕ} (hm : 0 < m) (hb : m ≤ bound) :
    mobiusFromPrefix values m = ArithmeticFunction.moebius m := by
  have he : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hs := mobius_prefix_adjacent (m - 1)
  rw [he] at hs
  rw [mobiusFromPrefix, h m hb, h (m - 1) ((Nat.sub_le _ _).trans hb), hs]

/-- Removing a prime factor `p` from an integer `p * m` either leaves
another copy of `p`, giving zero Möbius value, or negates the Möbius
value at `m`. This is the update for a certified small-prefix factor table. -/
public theorem moebius_mul_prime_step {p m : ℕ} (hp : p.Prime) :
    ArithmeticFunction.moebius (p * m) = if p ∣ m then 0 else -ArithmeticFunction.moebius m := by
  by_cases hd : p ∣ m
  · rw [ite_eq_left hd]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hs
    exact
      (Nat.squarefree_iff_prime_squarefree.mp hs p hp)
        (by simpa only [pow_two] using Nat.mul_dvd_mul_left p hd)
  · rw [ite_eq_right hd,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr hd),
      ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]

/-- A table of Möbius values through `base` is exact if the value at one is
correct and each other positive entry can be obtained by removing a
certified prime factor. The quotient is smaller, making the checks usable
in order when computing the small Mertens prefixes. -/
public theorem moebius_of_factor_checks {base : ℕ} (values : ℕ → ℤ) (hone : values 1 = 1)
    (hstep :
      ∀ n,
        2 ≤ n → n ≤ base → ∃ p m, p.Prime ∧ n = p * m ∧ values n = if p ∣ m then 0 else -values m) :
    ∀ n, 1 ≤ n → n ≤ base → values n = ArithmeticFunction.moebius n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hb
    by_cases h : n = 1
    · rw [h, hone, ArithmeticFunction.moebius_apply_one]
    obtain ⟨p, m, hp, he, hv⟩ := hstep n (lt_of_le_of_ne hn (Ne.symm h)) hb
    have hm₀ : 0 < m :=
      Nat.pos_of_ne_zero (fun hm ↦ (Nat.ne_of_gt hn) (by rw [he, hm, Nat.mul_zero]))
    have hmn : m < n := by
      simpa only [Nat.one_mul, ← he] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm₀
    rw [hv, ih m hmn hm₀ (hmn.le.trans hb), he, moebius_mul_prime_step hp]

/-- Correct Möbius entries and adjacent integer prefix updates certify the
small Mertens prefix table. This supplies the base case for verifying the
large quotient entries independently. -/
public theorem mobius_prefix_of_small_checks {base : ℕ} (mu values : ℕ → ℤ)
    (hmu : ∀ n, 1 ≤ n → n ≤ base → mu n = ArithmeticFunction.moebius n) (hzero : values 0 = 0)
    (hstep : ∀ n < base, values (n + 1) = values n + mu (n + 1)) :
    ∀ n ≤ base, values n = mobiusPrefix n := by
  intro n
  induction n with
  | zero => simp only [mobiusPrefix, hzero, Finset.Ioc_self, Finset.sum_empty, implies_true]
  | succ n ih =>
    intro hn
    rw [hstep n hn, ih (Nat.le_of_succ_le hn), hmu (n + 1) (Nat.succ_pos n) hn]
    have h :=
      Finset.sum_Ioc_consecutive (f := ArithmeticFunction.moebius) (Nat.zero_le n) (Nat.le_succ n)
    simpa only [mobiusPrefix, Nat.Ioc_succ_singleton, Finset.sum_singleton] using h

private theorem psi_divisor_sum (n : ℕ) :
    Chebyshev.psi n =
      ∑ d ∈ Finset.Ioc 0 n,
        ∑ m ∈ Finset.Ioc 0 (n / d), (ArithmeticFunction.moebius d : ℝ) * Real.log m := by
  rw [← sum_over_products, Chebyshev.psi, Nat.floor_natCast]
  apply Finset.sum_congr rfl
  intro t _
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]

/-- At an integer cutoff `n`, the Chebyshev function is a short factorial
logarithm sum and a quotient-indexed Mertens sum when `k` is near `sqrt n`.
Möbius inversion supplies the product-indexed sum, then the terms with
divisor greater than `k` are regrouped by the complementary factor. -/
public theorem psi_mobius_split {n k : ℕ} (hk : k ≤ n) :
    Chebyshev.psi n =
      (∑ d ∈ Finset.Ioc 0 k,
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d).factorial : ℝ)) +
        ∑ m ∈ Finset.Ioc 0 (n / (k + 1)),
          ((mobiusPrefix (n / m) - mobiusPrefix k : ℤ) : ℝ) * Real.log m := by
  rw [psi_divisor_sum, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le k) hk, sum_hyperbola_tail]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.mul_sum, Real.sum_log_eq_log_factorial]
  · apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hm₀, hmb⟩ := Finset.mem_Ioc.mp hm
    have hmk := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hmb
    have hk' : k ≤ n / m :=
      (Nat.le_div_iff_mul_le hm₀).mpr
        ((Nat.mul_comm k m).le.trans ((Nat.mul_le_mul_left m (Nat.le_succ k)).trans hmk))
    rw [← Finset.sum_mul, mobius_prefix_sub hk', Int.cast_sum]

/-- For `1 ≤ k ≤ n`, compute the Mertens prefix at `n` from smaller prefixes
at the large quotients and individual Möbius values at the small quotients.
The identity follows by summing Möbius over the integer hyperbola. It
supports the recursive prefix computation used in the Chebyshev anchor. -/
public theorem mobius_prefix_split {n k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ n) :
    mobiusPrefix n =
      1 - (∑ d ∈ Finset.Ioc 1 k, mobiusPrefix (n / d)) -
        ∑ m ∈ Finset.Ioc 0 (n / (k + 1)), ((n / m - k : ℕ) : ℤ) * ArithmeticFunction.moebius m := by
  have hsum : (∑ d ∈ Finset.Ioc 0 n, mobiusPrefix (n / d)) = 1 := by
    unfold mobiusPrefix
    rw [sum_hyperbola_tail n 0 (fun _ m ↦ ArithmeticFunction.moebius m)]
    simp only [Nat.zero_add, Nat.div_one, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
      nsmul_eq_mul]
    simpa only [mul_comm, Int.cast_id] using
      ArithmeticFunction.sum_Ioc_moebius_mul_div_eq_one (R := ℤ)
        (Nat.ne_of_gt ((by decide : 0 < 1).trans_le (hk₀.trans hk)))
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le k) hk, ←
    Finset.sum_Ioc_consecutive _ (by decide : 0 ≤ 1) hk₀,
    show Finset.Ioc 0 1 = ({1} : Finset ℕ) from by decide, Finset.sum_singleton,
    Nat.div_one] at hsum
  have htail :
    (∑ d ∈ Finset.Ioc k n, mobiusPrefix (n / d)) =
      ∑ m ∈ Finset.Ioc 0 (n / (k + 1)), ((n / m - k : ℕ) : ℤ) * ArithmeticFunction.moebius m := by
    unfold mobiusPrefix
    rw [sum_hyperbola_tail n k (fun _ m ↦ ArithmeticFunction.moebius m)]
    simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  rw [htail] at hsum
  linarith only [hsum]

/-- A table of proposed Mertens prefixes agrees with the true prefixes on
the floor quotients of `n` if its small entries are correct and the
hyperbola recurrence checks at each larger entry. Recursive arguments
remain floor quotients and decrease, so other large entries are unneeded. -/
public theorem mobius_prefix_of_quotient_checks {n base : ℕ} (values : ℕ → ℤ)
    (hsmall : ∀ m ≤ base, values m = mobiusPrefix m)
    (hlarge :
      ∀ i,
        0 < i →
          base < n / i →
            let x := n / i
            let k := x.sqrt
            values x =
              1 - (∑ d ∈ Finset.Ioc 1 k, values (x / d)) -
                ∑ m ∈ Finset.Ioc 0 (x / (k + 1)),
                  ((x / m - k : ℕ) : ℤ) * ArithmeticFunction.moebius m) :
    ∀ i, 0 < i → values (n / i) = mobiusPrefix (n / i) := by
  have hall : ∀ x, (∃ i > 0, n / i = x) → values x = mobiusPrefix x := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      rintro ⟨i, hi, rfl⟩
      by_cases hb : n / i ≤ base
      · exact hsmall _ hb
      have hx := Nat.zero_lt_of_lt (lt_of_not_ge hb)
      have hrec := hlarge i hi (lt_of_not_ge hb)
      rw [hrec, mobius_prefix_split (Nat.sqrt_pos.mpr hx) (Nat.sqrt_le_self _)]
      have hsum :
        (∑ d ∈ Finset.Ioc 1 (n / i).sqrt, values (n / i / d)) =
          ∑ d ∈ Finset.Ioc 1 (n / i).sqrt, mobiusPrefix (n / i / d) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd₀ := (Finset.mem_Ioc.mp hd).1
        exact
          ih (n / i / d) (Nat.div_lt_self hx hd₀)
            ⟨i * d, Nat.mul_pos hi (Nat.zero_lt_of_lt hd₀), by rw [Nat.div_div_eq_div_mul]⟩
      rw [hsum]
  exact fun i hi ↦ hall _ ⟨i, hi, rfl⟩

/-- Sum the entries with indices in `(a,b]` by a left fold over the offsets.
This is the executable sum used for a single Mertens recurrence row. -/
private def sumIoc (a b : ℕ) (f : ℕ → ℤ) : ℤ :=
  (List.range (b - a)).foldl (fun s i ↦ s + f (a + 1 + i)) 0

/-- The offset fold computes the corresponding finite interval sum. -/
private theorem sum_ioc_eq (a b : ℕ) (f : ℕ → ℤ) : sumIoc a b f = ∑ i ∈ Finset.Ioc a b, f i := by
  have hset : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff]
  rw [hset, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_succ_eq_sub]
  unfold sumIoc
  generalize b - a = k
  induction k with
  | zero => simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      ih]

/-- Evaluate the square-root-split Mertens recurrence at `x`. The lookup
function `values` supplies smaller Mertens prefixes and `mu` supplies individual
Möbius values. Both sums are executable, and a row returns one signed integer. -/
public def mertensQuotientRow (values mu : ℕ → ℤ) (x : ℕ) : ℤ :=
  let k := x.sqrt
  1 - sumIoc 1 k (fun d ↦ values (x / d)) -
    sumIoc 0 (x / (k + 1)) (fun m ↦ ((x / m - k : ℕ) : ℤ) * mu m)

/-- Both arguments of the square-root split are controlled by the square
root of the row index. Hence larger Mertens rows need no larger individual
Möbius values than the factorial contribution does. -/
public theorem mertens_row_mu_le_sqrt (x : ℕ) : x / (x.sqrt + 1) ≤ x.sqrt := by
  apply Nat.le_of_lt_succ
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_succ_sqrt x)

/-- Given correct entries in the two lookup ranges, the executable
recurrence row equals the Mertens prefix at its positive argument. -/
public theorem mertens_quotient_row_eq {x : ℕ} (hx : 0 < x) (values mu : ℕ → ℤ)
    (hvalues : ∀ d, 1 < d → d ≤ x.sqrt → values (x / d) = mobiusPrefix (x / d))
    (hmu : ∀ m, 0 < m → m ≤ x / (x.sqrt + 1) → mu m = ArithmeticFunction.moebius m) :
    mertensQuotientRow values mu x = mobiusPrefix x := by
  rw [mobius_prefix_split (Nat.sqrt_pos.mpr hx) (Nat.sqrt_le_self _)]
  simp only [mertensQuotientRow, sum_ioc_eq]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro d hd
    exact hvalues d (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp hd).2
  · apply Finset.sum_congr rfl
    intro m hm
    rw [hmu m (Finset.mem_Ioc.mp hm).1 (Finset.mem_Ioc.mp hm).2]

/-- Correct small quotient entries and executable recurrence rows suffice
for all floor quotients indexed by `i ≥ 2`. Dividing a row argument by
`d ≥ 2` stays in this family and strictly decreases the argument. All individual
Möbius entries are at most `sqrt n`, independently of the small-prefix cutoff. -/
public theorem mobius_prefix_of_sparse_rows {n base : ℕ} (values mu : ℕ → ℤ)
    (hmu : ∀ m, 0 < m → m ≤ n.sqrt → mu m = ArithmeticFunction.moebius m)
    (hsmall : ∀ i, 2 ≤ i → n / i ≤ base → values (n / i) = mobiusPrefix (n / i))
    (hrows : ∀ i, 2 ≤ i → base < n / i → values (n / i) = mertensQuotientRow values mu (n / i)) :
    ∀ i, 2 ≤ i → values (n / i) = mobiusPrefix (n / i) := by
  have hall : ∀ x, (∃ i, 2 ≤ i ∧ n / i = x) → values x = mobiusPrefix x := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      rintro ⟨i, hi, rfl⟩
      by_cases hb : n / i ≤ base
      · exact hsmall i hi hb
      have hx := Nat.zero_lt_of_lt (lt_of_not_ge hb)
      rw [hrows i hi (lt_of_not_ge hb)]
      apply mertens_quotient_row_eq hx
      · intro d hd _
        have hid := hi.trans (Nat.le_mul_of_pos_right i (Nat.zero_lt_of_lt hd))
        exact ih (n / i / d) (Nat.div_lt_self hx hd) ⟨i * d, hid, by rw [Nat.div_div_eq_div_mul]⟩
      · intro m hm hmb
        exact
          hmu m hm
            (hmb.trans ((mertens_row_mu_le_sqrt _).trans (Nat.sqrt_le_sqrt (Nat.div_le_self _ _))))
  exact fun i hi ↦ hall _ ⟨i, hi, rfl⟩

/-- A floor quotient above the square root has a unique denominator.
That denominator is at most the square root and can be recovered by
dividing the original numerator by the quotient. -/
public theorem floor_quotient_large_slot {n i : ℕ} (hi : 0 < i) (h : n.sqrt < n / i) :
    i ≤ n.sqrt ∧ n / (n / i) = i := by
  have hprod := Nat.div_mul_le_self n i
  have his : i ≤ n.sqrt := by
    by_contra hi'
    have hi' := Nat.succ_le_of_lt (lt_of_not_ge hi')
    exact
      (not_lt_of_ge ((Nat.mul_le_mul (Nat.succ_le_of_lt h) hi').trans hprod)) (Nat.lt_succ_sqrt n)
  have hpos := (Nat.zero_le n.sqrt).trans_lt h
  have hlo := (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_comm i (n / i)).trans_le hprod)
  have htop := (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self (n / i))
  have hmul : (n / i + 1) * i ≤ (i + 1) * (n / i) := by
    rw [Nat.mul_comm (n / i + 1) i, Nat.mul_succ, Nat.succ_mul]
    exact Nat.add_le_add_left (his.trans h.le) _
  exact
    ⟨his,
      Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (htop.trans_le hmul)))
        hlo⟩

/-- Look up a Mertens prefix in two tables indexed through `sqrt n`.
Small arguments use their own indices and larger floor quotients use
their recovered denominators. -/
@[expose]
public def floorQuotientLookup (n : ℕ) (small large : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x ≤ n.sqrt then small x else large (n / x)

/-- At a positive denominator the compact lookup agrees with the table
entry indexed by the small quotient or by the denominator itself. -/
public theorem floor_quotient_lookup {n i : ℕ} (hi : 0 < i) (small large : ℕ → ℤ) :
    floorQuotientLookup n small large (n / i) =
      if n / i ≤ n.sqrt then small (n / i) else large i := by
  by_cases h : n / i ≤ n.sqrt
  · simp only [floorQuotientLookup, ite_eq_left h]
  · simp only [floorQuotientLookup, ite_eq_right h,
      (floor_quotient_large_slot hi (lt_of_not_ge h)).2]

/-- A dense small-prefix table and a table of larger quotients indexed by
their denominators suffice for the log-weighted sum. Only denominators
from two through the square root require recurrence checks. -/
public theorem mobius_prefix_of_compact_rows {n : ℕ} (small large mu : ℕ → ℤ)
    (hmu : ∀ m, 0 < m → m ≤ n.sqrt → mu m = ArithmeticFunction.moebius m)
    (hsmall : ∀ x ≤ n.sqrt, small x = mobiusPrefix x)
    (hrows :
      ∀ i,
        2 ≤ i →
          i ≤ n.sqrt →
          n.sqrt < n / i →
          large i = mertensQuotientRow (floorQuotientLookup n small large) mu (n / i)) :
    ∀ i, 2 ≤ i → floorQuotientLookup n small large (n / i) = mobiusPrefix (n / i) := by
  apply mobius_prefix_of_sparse_rows (base := n.sqrt) _ mu hmu
  · intro i _ hi
    rw [floorQuotientLookup, ite_eq_left hi, hsmall _ hi]
  · intro i hi hx
    have hp := (by decide : 0 < 2).trans_le hi
    rw [floor_quotient_lookup hp, ite_eq_right (not_le_of_gt hx)]
    exact hrows i hi (floor_quotient_large_slot hp hx).1 hx

/-- The part of a square-root-split recurrence on indices in `(a,b]`.
The caller supplies the last large-quotient denominator `cutoff` and the
square root `k` of this row. A large lookup uses the product of the two
denominators, and a zero Möbius coefficient skips its division. -/
public def mertensRowPart (n cutoff i k a b : ℕ) (small large mu : ℕ → ℤ) : ℤ :=
  let x := n / i
  sumIoc (max 1 a) (max 1 (min b k))
      (fun d ↦ if i * d ≤ cutoff then large (i * d) else small (x / d)) +
    sumIoc a (min b (x / (k + 1))) (fun m ↦ if mu m = 0 then 0 else ((x / m - k : ℕ) : ℤ) * mu m)

/-- Splitting a finite interval at an intermediate endpoint works even
when the upper endpoint is truncated. -/
private theorem sum_ioc_min_split (a b c k : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℤ) :
    sumIoc a (min b k) f + sumIoc b (min c k) f = sumIoc a (min c k) f := by
  simp only [sum_ioc_eq]
  by_cases h : b ≤ k
  · rw [min_eq_left h, Finset.sum_Ioc_consecutive f hab (le_min hbc h)]
  · have hbk := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hbk, min_eq_right (hbk.trans hbc), Finset.Ioc_eq_empty_of_le hbk,
      Finset.sum_empty, add_zero]

/-- The left sum of a recurrence starts at index two, even when the
requested interval crosses index one. -/
private theorem sum_ioc_left_split (a b c k : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℤ) :
    sumIoc (max 1 a) (max 1 (min b k)) f + sumIoc (max 1 b) (max 1 (min c k)) f =
      sumIoc (max 1 a) (max 1 (min c k)) f := by
  rw [max_min_distrib_left, max_min_distrib_left]
  exact
    sum_ioc_min_split (max 1 a) (max 1 b) (max 1 c) (max 1 k) (max_le_max_left 1 hab)
      (max_le_max_left 1 hbc) f

/-- Adjacent pieces of one recurrence row add to the combined piece.
Thus a wide row can be verified in bounded independent pieces. -/
public theorem mertens_row_part_add (n cutoff i k a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (small large mu : ℕ → ℤ) :
    mertensRowPart n cutoff i k a b small large mu +
        mertensRowPart n cutoff i k b c small large mu =
      mertensRowPart n cutoff i k a c small large mu := by
  simp only [mertensRowPart]
  rw [add_add_add_comm, sum_ioc_left_split _ _ _ _ hab hbc, sum_ioc_min_split _ _ _ _ hab hbc]

/-- Multiplying denominators gives a direct lookup of the same floor
quotient, using the small table past the last large denominator. -/
private theorem floor_lookup_product {n cutoff i d : ℕ} (hi : 0 < i) (hd : 0 < d)
    (hc : cutoff = n / (n.sqrt + 1)) (small large : ℕ → ℤ) :
    (if i * d ≤ cutoff then large (i * d) else small (n / i / d)) =
      floorQuotientLookup n small large (n / i / d) := by
  have hp := Nat.mul_pos hi hd
  have hiff : i * d ≤ cutoff ↔ n.sqrt < n / (i * d) := by
    rw [hc, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (Nat.succ_pos n.sqrt),
      Nat.le_div_iff_mul_le hp, Nat.mul_comm]
  rw [Nat.div_div_eq_div_mul, floor_quotient_lookup hp]
  by_cases h : i * d ≤ cutoff
  · rw [ite_eq_left h, ite_eq_right (not_le_of_gt (hiff.mp h))]
  · rw [ite_eq_right h, ite_eq_left (le_of_not_gt (h ∘ hiff.mpr))]

/-- With the correct split and cutoff, one minus the full row part is
the original compact recurrence. The supplied root avoids reducing
the same square root separately in each numerical piece. -/
public theorem mertens_row_of_part {n cutoff i k : ℕ} (hi : 0 < i) (hc : cutoff = n / (n.sqrt + 1))
    (hk : k = (n / i).sqrt) (small large mu : ℕ → ℤ) :
    mertensQuotientRow (floorQuotientLookup n small large) mu (n / i) =
      1 - mertensRowPart n cutoff i k 0 k small large mu := by
  subst k
  let x := n / i
  let k := x.sqrt
  have hr : x / (k + 1) ≤ k := mertens_row_mu_le_sqrt x
  change
    1 - sumIoc 1 k (fun d ↦ floorQuotientLookup n small large (x / d)) -
        sumIoc 0 (x / (k + 1)) (fun m ↦ ((x / m - k : ℕ) : ℤ) * mu m) =
      _
  simp only [mertensRowPart]
  change
    _ =
      1 -
        (sumIoc (max 1 0) (max 1 (min k k))
            (fun d ↦ if i * d ≤ cutoff then large (i * d) else small (x / d)) +
          sumIoc 0 (min k (x / (k + 1)))
            (fun m ↦ if mu m = 0 then 0 else ((x / m - k : ℕ) : ℤ) * mu m))
  rw [max_eq_left (Nat.zero_le 1), min_self, min_eq_right hr, ← sub_sub]
  congr 1
  · rw [sum_ioc_eq, sum_ioc_eq]
    have hs : Finset.Ioc 1 (max 1 k) = Finset.Ioc 1 k := by
      by_cases h : 1 ≤ k
      · rw [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h), Finset.Ioc_self,
          Finset.Ioc_eq_empty_of_le (le_of_not_ge h)]
    rw [hs]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    exact
      (floor_lookup_product hi ((by decide : 0 < 1).trans (Finset.mem_Ioc.mp hd).1) hc small
          large).symm
  · rw [sum_ioc_eq, sum_ioc_eq]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : mu m = 0
    · rw [ite_eq_left hm, hm, mul_zero]
    · rw [ite_eq_right hm]

/-- Sum the independently checked parts along a monotone partition of
a recurrence row. An interval of zero width contributes zero. -/
public theorem mertens_row_part_blocks {n cutoff i k count : ℕ} (edge : ℕ → ℕ) (h0 : edge 0 = 0)
    (hmono : Monotone edge) (hend : edge count = k) (small large mu : ℕ → ℤ) :
    (∑ j ∈ Finset.range count, mertensRowPart n cutoff i k (edge j) (edge (j + 1)) small large mu) =
      mertensRowPart n cutoff i k 0 k small large mu := by
  have hsum :
    ∀ m,
      (∑ j ∈ Finset.range m, mertensRowPart n cutoff i k (edge j) (edge (j + 1)) small large mu) =
        mertensRowPart n cutoff i k 0 (edge m) small large mu := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, h0, mertensRowPart,
        max_eq_left (Nat.zero_le 1), Nat.zero_min, sumIoc, Nat.sub_self, List.range_zero,
        List.foldl_nil, add_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        mertens_row_part_add _ _ _ _ _ _ _ (Nat.zero_le _) (hmono (Nat.le_succ _))]
  rw [hsum count, hend]

/-- A separately checked set of row parts gives the scalar recurrence
value. The partition starts at zero and ends at the row's square root. -/
public theorem mertens_row_of_blocks {n cutoff i k count : ℕ} (hi : 0 < i)
    (hc : cutoff = n / (n.sqrt + 1)) (hk : k = (n / i).sqrt) (edge : ℕ → ℕ) (h0 : edge 0 = 0)
    (hmono : Monotone edge) (hend : edge count = k) (small large mu : ℕ → ℤ) :
    mertensQuotientRow (floorQuotientLookup n small large) mu (n / i) =
      1 -
        ∑ j ∈ Finset.range count,
          mertensRowPart n cutoff i k (edge j) (edge (j + 1)) small large mu := by
  rw [mertens_row_of_part hi hc hk, mertens_row_part_blocks edge h0 hmono hend]

private theorem stirling_constant_ticks :
    (1010104829019 : ℝ) ≤ 1099511627776 * Real.log (2 * Real.pi) / 2 ∧
      1099511627776 * Real.log (2 * Real.pi) / 2 ≤ (1011852861729 : ℝ) := by
  have hl := (Analysis.log_ratio_ticks_sound (num := 628) (den := 100) (by decide) (by decide)).1
  have hu := (Analysis.log_ratio_ticks_sound (num := 630) (den := 100) (by decide) (by decide)).2
  rw [show (Analysis.logRatioTicks 628 100).1 = 2020209658039 by decide +kernel] at hl
  rw [show (Analysis.logRatioTicks 630 100).2 = 2023705723458 by decide +kernel] at hu
  simp only [Nat.cast_ofNat] at hl hu
  have h₀ :=
    Real.log_le_log (by norm_num only : (0 : ℝ) < 628 / 100)
      (show (628 / 100 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_d2])
  have h₁ :=
    Real.log_le_log (mul_pos (by norm_num only : (0 : ℝ) < 2) Real.pi_pos)
      (show 2 * Real.pi ≤ (630 / 100 : ℝ) by linarith only [Real.pi_lt_d2])
  exact ⟨by linarith only [hl, h₀], by linarith only [hu, h₁]⟩

/-- Fixed-point lower and upper ticks at scale `2^40` for the factorial
logarithm. Use the rounded logarithm of `n`, fixed brackets for the
Stirling constant and an upward tick bound on the remainder. The
Chebyshev anchor uses this inexpensive substitute for large factorials. -/
public def mobiusFactorialTicks (n : ℕ) : ℤ × ℤ :=
  let t := Analysis.logRatioTicks n 1
  let q : ℤ := 1099511627776
  ((n : ℤ) * ((t.1 : ℤ) - q) + (t.1 / 2 : ℕ) + 1010104829019,
    (n : ℤ) * ((t.2 : ℤ) - q) + Analysis.divUp t.2 2 + 1011852861729 +
      Analysis.divUp 1099511627776 (12 * n))

/-- For positive natural `n`, the integer factorial ticks enclose
`2^40 * log(n!)`. Both logarithmic roundings and the Stirling error
are retained outward before the signed Möbius sum is formed. -/
public theorem mobius_factorial_ticks_sound {n : ℕ} (hn : 0 < n) :
    ((mobiusFactorialTicks n).1 : ℝ) ≤ 1099511627776 * Real.log (n.factorial : ℝ) ∧
      1099511627776 * Real.log (n.factorial : ℝ) ≤ ((mobiusFactorialTicks n).2 : ℝ) := by
  let t := Analysis.logRatioTicks n 1
  have ht := Analysis.log_ratio_ticks_sound (num := n) (den := 1) (by decide) hn
  simp only [Nat.cast_one, div_one] at ht
  have hl := mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hu := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hhalf₀ :=
    (Analysis.div_down_le (a := t.1) (by decide : 0 < 2)).trans
      (div_le_div_of_nonneg_right ht.1 (by norm_num only))
  have hhalf₁ :=
    (div_le_div_of_nonneg_right ht.2 (by norm_num only : (0 : ℝ) ≤ 2)).trans
      (Analysis.div_le_up (by decide : 0 < 2))
  have herr := Analysis.div_le_up (a := 1099511627776) (Nat.mul_pos (by decide : 0 < 12) hn)
  have hS₀ :=
    mul_le_mul_of_nonneg_left (Stirling.le_log_factorial_stirling hn.ne')
      (show (0 : ℝ) ≤ 1099511627776 by norm_num only)
  have hS₁ :=
    mul_le_mul_of_nonneg_left (Combinatorics.log_factorial_stirling_le hn.ne')
      (show (0 : ℝ) ≤ 1099511627776 by norm_num only)
  simp only [Nat.cast_ofNat] at hhalf₀ hhalf₁
  simp only [Nat.cast_mul, Nat.cast_ofNat] at herr
  rw [show (1099511627776 : ℝ) / (12 * n) = 1099511627776 * (1 / (12 * n)) by ring] at herr
  have hC := stirling_constant_ticks
  simp only [mobiusFactorialTicks, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat]
  exact ⟨by linarith only [hS₀, hl, hhalf₀, hC.1], by linarith only [hS₁, hu, hhalf₁, hC.2, herr]⟩

/-- Multiplication by a signed integer keeps the lower tick for a
nonnegative coefficient and uses the upper tick for a negative one.
The returned integer has the same scale as the endpoints. -/
@[expose]
public def signedLowerTick (a : ℤ) (tick : ℤ × ℤ) : ℤ :=
  a * (if 0 ≤ a then tick.1 else tick.2)

private theorem signed_tick_lower {a : ℤ} {tick : ℤ × ℤ} {x : ℝ}
    (h : (tick.1 : ℝ) ≤ x ∧ x ≤ (tick.2 : ℝ)) : (signedLowerTick a tick : ℝ) ≤ (a : ℝ) * x := by
  by_cases ha : 0 ≤ a
  · rw [signedLowerTick, ite_eq_left ha, Int.cast_mul]
    exact mul_le_mul_of_nonneg_left h.1 (by exact_mod_cast ha)
  · rw [signedLowerTick, ite_eq_right ha, Int.cast_mul]
    exact mul_le_mul_of_nonpos_left h.2 (Int.cast_nonpos.mpr (le_of_not_ge ha))

/-- A signed integer sum of certified fixed-point logarithm bounds yields a
Chebyshev anchor. The caller checks the small Möbius entries, the Mertens
quotients and the logarithm enclosures. The final comparison is entirely
in integer ticks at the chosen positive scale. -/
public theorem psi_mobius_scaled_lower {n k scale : ℕ} (hk : k ≤ n) (hs : 0 < scale)
    (factorialTicks logTicks : ℕ → ℤ × ℤ)
    (hF :
      ∀ d ∈ Finset.Ioc 0 k,
        ((factorialTicks d).1 : ℝ) ≤ scale * Real.log ((n / d).factorial : ℝ) ∧
          scale * Real.log ((n / d).factorial : ℝ) ≤ ((factorialTicks d).2 : ℝ))
    (hL :
      ∀ m ∈ Finset.Ioc 0 (n / (k + 1)),
        ((logTicks m).1 : ℝ) ≤ scale * Real.log m ∧ scale * Real.log m ≤ ((logTicks m).2 : ℝ))
    {target : ℤ}
    (hcheck :
      target ≤
        (∑ d ∈ Finset.Ioc 0 k, signedLowerTick (ArithmeticFunction.moebius d) (factorialTicks d)) +
          ∑ m ∈ Finset.Ioc 0 (n / (k + 1)),
            signedLowerTick (mobiusPrefix (n / m) - mobiusPrefix k) (logTicks m)) :
    (target : ℝ) / scale ≤ Chebyshev.psi n := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr
  rw [mul_comm, psi_mobius_split hk, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine (Int.cast_le.mpr hcheck).trans ?_
  simp only [Int.cast_add, Int.cast_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro d hd
    rw [mul_left_comm]
    exact signed_tick_lower (hF d hd)
  · apply Finset.sum_le_sum
    intro m hm
    rw [mul_left_comm]
    exact signed_tick_lower (hL m hm)

/-- Logarithm ticks at scale `2^40` for the quotient sum in the Chebyshev
anchor. At one the exact zero is used, so this term can be omitted by
the numerical checker. -/
public def mobiusLogTicks (m : ℕ) : ℤ × ℤ :=
  if m = 1 then (0, 0) else ((Analysis.logRatioTicks m 1).1, (Analysis.logRatioTicks m 1).2)

private theorem mobius_log_ticks_sound {m : ℕ} (hm : 0 < m) :
    ((mobiusLogTicks m).1 : ℝ) ≤ 1099511627776 * Real.log m ∧
      1099511627776 * Real.log m ≤ ((mobiusLogTicks m).2 : ℝ) := by
  by_cases h : m = 1
  · rw [h]
    simp only [mobiusLogTicks, ite_true, Nat.cast_one, Real.log_one, Int.cast_zero, mul_zero,
      le_rfl, and_self]
  · simpa only [mobiusLogTicks, ite_eq_right h, Int.cast_natCast, Nat.cast_one, div_one] using
      Analysis.log_ratio_ticks_sound (num := m) (den := 1) (by decide) hm

/-- The lower integer Möbius sum at scale `2^40` for the cutoff `n`
and split index `k`. The factorial and Mertens parts select the
logarithm tick according to the sign of each coefficient. -/
public def psiMobiusLowerTicks (n k : ℕ) : ℤ :=
  (∑ d ∈ Finset.Ioc 0 k,
      signedLowerTick (ArithmeticFunction.moebius d) (mobiusFactorialTicks (n / d))) +
    ∑ m ∈ Finset.Ioc 0 (n / (k + 1)),
      signedLowerTick (mobiusPrefix (n / m) - mobiusPrefix k) (mobiusLogTicks m)

/-- The integer log-weighted part of the Chebyshev anchor uses smaller
quotients only. The omitted term at index one has exactly zero weight. -/
@[expose]
public def psiQuotientTicks (n k : ℕ) (values : ℕ → ℤ) : ℤ :=
  ∑ m ∈ Finset.Ioc 1 (n / (k + 1)), signedLowerTick (values (n / m) - values k) (mobiusLogTicks m)

/-- The finite logarithm contribution equals the sum over indices at least
two. This identity also holds when the finite interval is empty. -/
public theorem psi_mobius_quotient_ticks (n k : ℕ) (values : ℕ → ℤ) :
    (∑ m ∈ Finset.Ioc 0 (n / (k + 1)),
        signedLowerTick (values (n / m) - values k) (mobiusLogTicks m)) =
      psiQuotientTicks n k values := by
  have hzero (a : ℤ) : signedLowerTick a (mobiusLogTicks 1) = 0 := by
    simp only [signedLowerTick, mobiusLogTicks, ite_true, ite_self, mul_zero]
  unfold psiQuotientTicks
  by_cases h : 1 ≤ n / (k + 1)
  · rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (1 : ℕ)) h,
      show Finset.Ioc 0 1 = ({1} : Finset ℕ) from by decide, Finset.sum_singleton, hzero, zero_add]
  have h0 := Nat.eq_zero_of_not_pos h
  rw [h0, Finset.Ioc_self, Finset.Ioc_eq_empty_of_le (Nat.zero_le 1)]

/-- The factorial and logarithm contributions can be checked separately.
The latter needs correct Mertens values only for the smaller quotients. -/
public theorem psi_mobius_ticks_eq_sparse {n k : ℕ} (mu values : ℕ → ℤ)
    (hmu : ∀ d, 0 < d → d ≤ k → mu d = ArithmeticFunction.moebius d)
    (hquot : ∀ i, 2 ≤ i → values (n / i) = mobiusPrefix (n / i)) (hk : values k = mobiusPrefix k) :
    psiMobiusLowerTicks n k =
      (∑ d ∈ Finset.Ioc 0 k, signedLowerTick (mu d) (mobiusFactorialTicks (n / d))) +
        psiQuotientTicks n k values := by
  rw [psiMobiusLowerTicks, psi_mobius_quotient_ticks, psiQuotientTicks, psiQuotientTicks]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    rw [hmu d (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp hd).2]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [hquot m (Finset.mem_Ioc.mp hm).1, hk]

/-- The integer factorial contribution on `(a,b]`. A verified Mertens
table supplies the Möbius lookup without a second sieve. -/
public def psiFactorialPart (n a b : ℕ) (mu : ℕ → ℤ) : ℤ :=
  sumIoc a b (fun d ↦ if mu d = 0 then 0 else signedLowerTick (mu d) (mobiusFactorialTicks (n / d)))

/-- The integer logarithm contribution on `(a,b]`, using the same
subtracted Mertens prefix at `k` in every block. -/
public def psiQuotientPart (n k a b : ℕ) (values : ℕ → ℤ) : ℤ :=
  sumIoc a b (fun m ↦ signedLowerTick (values (n / m) - values k) (mobiusLogTicks m))

/-- Two tables give the same logarithm block if their differences from
the split-point entry agree on the quotients used by that block. -/
public theorem psi_quotient_part_congr (n k a b : ℕ) (values other : ℕ → ℤ)
    (h : ∀ m ∈ Finset.Ioc a b, values (n / m) - values k = other (n / m) - other k) :
    psiQuotientPart n k a b values = psiQuotientPart n k a b other := by
  rw [psiQuotientPart, psiQuotientPart, sum_ioc_eq, sum_ioc_eq]
  apply Finset.sum_congr rfl
  intro m hm
  rw [h m hm]

/-- Evaluate a logarithm block by summing Möbius values directly above
`k`. Near the last quotient this avoids looking up absolute Mertens
prefixes and needs only a short interval of Möbius values. -/
public def psiQuotientLocalPart (n k a b : ℕ) (mu : ℕ → ℤ) : ℤ :=
  sumIoc a b (fun m ↦ signedLowerTick (sumIoc k (n / m) mu) (mobiusLogTicks m))

/-- A logarithm block is exact if the short intervals above the split
point use correct Möbius values. No absolute Mertens value is needed. -/
public theorem psi_quotient_local_part_eq {n k a b : ℕ} (hk : k ≤ n / b) (mu : ℕ → ℤ)
    (hmu : ∀ d, k < d → d ≤ n / (a + 1) → mu d = ArithmeticFunction.moebius d) :
    psiQuotientLocalPart n k a b mu = psiQuotientPart n k a b mobiusPrefix := by
  rw [psiQuotientLocalPart, psiQuotientPart, sum_ioc_eq, sum_ioc_eq]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_Ioc.mp hm
  have hpos : 0 < m := (Nat.zero_le a).trans_lt hm'.1
  apply congrArg (fun z ↦ signedLowerTick z (mobiusLogTicks m))
  rw [sum_ioc_eq, mobius_prefix_sub (hk.trans (Nat.div_le_div_left hm'.2 hpos))]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_Ioc.mp hd
  exact hmu d hd'.1 (hd'.2.trans (Nat.div_le_div_left (Nat.succ_le_of_lt hm'.1) (Nat.succ_pos a)))

/-- The factorial block equals the corresponding mathematical tick sum. -/
private theorem psi_factorial_part_eq (n a b : ℕ) (mu : ℕ → ℤ) :
    psiFactorialPart n a b mu =
      ∑ d ∈ Finset.Ioc a b, signedLowerTick (mu d) (mobiusFactorialTicks (n / d)) := by
  rw [psiFactorialPart, sum_ioc_eq]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : mu d = 0
  · rw [ite_eq_left h, h, signedLowerTick, zero_mul]
  · rw [ite_eq_right h]

/-- A monotone partition adds the sums over its consecutive intervals. -/
private theorem sum_ioc_blocks {count : ℕ} (edge : ℕ → ℕ) (hm : Monotone edge) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.range count, ∑ d ∈ Finset.Ioc (edge j) (edge (j + 1)), f d) =
      ∑ d ∈ Finset.Ioc (edge 0) (edge count), f d := by
  induction count with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Finset.Ioc_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_Ioc_consecutive f (hm (Nat.zero_le m)) (hm (Nat.le_succ m))]

/-- The fixed-point Chebyshev sum is the total of independent factorial
and logarithm blocks. The logarithm partition starts at one, so it never
requires a recurrence row for the original numerator. -/
public theorem psi_mobius_ticks_eq_parts {n k nf nq : ℕ} (fedge qedge : ℕ → ℕ) (hf0 : fedge 0 = 0)
    (hq0 : qedge 0 = 1) (hfm : Monotone fedge) (hqm : Monotone qedge) (hfend : fedge nf = k)
    (hqend : qedge nq = n / (k + 1)) (mu values : ℕ → ℤ)
    (hmu : ∀ d, 0 < d → d ≤ k → mu d = ArithmeticFunction.moebius d)
    (hquot : ∀ i, 2 ≤ i → values (n / i) = mobiusPrefix (n / i)) (hk : values k = mobiusPrefix k) :
    psiMobiusLowerTicks n k =
      (∑ j ∈ Finset.range nf, psiFactorialPart n (fedge j) (fedge (j + 1)) mu) +
        ∑ j ∈ Finset.range nq, psiQuotientPart n k (qedge j) (qedge (j + 1)) values := by
  simp only [psi_factorial_part_eq, psiQuotientPart, sum_ioc_eq, sum_ioc_blocks fedge hfm,
    sum_ioc_blocks qedge hqm, hf0, hq0, hfend, hqend]
  exact psi_mobius_ticks_eq_sparse mu values hmu hquot hk

/-- The fixed-point evaluator can use checked Möbius entries and Mertens
quotients. Its two sums agree with the reference expression by the
pointwise results of the factor and quotient recurrence checks. -/
public theorem psi_mobius_ticks_eq_tables {n k : ℕ} (mu values : ℕ → ℤ)
    (hmu : ∀ d, 0 < d → d ≤ k → mu d = ArithmeticFunction.moebius d)
    (hquot : ∀ i, 0 < i → values (n / i) = mobiusPrefix (n / i)) (hk : values k = mobiusPrefix k) :
    psiMobiusLowerTicks n k =
      (∑ d ∈ Finset.Ioc 0 k, signedLowerTick (mu d) (mobiusFactorialTicks (n / d))) +
        ∑ m ∈ Finset.Ioc 0 (n / (k + 1)),
          signedLowerTick (values (n / m) - values k) (mobiusLogTicks m) := by
  rw [psi_mobius_quotient_ticks]
  exact
    psi_mobius_ticks_eq_sparse mu values hmu (fun i hi ↦ hquot i ((by decide : 0 < 2).trans_le hi))
      hk

/-- An integer lower comparison against the Möbius evaluator yields a
Chebyshev lower bound after division by `2^40`. The logarithm and
factorial enclosures have already been certified. -/
public theorem psi_mobius_ticks_lower {n k : ℕ} (hk : k ≤ n) {target : ℤ}
    (hcheck : target ≤ psiMobiusLowerTicks n k) :
    (target : ℝ) / 1099511627776 ≤ Chebyshev.psi n := by
  refine
    psi_mobius_scaled_lower (scale := 1099511627776) hk (by decide)
      (fun d ↦ mobiusFactorialTicks (n / d)) mobiusLogTicks ?_ ?_ hcheck
  · intro d hd
    obtain ⟨hd₀, hdk⟩ := Finset.mem_Ioc.mp hd
    exact mobius_factorial_ticks_sound (Nat.div_pos (hdk.trans hk) hd₀)
  · exact fun m hm ↦ mobius_log_ticks_sound (Finset.mem_Ioc.mp hm).1

end PseudoPrime.AnalyticNumberTheory.Arithmetic
