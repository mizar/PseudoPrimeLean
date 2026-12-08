/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevMobius
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt

/-! # Segmented evaluation of the Möbius function -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Strip one factor of `p` from the residual integer. Flip the accumulated
sign if the factor occurs once and set it to zero if the factor repeats. -/
private def strip (s : ℕ × ℤ) (p : ℕ) : ℕ × ℤ :=
  if p ∣ s.1 then
    let q := s.1 / p
    (q, if p ∣ q then 0 else -s.2)
  else s

/-- The residual after stripping divides the previous residual. -/
private theorem strip_dvd (s : ℕ × ℤ) (p : ℕ) : (strip s p).1 ∣ s.1 := by
  by_cases h : p ∣ s.1
  · rw [strip, ite_eq_left h]
    exact Nat.div_dvd_of_dvd h
  · rw [strip, ite_eq_right h]

/-- Stripping a prime preserves the product of the sign and the Möbius
value of the residual, including the case of a repeated prime factor. -/
private theorem strip_weight (s : ℕ × ℤ) {p : ℕ} (hp : p.Prime) :
    (strip s p).2 * ArithmeticFunction.moebius (strip s p).1 =
      s.2 * ArithmeticFunction.moebius s.1 := by
  by_cases h : p ∣ s.1
  · rw [strip, ite_eq_left h]
    change (if p ∣ s.1 / p then 0 else -s.2) * ArithmeticFunction.moebius (s.1 / p) = _
    have hμ := moebius_mul_prime_step (m := s.1 / p) hp
    rw [Nat.mul_div_cancel' h] at hμ
    rw [hμ]
    split <;> simp only [zero_mul, mul_zero, neg_mul, mul_neg]
  · rw [strip, ite_eq_right h]

/-- A zero sign survives further stripping. -/
private theorem strip_zero {s : ℕ × ℤ} (h : s.2 = 0) (p : ℕ) : (strip s p).2 = 0 := by
  by_cases hd : p ∣ s.1
  · simp only [strip, ite_eq_left hd, h, neg_zero, ite_self]
  · simp only [strip, ite_eq_right hd, h]

/-- If the residual still contains the stripped factor, the sign is zero. -/
private theorem strip_repeat {s : ℕ × ℤ} {p : ℕ} (h : p ∣ (strip s p).1) : (strip s p).2 = 0 := by
  have hd := h.trans (strip_dvd s p)
  rw [strip, ite_eq_left hd] at h ⊢
  exact ite_eq_left h

/-- Stripping a whole list preserves divisibility of the residual. -/
private theorem fold_strip_dvd (ps : List ℕ) (s : ℕ × ℤ) : (ps.foldl strip s).1 ∣ s.1 := by
  induction ps generalizing s with
  | nil => exact dvd_rfl
  | cons p ps ih => exact (ih (strip s p)).trans (strip_dvd s p)

/-- Stripping a list of primes preserves the sign times the residual
Möbius value. -/
private theorem fold_strip_weight (ps : List ℕ) (s : ℕ × ℤ) (h : ∀ p ∈ ps, Nat.Prime p) :
    (ps.foldl strip s).2 * ArithmeticFunction.moebius (ps.foldl strip s).1 =
      s.2 * ArithmeticFunction.moebius s.1 := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    exact
      (ih (strip s p) (fun q hq ↦ h q (List.mem_cons_of_mem p hq))).trans
        (strip_weight s (h p List.mem_cons_self))

/-- A zero sign remains zero after stripping any list of factors. -/
private theorem fold_strip_zero (ps : List ℕ) {s : ℕ × ℤ} (h : s.2 = 0) :
    (ps.foldl strip s).2 = 0 := by
  induction ps generalizing s with
  | nil => exact h
  | cons p ps ih => exact ih (strip_zero h p)

/-- Any listed factor still dividing the final residual forces a zero sign. -/
private theorem fold_strip_repeat (ps : List ℕ) (s : ℕ × ℤ) {p : ℕ} (hp : p ∈ ps)
    (hd : p ∣ (ps.foldl strip s).1) : (ps.foldl strip s).2 = 0 := by
  induction ps generalizing s with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst q
      exact fold_strip_zero ps (strip_repeat (hd.trans (fold_strip_dvd ps (strip s p))))
    · exact ih (strip s q) h hd

/-- Read the accumulated sign, negating it for a residual other than one. -/
private def finish (s : ℕ × ℤ) : ℤ :=
  if s.1 = 1 then s.2 else -s.2

/-- Below `(limit + 1)^2`, a nonzero sign after stripping all primes at
most `limit` leaves a residual of one or a single prime. -/
private theorem finish_fold_strip (ps : List ℕ) {limit n : ℕ} (hn : 0 < n)
    (hnB : n < (limit + 1) ^ 2) (hps : ∀ p, p ∈ ps ↔ p.Prime ∧ p ≤ limit) :
    finish (ps.foldl strip (n, 1)) = ArithmeticFunction.moebius n := by
  let s := ps.foldl strip (n, 1)
  change finish s = ArithmeticFunction.moebius n
  have hs := fold_strip_weight ps (n, 1) (fun p hp ↦ ((hps p).mp hp).1)
  change s.2 * ArithmeticFunction.moebius s.1 = 1 * ArithmeticFunction.moebius n at hs
  rw [one_mul] at hs
  by_cases hh : s.2 = 0
  · rw [hh, zero_mul] at hs
    simp only [finish, hh, neg_zero, ite_self, ← hs]
  by_cases h1 : s.1 = 1
  · rw [h1, ArithmeticFunction.moebius_apply_one, mul_one] at hs
    exact (ite_eq_left h1).trans hs
  have hd : s.1 ∣ n := fold_strip_dvd ps (n, 1)
  have hpos := Nat.pos_of_ne_zero (fun h0 ↦ (Nat.ne_of_gt hn) (Nat.zero_dvd.mp (h0 ▸ hd)))
  have hp : s.1.Prime := by
    by_contra hc
    have hsq := (Nat.minFac_sq_le_self hpos hc).trans (Nat.le_of_dvd hn hd)
    have hle : s.1.minFac ≤ limit := by
      by_contra hb
      exact
        (not_lt_of_ge (pow_le_pow_left' (Nat.succ_le_of_lt (lt_of_not_ge hb)) 2)) (hsq.trans_lt hnB)
    have hm := (hps _).mpr ⟨Nat.minFac_prime h1, hle⟩
    exact hh (fold_strip_repeat ps (n, 1) hm (Nat.minFac_dvd _))
  rw [ArithmeticFunction.moebius_apply_prime hp, mul_neg_one] at hs
  exact (ite_eq_right h1).trans hs

/-- Update the segment starting at `a` at multiples with multipliers in
`[lo, lo + count)`. Ignore multiples to the left of the segment. -/
private def mark (a p lo : ℕ) : ℕ → Array (ℕ × ℤ) → Array (ℕ × ℤ)
  | 0, xs => xs
  | k + 1, xs =>
    let m := (lo + k) * p
    mark a p lo k (if a ≤ m then xs.modify (m - a) (fun s ↦ strip s p) else xs)

/-- Each queried index is updated exactly when its multiplier is in the
scanned range. Positivity of the base makes the multiplier unique. -/
private theorem read_mark {a n p lo count : ℕ} {xs : Array (ℕ × ℤ)} (ha : a ≤ n) (hp : 0 < p) :
    (mark a p lo count xs)[n - a]? =
      if lo ≤ n / p ∧ n / p < lo + count ∧ p ∣ n then xs[n - a]?.map (fun s ↦ strip s p)
      else xs[n - a]? := by
  induction count generalizing xs with
  | zero =>
    simp only [mark, Nat.add_zero,
      show ¬(lo ≤ n / p ∧ n / p < lo ∧ p ∣ n) from fun h ↦ (not_lt_of_ge h.1) h.2.1, ite_false]
  | succ k ih =>
    rw [mark, ih]
    by_cases he : (lo + k) * p = n
    · have hq : n / p = lo + k := he ▸ Nat.mul_div_cancel (lo + k) hp
      have hm : a ≤ (lo + k) * p := he ▸ ha
      have hidx : (lo + k) * p - a = n - a := congrArg (fun x : ℕ ↦ x - a) he
      have hd : p ∣ n := he ▸ dvd_mul_left p (lo + k)
      simp only [hq, Nat.le_add_right, Nat.lt_irrefl, Nat.add_succ, Nat.lt_succ_self, hd, and_false,
        and_true, ite_true, ite_false, ite_eq_left hm, Array.getElem?_modify, hidx]
    · have hstay :
        (if a ≤ (lo + k) * p then xs.modify ((lo + k) * p - a) (fun s ↦ strip s p)
            else xs)[n - a]? =
          xs[n - a]? := by
        by_cases hm : a ≤ (lo + k) * p
        · have hd : (lo + k) * p - a ≠ n - a := by
            intro hh
            apply he
            exact
              (Nat.sub_add_cancel hm).symm.trans
                ((congrArg (· + a) hh).trans (Nat.sub_add_cancel ha))
          rw [ite_eq_left hm, Array.getElem?_modify, ite_eq_right hd]
        · rw [ite_eq_right hm]
      have hcond :
        (lo ≤ n / p ∧ n / p < lo + (k + 1) ∧ p ∣ n) ↔ (lo ≤ n / p ∧ n / p < lo + k ∧ p ∣ n) := by
        constructor
        · rintro ⟨hl, hb, hd⟩
          rw [Nat.add_succ, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq] at hb
          exact ⟨hl, hb.resolve_right (fun h ↦ he (h ▸ Nat.div_mul_cancel hd)), hd⟩
        · exact fun h ↦ ⟨h.1, h.2.1.trans (Nat.lt_succ_self _), h.2.2⟩
      rw [hstay]
      exact ite_congr (propext hcond.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Update only multiples of a positive base in the half-open segment. -/
private def strike (a b : ℕ) (xs : Array (ℕ × ℤ)) (p : ℕ) : Array (ℕ × ℤ) :=
  mark a p (a / p) (b / p + 1 - a / p) xs

/-- For a queried index in the segment, the range checks reduce to divisibility. -/
private theorem read_strike {a b n p : ℕ} {xs : Array (ℕ × ℤ)} (ha : a ≤ n) (hb : n < b)
    (hp : 0 < p) :
    (strike a b xs p)[n - a]? =
      if p ∣ n then xs[n - a]?.map (fun s ↦ strip s p) else xs[n - a]? := by
  have hlow : a / p ≤ n / p := Nat.div_le_div_right ha
  have htop : n / p < b / p + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hb.le)
  rw [strike, read_mark ha hp, Nat.add_sub_of_le (hlow.trans htop.le)]
  simp only [hlow, htop, true_and]

/-- Folding the segment updates agrees with stripping each queried residual
directly. A base not dividing the original integer cannot divide its residual. -/
private theorem read_fold {a b n : ℕ} (ha : a ≤ n) (hb : n < b) (ps : List ℕ) {xs : Array (ℕ × ℤ)}
    {s : ℕ × ℤ} (hps : ∀ p ∈ ps, 0 < p) (hs : s.1 ∣ n) (hx : xs[n - a]? = some s) :
    (ps.foldl (strike a b) xs)[n - a]? = some (ps.foldl strip s) := by
  induction ps generalizing xs s with
  | nil => exact hx
  | cons p ps
    ih =>
    have hnext : (strike a b xs p)[n - a]? = some (strip s p) := by
      rw [read_strike ha hb (hps p List.mem_cons_self), hx]
      by_cases hd : p ∣ n
      · rw [ite_eq_left hd, Option.map_some]
      · rw [ite_eq_right hd, strip, ite_eq_right (fun h ↦ hd (h.trans hs))]
    exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) ((strip_dvd s p).trans hs) hnext

/-- For candidates above the seed cutoff, one gcd with the seed factorial
replaces repeated primality trial divisions. -/
private def seedFlag (s fact p : ℕ) : Bool :=
  if p ≤ max 1 s then decide p.Prime else decide (p.gcd fact = 1)

/-- Above the square root of the search bound, a candidate is prime exactly
when the seed factorial is coprime to it. -/
private theorem seed_flag_iff {s p : ℕ} (hlim : p < (s + 1) ^ 2) :
    seedFlag s s.factorial p = true ↔ p.Prime := by
  by_cases h : p ≤ max 1 s
  · simp only [seedFlag, ite_eq_left h, decide_eq_true_eq]
  rw [seedFlag, ite_eq_right h, decide_eq_true_eq, ← Nat.coprime_iff_gcd_eq_one]
  have hlo := lt_of_not_ge h
  refine ⟨?_, fun hp ↦ hp.coprime_factorial_of_lt ((le_max_right 1 s).trans_lt hlo)⟩
  intro hc
  by_contra hp
  have h1 : 1 < p := (le_max_left 1 s).trans_lt hlo
  have hmin := (Nat.coprime_factorial_iff h1.ne').mp hc
  exact
    (not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt hmin) 2))
      ((Nat.minFac_sq_le_self (Nat.zero_lt_of_lt h1) hp).trans_lt hlim)

/-- Check an individual Möbius recurrence using an untrusted factor hint.
Zero denotes a prime, checked by the seed factorial. A nonzero hint
must be a prime divisor and the lookup is tested at its quotient. -/
private def factorFlag (limit fact n p : ℕ) (mu : ℕ → ℤ) : Bool :=
  if p = 0 then seedFlag limit fact n && decide (mu n = -1)
  else decide p.Prime && decide (p ∣ n) && decide (mu n = if p ∣ n / p then 0 else -mu (n / p))

/-- A successful hint gives an exact factor step for the proposed values. -/
private theorem factor_flag_step {limit n p : ℕ} {mu : ℕ → ℤ} (hlim : n < (limit + 1) ^ 2)
    (hone : mu 1 = 1) (h : factorFlag limit limit.factorial n p mu = true) :
    ∃ q m, q.Prime ∧ n = q * m ∧ mu n = if q ∣ m then 0 else -mu m := by
  by_cases hp : p = 0
  · simp only [factorFlag, ite_eq_left hp, Bool.and_eq_true, decide_eq_true_eq] at h
    have hn := (seed_flag_iff hlim).mp h.1
    exact ⟨n, 1, hn, (Nat.mul_one n).symm, by rw [ite_eq_right hn.not_dvd_one, hone, h.2]⟩
  · simp only [factorFlag, ite_eq_right hp, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨p, n / p, h.1.1, (Nat.mul_div_cancel' h.1.2).symm, h.2⟩

/-- Test the entries in `(a,b]` using one factor hint per index.
Supplying the factorial as an integer avoids repeated reduction in
the numerical checker. -/
public def mobiusFactorBlockCheck (limit fact a b : ℕ) (factor : ℕ → ℕ) (mu : ℕ → ℤ) : Bool :=
  (List.range (b - a)).all
    (fun i ↦
      let n := a + 1 + i
      factorFlag limit fact n (factor n) mu)

/-- Independently tested blocks certify all Mertens prefixes through the
last endpoint. The hints themselves are verified by divisibility and
primality, and the prefix table supplies its Möbius values by differences. -/
public theorem mobius_prefix_of_factor_blocks {limit fact count : ℕ} (edge : ℕ → ℕ)
    (hfact : fact = limit.factorial) (hfirst : edge 0 = 1) (hbound : edge count < (limit + 1) ^ 2)
    (factor : ℕ → ℕ) (values : ℕ → ℤ) (hzero : values 0 = 0) (hone : values 1 = 1)
    (hcheck :
      ∀ j < count,
        mobiusFactorBlockCheck limit fact (edge j) (edge (j + 1)) factor (mobiusFromPrefix values) =
          true) :
    ∀ m ≤ edge count, values m = mobiusPrefix m := by
  have hμone : mobiusFromPrefix values 1 = 1 := by
    simp only [mobiusFromPrefix, Nat.sub_self, hone, hzero, sub_zero]
  have hall :
    ∀ m ≤ count,
      ∀ n,
        2 ≤ n →
          n ≤ edge m → factorFlag limit fact n (factor n) (mobiusFromPrefix values) = true := by
    intro m
    induction m with
    | zero =>
      intro _ n hn hle
      rw [hfirst] at hle
      exact False.elim ((by decide : ¬2 ≤ 1) (hn.trans hle))
    | succ j ih =>
      intro hj n hn hle
      by_cases h : n ≤ edge j
      · exact ih (Nat.le_of_succ_le hj) n hn h
      have hlt := lt_of_not_ge h
      have he : edge j + 1 + (n - (edge j + 1)) = n := Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
      have hidx : n - (edge j + 1) < edge (j + 1) - edge j := by
        rw [Nat.sub_succ]
        exact
          (Nat.sub_lt (Nat.sub_pos_of_lt hlt) (by decide : 0 < 1)).trans_le
            (Nat.sub_le_sub_right hle _)
      have hs := List.all_eq_true.mp (hcheck j hj) _ (List.mem_range.mpr hidx)
      exact he ▸ hs
  refine mobius_prefix_of_small_checks (mobiusFromPrefix values) values ?_ hzero ?_
  · apply moebius_of_factor_checks _ hμone
    intro n hn hn'
    have hs := hall count le_rfl n hn hn'
    rw [hfact] at hs
    exact factor_flag_step (hn'.trans_lt hbound) hμone hs
  · intro n _
    rw [mobiusFromPrefix, Nat.add_sub_cancel, add_sub_cancel]

/-- The prime bases through `limit`, kept local to the segmented evaluator. -/
private def bases (limit : ℕ) : List ℕ :=
  let s := limit.sqrt
  (List.range (limit + 1)).filter (seedFlag s s.factorial)

/-- Membership in the generated base list means being prime and within its limit. -/
private theorem mem_bases (limit p : ℕ) : p ∈ bases limit ↔ p.Prime ∧ p ≤ limit := by
  simp only [bases, List.mem_filter, List.mem_range, Nat.lt_succ_iff]
  exact
    (and_congr_right (fun h ↦ seed_flag_iff (h.trans_lt (Nat.lt_succ_sqrt' limit)))).trans and_comm

/-- Initialize the residuals to their original integers and strip prime
factors by marking multiples throughout the segment. -/
private def residuals (a b limit : ℕ) : Array (ℕ × ℤ) :=
  (bases limit).foldl (strike a b) (Array.ofFn fun i : Fin (b - a) ↦ (a + i.val, 1))

/-- Updating any range of multiples leaves the segment length unchanged. -/
private theorem size_mark (a p lo count : ℕ) (xs : Array (ℕ × ℤ)) :
    (mark a p lo count xs).size = xs.size := by
  induction count generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [mark, ih]
    split
    · exact Array.size_modify
    · rfl

/-- Each prime update preserves the length of the segment array. -/
private theorem size_fold (a b : ℕ) (ps : List ℕ) (xs : Array (ℕ × ℤ)) :
    (ps.foldl (strike a b) xs).size = xs.size := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih => exact (ih _).trans (size_mark a p (a / p) (b / p + 1 - a / p) xs)

/-- There is one residual entry for each integer in the segment. -/
private theorem size_residuals (a b limit : ℕ) : (residuals a b limit).size = b - a := by
  rw [residuals, size_fold, Array.size_ofFn]

/-- Decode one entry of the segment without recomputing the sieve. -/
private def entry (xs : Array (ℕ × ℤ)) (i : ℕ) : ℤ :=
  finish (xs[i]?.getD (1, 0))

/-- With enough bases to cover the square root, every positive entry of
the sieve is the corresponding Möbius value. -/
private theorem read_residuals {a b limit n : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n)
    (hlim : n < (limit + 1) ^ 2) :
    entry (residuals a b limit) (n - a) = ArithmeticFunction.moebius n := by
  have hinit : (Array.ofFn fun i : Fin (b - a) ↦ (a + i.val, (1 : ℤ)))[n - a]? = some (n, 1) := by
    simp only [Array.getElem?_ofFn, Nat.sub_lt_sub_right ha hb, dite_true, Nat.add_sub_of_le ha]
  rw [entry, residuals,
    read_fold ha hb (bases limit) (fun p hp ↦ ((mem_bases limit p).mp hp).1.pos) dvd_rfl hinit,
    Option.getD_some]
  exact finish_fold_strip (bases limit) hn hlim (mem_bases limit)

/-- Sum a function of the index and the computed Möbius value in the half-open
segment `[a, b)`. The factor bound `limit` is supplied by the caller. Each segment
has its own array, and the weighted sum is returned as a scalar integer. -/
public def mobiusSegmentSum (a b limit : ℕ) (f : ℕ → ℤ → ℤ) : ℤ :=
  ((residuals a b limit).toList.mapIdx (fun i s ↦ f (a + i) (finish s))).sum

/-- The executable list sum agrees with the finite sum over its offsets. -/
private theorem sum_list_offsets (xs : List ℤ) :
    xs.sum = ∑ i ∈ Finset.range xs.length, xs[i]?.getD 0 := by
  calc
    xs.sum = ∑ i : Fin xs.length, xs[i.val] :=
      (congrArg List.sum List.ofFn_getElem.symm).trans List.sum_ofFn
    _ = _ := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi), getElem?_pos xs i (Finset.mem_range.mp hi),
        Option.getD_some]

/-- On a positive segment contained below `(limit + 1)^2`, the executable
weighted sum equals the mathematical sum of the exact Möbius values. -/
public theorem mobius_segment_sum_eq {a b limit : ℕ} (ha : 0 < a) (hb : b ≤ (limit + 1) ^ 2)
    (f : ℕ → ℤ → ℤ) :
    mobiusSegmentSum a b limit f = ∑ n ∈ Finset.Ico a b, f n (ArithmeticFunction.moebius n) := by
  rw [mobiusSegmentSum, sum_list_offsets, List.length_mapIdx, Array.length_toList, size_residuals,
    Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hai : a ≤ a + i := Nat.le_add_right _ _
  have hib : a + i < b := by
    rw [Nat.add_comm]
    exact Nat.lt_sub_iff_add_lt.mp (Finset.mem_range.mp hi)
  have hr := read_residuals hai hib (ha.trans_le hai) (hib.trans_le hb) (limit := limit)
  rw [Nat.add_sub_cancel_left] at hr
  have hi' : i < (residuals a b limit).size := by
    rw [size_residuals]
    exact Finset.mem_range.mp hi
  have hget := getElem?_pos (residuals a b limit) i hi'
  simp only [entry, hget, Option.getD_some] at hr
  rw [List.getElem?_mapIdx, Array.getElem?_toList, hget, Option.map_some, Option.getD_some, hr]

/-- A segment with zero mismatches certifies each proposed Möbius value
in it. The checker returns a scalar rather than exporting the sieve array. -/
public theorem mobius_segment_of_zero_mismatches {a b limit : ℕ} (ha : 0 < a)
    (hb : b ≤ (limit + 1) ^ 2) (values : ℕ → ℤ)
    (hcheck : mobiusSegmentSum a b limit (fun i z ↦ if values i = z then 0 else 1) = 0) :
    ∀ n, a ≤ n → n < b → values n = ArithmeticFunction.moebius n := by
  rw [mobius_segment_sum_eq ha hb] at hcheck
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ ↦
            show (0 : ℤ) ≤ if values i = ArithmeticFunction.moebius i then 0 else 1 by
              split <;> decide)).mp
      hcheck
  intro n hn₁ hn₂
  by_contra h
  have hz := hall n (Finset.mem_Ico.mpr ⟨hn₁, hn₂⟩)
  rw [ite_eq_right h] at hz
  exact (by decide : (1 : ℤ) ≠ 0) hz

/-- Checking all adjacent differences certifies every Mertens difference
from the left endpoint, independent of its absolute value. -/
public theorem mobius_prefix_delta_of_segment {a b limit : ℕ} (values : ℕ → ℤ)
    (hb : b + 1 ≤ (limit + 1) ^ 2)
    (hcheck :
      mobiusSegmentSum (a + 1) (b + 1) limit
          (fun i z ↦ if values i - values (i - 1) = z then 0 else 1) =
        0) :
    ∀ n, a ≤ n → n ≤ b → values n - values a = mobiusPrefix n - mobiusPrefix a := by
  have hstep := mobius_segment_of_zero_mismatches (Nat.succ_pos a) hb _ hcheck
  intro n
  induction n with
  | zero =>
    intro ha _
    rw [Nat.eq_zero_of_le_zero ha, sub_self, sub_self]
  | succ n ih =>
    intro ha hn
    by_cases hs : a = n + 1
    · rw [hs, sub_self, sub_self]
    have ha' : a ≤ n := (Nat.le_succ_iff_eq_or_le.mp ha).resolve_left hs
    have hd := hstep (n + 1) (Nat.succ_le_succ ha') (Nat.succ_lt_succ hn)
    rw [Nat.add_sub_cancel] at hd
    calc
      values (n + 1) - values a = (values (n + 1) - values n) + (values n - values a) :=
        (sub_add_sub_cancel _ _ _).symm
      _ = mobiusPrefix (n + 1) - mobiusPrefix a := by
        rw [hd, ih ha' ((Nat.le_succ n).trans hn), ← mobius_prefix_adjacent n, sub_add_sub_cancel]

/-- Given a correct initial prefix, checking every adjacent difference
certifies all Mertens prefixes in the segment. -/
public theorem mobius_prefix_of_segment_check {a b limit : ℕ} (values : ℕ → ℤ)
    (hb : b + 1 ≤ (limit + 1) ^ 2) (hstart : values a = mobiusPrefix a)
    (hcheck :
      mobiusSegmentSum (a + 1) (b + 1) limit
          (fun i z ↦ if values i - values (i - 1) = z then 0 else 1) =
        0) :
    ∀ n, a ≤ n → n ≤ b → values n = mobiusPrefix n := by
  intro n ha hn
  have h := mobius_prefix_delta_of_segment values hb hcheck n ha hn
  rw [hstart] at h
  exact sub_left_inj.mp h

/-- Disjoint segment checks certify the complete Mertens table through
the last endpoint. Each block may choose its own prime basis limit. -/
public theorem mobius_prefix_of_segment_blocks {count : ℕ} (edge limit : ℕ → ℕ) (h0 : edge 0 = 0)
    (values : ℕ → ℤ) (hstart : values 0 = mobiusPrefix 0)
    (hlim : ∀ j < count, edge (j + 1) + 1 ≤ (limit j + 1) ^ 2)
    (hchecks :
      ∀ j < count,
        mobiusSegmentSum (edge j + 1) (edge (j + 1) + 1) (limit j)
            (fun i z ↦ if values i - values (i - 1) = z then 0 else 1) =
          0) :
    ∀ n ≤ edge count, values n = mobiusPrefix n := by
  have hprefix : ∀ m ≤ count, ∀ n ≤ edge m, values n = mobiusPrefix n := by
    intro m
    induction m with
    | zero =>
      intro _ n hn
      rw [h0] at hn
      rw [Nat.eq_zero_of_le_zero hn, hstart]
    | succ m ih =>
      intro hm n hn
      have hprev := ih (Nat.le_of_succ_le hm)
      by_cases h : n ≤ edge m
      · exact hprev n h
      exact
        mobius_prefix_of_segment_check values (hlim m hm) (hprev _ le_rfl) (hchecks m hm) n
          (le_of_lt (lt_of_not_ge h)) hn
  exact hprefix count le_rfl

/-- Check adjacent differences in one Möbius segment, then reuse those
differences in every logarithm term of a block. Near the final quotient
the interval of required prefix differences can be short. -/
public theorem psi_quotient_part_of_segment {n k a b limit : ℕ} (values : ℕ → ℤ) (hk : k ≤ n / b)
    (hb : n / (a + 1) + 1 ≤ (limit + 1) ^ 2)
    (hcheck :
      mobiusSegmentSum (k + 1) (n / (a + 1) + 1) limit
          (fun i z ↦ if values i - values (i - 1) = z then 0 else 1) =
        0) :
    psiQuotientPart n k a b values = psiQuotientPart n k a b mobiusPrefix := by
  apply psi_quotient_part_congr
  intro m hm
  have hm' := Finset.mem_Ioc.mp hm
  have hlo := hk.trans (Nat.div_le_div_left hm'.2 ((Nat.zero_le a).trans_lt hm'.1))
  have hhi : n / m ≤ n / (a + 1) := Nat.div_le_div_left (Nat.succ_le_of_lt hm'.1) (Nat.succ_pos a)
  exact mobius_prefix_delta_of_segment values hb hcheck _ hlo hhi

/-- The weighted sum from just after `a` through `b` is computed by a
half-open segment with both endpoints shifted by one. -/
private theorem mobius_segment_Ioc {a b limit : ℕ} (hb : b + 1 ≤ (limit + 1) ^ 2) (f : ℕ → ℤ → ℤ) :
    mobiusSegmentSum (a + 1) (b + 1) limit f =
      ∑ n ∈ Finset.Ioc a b, f n (ArithmeticFunction.moebius n) := by
  rw [mobius_segment_sum_eq (Nat.succ_pos _) hb]
  congr 1
  ext n
  simp only [Finset.mem_Ico, Finset.mem_Ioc, Nat.succ_le_iff, Nat.lt_succ_iff]

/-- An unweighted segment supplies the exact increment of the Mertens
prefix between its two checked endpoints. -/
public theorem mobius_prefix_segment {a b limit : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ (limit + 1) ^ 2) :
    mobiusPrefix b = mobiusPrefix a + mobiusSegmentSum (a + 1) (b + 1) limit (fun _ z ↦ z) := by
  rw [mobius_segment_Ioc hb, ← mobius_prefix_sub hab, add_sub_cancel]

/-- Consecutive independently evaluated segments give the exact weighted
Möbius sum through their last endpoint. Endpoints may coincide. -/
public theorem mobius_segment_sum_blocks {limit count : ℕ} (edge : ℕ → ℕ) (hzero : edge 0 = 0)
    (hmono : Monotone edge) (hlim : edge count + 1 ≤ (limit + 1) ^ 2) (f : ℕ → ℤ → ℤ) :
    (∑ i ∈ Finset.range count, mobiusSegmentSum (edge i + 1) (edge (i + 1) + 1) limit f) =
      ∑ n ∈ Finset.Ioc 0 (edge count), f n (ArithmeticFunction.moebius n) := by
  induction count with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, hzero, Finset.Ioc_self]
  | succ i ih =>
    have hle := hmono (Nat.le_succ i)
    rw [Finset.sum_range_succ, ih ((Nat.add_le_add_right hle 1).trans hlim),
      mobius_segment_Ioc hlim, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle]

/-- Replace the factorial part of the fixed-point Chebyshev sum by
independently checked segments. The Mertens quotient part can use any
table proved correct at the smaller quotients. -/
public theorem psi_mobius_ticks_eq_sparse_blocks {n k limit count : ℕ} (edge : ℕ → ℕ)
    (hzero : edge 0 = 0) (hmono : Monotone edge) (hend : edge count = k)
    (hlim : k + 1 ≤ (limit + 1) ^ 2) (values : ℕ → ℤ)
    (hquot : ∀ i, 2 ≤ i → values (n / i) = mobiusPrefix (n / i)) (hk : values k = mobiusPrefix k) :
    psiMobiusLowerTicks n k =
      (∑ i ∈ Finset.range count,
          mobiusSegmentSum (edge i + 1) (edge (i + 1) + 1) limit
            (fun d z ↦ signedLowerTick z (mobiusFactorialTicks (n / d)))) +
        psiQuotientTicks n k values := by
  rw [mobius_segment_sum_blocks edge hzero hmono (hend.symm ▸ hlim), hend]
  exact psi_mobius_ticks_eq_sparse ArithmeticFunction.moebius values (fun _ _ _ ↦ rfl) hquot hk

/-- Combine factorial segments with a checked full table of Mertens
quotients, retaining the original zero term at index one. -/
public theorem psi_mobius_ticks_eq_blocks {n k limit count : ℕ} (edge : ℕ → ℕ) (hzero : edge 0 = 0)
    (hmono : Monotone edge) (hend : edge count = k) (hlim : k + 1 ≤ (limit + 1) ^ 2)
    (values : ℕ → ℤ) (hquot : ∀ i, 0 < i → values (n / i) = mobiusPrefix (n / i))
    (hk : values k = mobiusPrefix k) :
    psiMobiusLowerTicks n k =
      (∑ i ∈ Finset.range count,
          mobiusSegmentSum (edge i + 1) (edge (i + 1) + 1) limit
            (fun d z ↦ signedLowerTick z (mobiusFactorialTicks (n / d)))) +
        ∑ m ∈ Finset.Ioc 0 (n / (k + 1)),
          signedLowerTick (values (n / m) - values k) (mobiusLogTicks m) := by
  rw [psi_mobius_quotient_ticks]
  exact
    psi_mobius_ticks_eq_sparse_blocks edge hzero hmono hend hlim values
      (fun i hi ↦ hquot i ((by decide : 0 < 2).trans_le hi)) hk

end PseudoPrime.AnalyticNumberTheory.Arithmetic
