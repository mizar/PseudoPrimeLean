/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCount
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed89Count358

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed89Weight

/-! # Extended weighted count through 197 for the supply through 89 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The weighted count through 89 at budget 197 is at least 1372508. -/
theorem primeSeed89_count_197 : 1372508 ≤ weightedPrimeCount id primeSeed89Weights 197 := by
  exact
    le_trans (b := primeSeed89CountAt 197) (by decide +kernel)
      (primeSeed89_count_eq 197 (by decide)).le

/-- The weighted family through 89 has 35109 products at budget 129. -/
theorem primeSeed89_family_129 :
    (weightedPrimeFamily primeSeed89Primes.toFinset primeSeed89Weight 129).card = 35109 := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed89Weight 129 primeSeed89Primes primeSeed89Weights
          primeSeed89_labels.1 primeSeed89_labels.2.2 primeSeed89_labels.2.1).symm.trans
      ((primeSeed89_count_eq 129 (by decide)).symm.trans (by decide +kernel))

/-- The weighted family through 89 has 124707 products at budget 151. -/
theorem primeSeed89_family_151 :
    (weightedPrimeFamily primeSeed89Primes.toFinset primeSeed89Weight 151).card = 124707 := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed89Weight 151 primeSeed89Primes primeSeed89Weights
          primeSeed89_labels.1 primeSeed89_labels.2.2 primeSeed89_labels.2.1).symm.trans
      ((primeSeed89_count_eq 151 (by decide)).symm.trans (by decide +kernel))

/-- The weighted family through 89 has 387518 products at budget 172. -/
theorem primeSeed89_family_172 :
    (weightedPrimeFamily primeSeed89Primes.toFinset primeSeed89Weight 172).card = 387518 := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed89Weight 172 primeSeed89Primes primeSeed89Weights
          primeSeed89_labels.1 primeSeed89_labels.2.2 primeSeed89_labels.2.1).symm.trans
      ((primeSeed89_count_eq 172 (by decide)).symm.trans (by decide +kernel))

/-- The weighted family through 89 has 923924 products at budget 189. -/
theorem primeSeed89_family_189 :
    (weightedPrimeFamily primeSeed89Primes.toFinset primeSeed89Weight 189).card = 923924 := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed89Weight 189 primeSeed89Primes primeSeed89Weights
          primeSeed89_labels.1 primeSeed89_labels.2.2 primeSeed89_labels.2.1).symm.trans
      ((primeSeed89_count_eq 189 (by decide)).symm.trans (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
