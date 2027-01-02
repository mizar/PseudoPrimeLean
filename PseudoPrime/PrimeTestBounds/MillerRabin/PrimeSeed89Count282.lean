/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCount
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed89Count358

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed89Weight

/-! # Weighted count through budget 282 for the supply through 89 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The weighted count through 89 at budget 282 is at least 59789534. -/
theorem primeSeed89_count_282 : 59789534 ≤ weightedPrimeCount id primeSeed89Weights 282 := by
  exact
    le_trans (b := primeSeed89CountAt 282) (by decide +kernel)
      (primeSeed89_count_eq 282 (by decide)).le

/-- The weighted family through 89 has 2121938 products at budget 206. -/
theorem primeSeed89_family_206 :
    (weightedPrimeFamily primeSeed89Primes.toFinset primeSeed89Weight 206).card = 2121938 := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed89Weight 206 primeSeed89Primes primeSeed89Weights
          primeSeed89_labels.1 primeSeed89_labels.2.2 primeSeed89_labels.2.1).symm.trans
      ((primeSeed89_count_eq 206 (by decide)).symm.trans (by decide +kernel))

/-- The weighted family through 89 has 4099597 products at budget 220. -/
theorem primeSeed89_family_220 :
    (weightedPrimeFamily primeSeed89Primes.toFinset primeSeed89Weight 220).card = 4099597 := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed89Weight 220 primeSeed89Primes primeSeed89Weights
          primeSeed89_labels.1 primeSeed89_labels.2.2 primeSeed89_labels.2.1).symm.trans
      ((primeSeed89_count_eq 220 (by decide)).symm.trans (by decide +kernel))

/-- The weighted family through 89 has 6775332 products at budget 231. -/
theorem primeSeed89_family_231 :
    (weightedPrimeFamily primeSeed89Primes.toFinset primeSeed89Weight 231).card = 6775332 := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed89Weight 231 primeSeed89Primes primeSeed89Weights
          primeSeed89_labels.1 primeSeed89_labels.2.2 primeSeed89_labels.2.1).symm.trans
      ((primeSeed89_count_eq 231 (by decide)).symm.trans (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
