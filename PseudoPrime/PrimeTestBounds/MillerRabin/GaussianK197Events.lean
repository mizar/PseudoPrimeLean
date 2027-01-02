/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Notation

/-! # Gap encoding of the prime events in the K197 boundary certificates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Expand a run of length `n` starting at `p`, reading successive increments
from the low bytes of `gaps`. The run proposes events of exponent one.
The signed Chebyshev walk checks the labels and order of every event. -/
def k197PrimeRun : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | n + 1, p, gaps => (p, p, 1) :: k197PrimeRun n (p + gaps % 256) (gaps / 256)

end PseudoPrime.PrimeTestBounds.MillerRabin
