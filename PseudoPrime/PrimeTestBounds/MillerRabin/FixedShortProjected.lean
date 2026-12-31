/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortFreeMesh
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPageRead

/-! # Projected mesh comparisons for the direct prefix -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate the minimum on the projected mesh. Only blocks crossing
zero need all 32 fine weights, even for rows with oscillating lags. -/
def ShortRow.freeDot (a : ShortRow) (r : ℕ) : ℤ :=
  pageFree a r 6 0 savedMeshPages coarseLeft coarseRight

/-- The checked projection preserves the exact signed minimum for
every row and multiplier, allowing evaluation in the initial comparisons. -/
theorem ShortRow.mesh_free_coarse (a : ShortRow) (r : ℕ) :
    meshDot (a.meshFree r) = a.freeDot r := by
  rw [mesh_dot_read]
  rw [mesh_data_pages]
  exact (page_tests_sound a r 6 0 _ _ saved_mesh_bounds weights_checked).2

/-- When the cutoff covers the direct mesh, the projected linear
sum suffices for the full signed prefix. -/
theorem ShortRow.Valid.linear_prefix {a : ShortRow} (ha : a.Valid) (hn : 1210 ≤ a.s * a.n) {X : ℝ}
    (hx : 179871 ≤ X) {z : ℤ} (hz : a.linearDot = z) :
    ((3 * z - 3 * (32 * a.W) * 16394915082 : ℤ) : ℝ) / (32 * a.W * 10 ^ 20) ≤
      signedPairMass a.test X 179872 := by
  exact ha.covered_prefix hn hx (a.mesh_linear.trans hz)

end PseudoPrime.PrimeTestBounds.MillerRabin
