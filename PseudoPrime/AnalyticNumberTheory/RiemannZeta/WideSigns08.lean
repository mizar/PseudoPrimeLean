/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideEndpoints
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideEndpoints
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleInteger
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleData

/-! # Additional endpoint signs 48 through 53 -/

public section

-- Keep only one pair of finite sums in memory at once.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 48. -/
theorem extra_sign_48 : extraCheck 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 49. -/
theorem extra_sign_49 : extraCheck 49 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 50. -/
theorem extra_sign_50 : extraCheck 50 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 51. -/
theorem extra_sign_51 : extraCheck 51 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 52. -/
theorem extra_sign_52 : extraCheck 52 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 53. -/
theorem extra_sign_53 : extraCheck 53 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
