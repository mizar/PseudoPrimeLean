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

/-! # Additional endpoint signs 54 through 59 -/

public section

-- Keep only one pair of finite sums in memory at once.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 54. -/
theorem extra_sign_54 : extraCheck 54 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 55. -/
theorem extra_sign_55 : extraCheck 55 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 56. -/
theorem extra_sign_56 : extraCheck 56 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 57. -/
theorem extra_sign_57 : extraCheck 57 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 58. -/
theorem extra_sign_58 : extraCheck 58 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 59. -/
theorem extra_sign_59 : extraCheck 59 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
