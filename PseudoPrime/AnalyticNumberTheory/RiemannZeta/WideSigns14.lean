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

/-! # Additional endpoint signs 84 through 89 -/

public section

-- Keep only one pair of finite sums in memory at once.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 84. -/
theorem extra_sign_84 : extraCheck 84 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 85. -/
theorem extra_sign_85 : extraCheck 85 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 86. -/
theorem extra_sign_86 : extraCheck 86 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 87. -/
theorem extra_sign_87 : extraCheck 87 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 88. -/
theorem extra_sign_88 : extraCheck 88 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 89. -/
theorem extra_sign_89 : extraCheck 89 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
