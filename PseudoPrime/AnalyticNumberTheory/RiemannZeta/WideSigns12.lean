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

/-! # Additional endpoint signs 72 through 77 -/

public section

-- Keep only one pair of finite sums in memory at once.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 72. -/
theorem extra_sign_72 : extraCheck 72 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 73. -/
theorem extra_sign_73 : extraCheck 73 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 74. -/
theorem extra_sign_74 : extraCheck 74 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 75. -/
theorem extra_sign_75 : extraCheck 75 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 76. -/
theorem extra_sign_76 : extraCheck 76 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 77. -/
theorem extra_sign_77 : extraCheck 77 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
