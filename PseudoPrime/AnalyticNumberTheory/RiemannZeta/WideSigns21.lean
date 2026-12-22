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

/-! # Additional endpoint signs 126 through 131 -/

public section

-- Keep only one pair of finite sums in memory at once.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 126. -/
theorem extra_sign_126 : extraCheck 126 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 127. -/
theorem extra_sign_127 : extraCheck 127 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 128. -/
theorem extra_sign_128 : extraCheck 128 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 129. -/
theorem extra_sign_129 : extraCheck 129 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 130. -/
theorem extra_sign_130 : extraCheck 130 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce the full pair of endpoint sums and their 14-step rounded squares.
/-- The endpoint comparison succeeds at extra center 131. -/
theorem extra_sign_131 : extraCheck 131 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
