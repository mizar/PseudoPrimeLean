/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleInteger
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleInteger
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters

/-! # Endpoint signs for boxes 40 through 49 -/

public section

-- Keep only one pair of endpoint sums in memory during reduction.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 40. -/
theorem endpoint_40 : endpointCheck 40 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 41. -/
theorem endpoint_41 : endpointCheck 41 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 42. -/
theorem endpoint_42 : endpointCheck 42 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 43. -/
theorem endpoint_43 : endpointCheck 43 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 44. -/
theorem endpoint_44 : endpointCheck 44 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 45. -/
theorem endpoint_45 : endpointCheck 45 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 46. -/
theorem endpoint_46 : endpointCheck 46 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 47. -/
theorem endpoint_47 : endpointCheck 47 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 48. -/
theorem endpoint_48 : endpointCheck 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 49. -/
theorem endpoint_49 : endpointCheck 49 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
