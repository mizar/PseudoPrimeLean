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

/-! # Endpoint signs for boxes 10 through 19 -/

public section

-- Keep only one pair of endpoint sums in memory during reduction.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 10. -/
theorem endpoint_10 : endpointCheck 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 11. -/
theorem endpoint_11 : endpointCheck 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 12. -/
theorem endpoint_12 : endpointCheck 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 13. -/
theorem endpoint_13 : endpointCheck 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 14. -/
theorem endpoint_14 : endpointCheck 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 15. -/
theorem endpoint_15 : endpointCheck 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 16. -/
theorem endpoint_16 : endpointCheck 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 17. -/
theorem endpoint_17 : endpointCheck 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 18. -/
theorem endpoint_18 : endpointCheck 18 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 19. -/
theorem endpoint_19 : endpointCheck 19 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
