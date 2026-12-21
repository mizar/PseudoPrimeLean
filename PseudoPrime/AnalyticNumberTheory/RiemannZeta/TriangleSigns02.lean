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

/-! # Endpoint signs for boxes 20 through 29 -/

public section

-- Keep only one pair of endpoint sums in memory during reduction.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 20. -/
theorem endpoint_20 : endpointCheck 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 21. -/
theorem endpoint_21 : endpointCheck 21 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 22. -/
theorem endpoint_22 : endpointCheck 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 23. -/
theorem endpoint_23 : endpointCheck 23 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 24. -/
theorem endpoint_24 : endpointCheck 24 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 25. -/
theorem endpoint_25 : endpointCheck 25 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 26. -/
theorem endpoint_26 : endpointCheck 26 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 27. -/
theorem endpoint_27 : endpointCheck 27 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 28. -/
theorem endpoint_28 : endpointCheck 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 29. -/
theorem endpoint_29 : endpointCheck 29 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
