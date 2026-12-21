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

/-! # Endpoint signs for boxes 220 through 229 -/

public section

-- Keep only one pair of endpoint sums in memory during reduction.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 220. -/
theorem endpoint_220 : endpointCheck 220 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 221. -/
theorem endpoint_221 : endpointCheck 221 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 222. -/
theorem endpoint_222 : endpointCheck 222 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 223. -/
theorem endpoint_223 : endpointCheck 223 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 224. -/
theorem endpoint_224 : endpointCheck 224 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 225. -/
theorem endpoint_225 : endpointCheck 225 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 226. -/
theorem endpoint_226 : endpointCheck 226 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 227. -/
theorem endpoint_227 : endpointCheck 227 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 228. -/
theorem endpoint_228 : endpointCheck 228 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 229. -/
theorem endpoint_229 : endpointCheck 229 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
