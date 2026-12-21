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

/-! # Endpoint signs for boxes 240 through 249 -/

public section

-- Keep only one pair of endpoint sums in memory during reduction.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 240. -/
theorem endpoint_240 : endpointCheck 240 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 241. -/
theorem endpoint_241 : endpointCheck 241 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 242. -/
theorem endpoint_242 : endpointCheck 242 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 243. -/
theorem endpoint_243 : endpointCheck 243 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 244. -/
theorem endpoint_244 : endpointCheck 244 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 245. -/
theorem endpoint_245 : endpointCheck 245 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 246. -/
theorem endpoint_246 : endpointCheck 246 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 247. -/
theorem endpoint_247 : endpointCheck 247 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 248. -/
theorem endpoint_248 : endpointCheck 248 = true := by decide +kernel

set_option maxRecDepth 8192 in
-- Reduce two sums with 1024 terms and fourteen rounded squares per term.
/-- The rational dot test succeeds for both endpoints of box 249. -/
theorem endpoint_249 : endpointCheck 249 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
