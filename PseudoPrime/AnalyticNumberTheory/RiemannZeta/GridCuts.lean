/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SingularityGeometry
public import PseudoPrime.AnalyticNumberTheory.Rectangles.GridCutConstruction

/-! # Kernel-independent zeta GridCuts -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/--
Construct strict grid cuts from the finite singularity ledger of a regular outer rectangle.

The real and imaginary lists are sorted coordinate-avoiding cuts selected between every ordered
pair of ledger coordinates, produced by the generic
`PseudoPrime.AnalyticNumberTheory.Rectangles.generatedStrictGridCuts` construction applied
to the outer singularity ledger.  Boundary regularity supplies the openness hypothesis the generic
constructor needs.  The result is the concrete grid used to eliminate the finite geometric
assumptions from the contour decomposition.
-/
noncomputable def riemannZetaGeneratedStrictGridCuts (z w : ℂ) (hre : z.re < w.re)
    (him : z.im < w.im) (hregular : RiemannZetaRectangleBoundaryIsRegular z w) :
    Rectangles.StrictGridCuts z w :=
  Rectangles.generatedStrictGridCuts (riemannZetaSingularitiesInRectangle z w) z w hre him
    fun _ hs ↦ singularity_mem_openBox hregular hs

/--
The generated finite cuts give complete interior separation for a regular ordered rectangle.

Finite avoidance choices, sorting, pair separation, open-cell disjointness, and grid coverage have
all been discharged upstream.  This theorem is the concrete geometry certificate consumed by the
remaining local boundary-deformation layer.
-/
theorem riemannZetaGeneratedGridInteriorSeparation {z w : ℂ} (hre : z.re < w.re) (him : z.im < w.im)
    (hregular : RiemannZetaRectangleBoundaryIsRegular z w) :
    let grid := riemannZetaGeneratedStrictGridCuts z w hre him hregular
    InteriorSeparation z w (Rectangles.rectangleGridCells z w grid.xcuts grid.ycuts).toFinset := by
  exact
    Rectangles.generatedGridInteriorSeparation (riemannZetaSingularitiesInRectangle z w) z w hre him
      (fun _ hs ↦ singularity_mem_openBox hregular hs)
      (fun _ hs ↦ (mem_riemannZetaSingularitiesInRectangle_iff.mp hs).1)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
