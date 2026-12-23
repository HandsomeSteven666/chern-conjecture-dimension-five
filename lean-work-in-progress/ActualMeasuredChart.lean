import MeasuredAtlas
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set MeasureTheory
namespace ChernFive
noncomputable section
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Coord5 M]
/-- Extend the chart inverse by its center off the genuine chart target;
this makes it globally measurable without imposing an assumption on the
arbitrary total extension of a partial homeomorphism. -/
noncomputable def actualMeasuredChart (a : M) : MeasuredChart M Coord5 := by
  classical
  let e := chartAt Coord5 a
  refine ⟨e.source,e.target,e,e.target.piecewise e.symm (fun _=>a),e.open_source.measurableSet,e.open_target.measurableSet,?_,fun _ h=>e.map_source h,?_,?_,?_⟩
  · exact e.continuousOn_symm.measurable_piecewise continuousOn_const e.open_target.measurableSet
  · intro y hy; rw [piecewise_eq_of_mem _ _ _ hy];exact e.map_target hy
  · intro x hx;rw [piecewise_eq_of_mem _ _ _ (e.map_source hx)];exact e.left_inv hx
  · intro y hy;rw [piecewise_eq_of_mem _ _ _ hy];exact e.right_inv hy
#print axioms actualMeasuredChart
end
end ChernFive
