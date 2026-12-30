module

public import BerryTabor.FoliationTransition

@[expose] public section


/-! # The almost-everywhere Hessian statement in all compatible action coordinates -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Foliation

variable {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b (n+2))


open Probe Jets

def Nondegenerate (u : A.atlas.fixed) :=
  ∀ᵐ x ∂μ.restrict W, ∀ j, x ∈ A.U j →
    (hessian (A.chartAction u j) (A.π j x)).det ≠ 0

theorem nondegenerate (ha : A.Affine) {u : A.atlas.fixed} (hr : A.atlas.atlas.regular u) :
    A.Nondegenerate u := by
  have hh (i : ℕ) : ∀ᵐ x ∂μ, x ∈ A.region i →
      Jets.Regular (A.atlas.read i u).val (A.π (A.J i) x) := by
    refine (ae_restrict_iff' (A.partition.measurableSet i)).mp ?_
    apply ae_of_ae_map (A.measurable _).aemeasurable
    erw [A.projection_base i]
    exact hr i
  unfold Nondegenerate
  rw [← Measure.restrict_congr_set A.region_cover]
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hh),
      ae_restrict_mem (MeasurableSet.iUnion A.partition.measurableSet)] with x hx h'
  obtain ⟨i,hi⟩ := mem_iUnion.mp h'
  exact A.full_hessian u ha hi (hx i hi)

end Foliation
end BerryTabor
