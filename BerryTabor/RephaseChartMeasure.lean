module

public import BerryTabor.RephaseCotangentForm

@[expose] public section


/-! # Lebesgue measure transported by a single cotangent chart -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff ENNReal NNReal
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace CotangentAtlas
open scoped RealInnerProductSpace
variable {i j : I} {w : E d × E d}

open Classical in
def extended (P : CotangentAtlas m d X I) (i : I) :=
  (P.product i).piecewise (P.physical i) (fun _ => P.physical i 0)

theorem extended_eq (hw : w ∈ P.product i) :
    P.extended i w = P.physical i w := by
  classical
  exact piecewise_eq_of_mem _ _ _ hw

theorem read_injOn (P : CotangentAtlas m d X I) (i : I) :
    InjOn (P.read i) (P.domain i) := (P.read_back i).injOn

theorem image_restricted (P : CotangentAtlas m d X I) (i : I) (S : Set X) :
    P.read i '' (S ∩ P.domain i) = P.extended i ⁻¹' S ∩ P.product i := by
  ext w
  constructor
  · rintro ⟨x,⟨hx,hi⟩,rfl⟩
    refine ⟨?_,P.read_maps i hi⟩
    rwa [mem_preimage,extended_eq (P.read_maps i hi),P.read_back i hi]
  rintro ⟨hw,hi⟩
  rw [mem_preimage,extended_eq hi] at hw
  exact ⟨_,⟨hw,P.physical_maps i hi⟩,P.physical_back i hi⟩

variable [TopologicalSpace X] [ChartedSpace (Space b) X] (h : P.Smooth b)
variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} {S : Set X}

def chartMeasure (P : CotangentAtlas m d X I) (i : I) : Measure X :=
  (volume.restrict (P.product i)).map (P.extended i)

include h in
theorem Smooth.extended_measurable (i : I) : Measurable (P.extended i) := by
  classical
  exact (h.back i).continuousOn.measurable_piecewise continuous_const.continuousOn
    (P.product_open i).measurableSet

include h in
theorem Smooth.chartMeasure_apply (i : I) (hm : MeasurableSet S) :
    P.chartMeasure i S = volume (P.read i '' (S ∩ P.domain i)) := by
  rw [chartMeasure,Measure.map_apply (h.extended_measurable i) hm,
    Measure.restrict_apply (h.extended_measurable i hm),P.image_restricted]

include h in
theorem Smooth.read_measurable (hi : S ⊆ P.domain i) (hm : MeasurableSet S) :
    MeasurableSet (P.read i '' S) := by
  rw [← inter_eq_self_of_subset_left hi,P.image_restricted]
  exact (h.extended_measurable i hm).inter (P.product_open i).measurableSet

end CotangentAtlas
end BerryTabor.Canonical.Unity
