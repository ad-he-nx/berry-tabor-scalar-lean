module

public import BerryTabor.RephaseChartMeasure

@[expose] public section


/-! # Canonical volume agrees on cotangent coordinate overlaps -/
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

variable {S : Set X}

theorem maps_overlap (hi : S ⊆ P.domain i) (hj : S ⊆ P.domain j) :
    P.read i '' S ⊆ P.overlap i j := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨P.read_maps i (hi hx),?_⟩
  rw [mem_preimage,P.read_back i (hi hx)]
  exact hj hx

theorem transit_image (hi : S ⊆ P.domain i) (j : I) :
    P.transit i j '' (P.read i '' S) = P.read j '' S := by
  rw [image_image]
  apply Set.image_congr
  intro x hx
  exact congrArg (P.read j) (P.read_back i (hi hx))

theorem transit_injOn (hi : S ⊆ P.domain i) (hj : S ⊆ P.domain j) :
    InjOn (P.transit i j) (P.read i '' S) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  rw [transit,Function.comp_apply,Function.comp_apply,P.read_back i (hi hx),
    P.read_back i (hi hy)] at he
  exact congrArg (P.read i) (P.read_injOn j (hj hx) (hj hy) he)

variable [TopologicalSpace X] [ChartedSpace (Space b) X] (h : P.Smooth b)
variable [MeasurableSpace X] [BorelSpace X]

include h in
theorem Smooth.equal_volume (hi : S ⊆ P.domain i) (hj : S ⊆ P.domain j)
    (hm : MeasurableSet S) : volume (P.read i '' S) = volume (P.read j '' S) := by
  let : (volume : Measure (E d × E d)).IsAddHaarMeasure := by
    rw [← (Bilinear.split_volume d).map_eq]
    exact (Bilinear.split d).isAddHaarMeasure_map volume
  let f' (z : E d × E d) := (fderiv ℝ (P.first i j) z).prod (fderiv ℝ (P.second i j) z)
  have he : ∀ z ∈ P.read i '' S, HasFDerivWithinAt (P.transit i j) (f' z) (P.read i '' S) z := by
    intro z hz
    have hc := h.transit_canonical (maps_overlap hi hj hz)
    exact (((hc.1.differentiableAt (by simp)).hasFDerivAt).prodMk
      ((hc.2.1.differentiableAt (by simp)).hasFDerivAt)).hasFDerivWithinAt
  have hh := h.read_measurable hi hm
  rw [← transit_image hi j,
    ← lintegral_abs_det_fderiv_eq_addHaar_image volume hh he (transit_injOn hi hj)]
  have heq : (fun z => ENNReal.ofReal |(f' z).det|) =ᵐ[volume.restrict (P.read i '' S)]
      (fun _ => 1) := by
    filter_upwards [ae_restrict_mem hh] with z hz
    rw [show |(f' z).det| = 1 from
      (h.transit_canonical (maps_overlap hi hj hz)).2.2.volume,ENNReal.ofReal_one]
  rw [lintegral_congr_ae heq]
  simp

end CotangentAtlas
end BerryTabor.Canonical.Unity
