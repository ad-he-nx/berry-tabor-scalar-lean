module

public import BerryTabor.RephaseTilePhase

@[expose] public section


/-! # Phase volume in local cotangent coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


theorem read_image (s : Set X) :
    P.read T.i '' (s ∩ P.project ⁻¹' T.image) =
      T.localPoint ⁻¹' s ∩ (T.V ×ˢ (univ : Set (E d))) := by
  ext w
  constructor
  · rintro ⟨x,⟨hs,hx⟩,rfl⟩
    refine ⟨?_,hx.2,mem_univ _⟩
    rw [mem_preimage,T.local_eq (w := P.read T.i x) hx.2,P.read_back _ hx.1]
    exact hs
  rcases w with ⟨q,p⟩
  rintro ⟨hs,hq,-⟩
  have he := T.target hq
  rw [mem_preimage,T.local_eq hq] at hs
  refine ⟨P.physical T.i (q,p),⟨hs,?_⟩, P.physical_back _ ⟨he,mem_univ _⟩⟩
  rw [mem_preimage,P.base _ _ he]
  exact ⟨(P.chart T.i).e.map_target he,
    show (P.chart T.i).e ((P.chart T.i).e.symm q) ∈ T.V by
      rwa [(P.chart T.i).e.right_inv he]⟩

variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

include h hv in
theorem physical_measure :
    MeasurePreserving T.localPoint ((volume.restrict T.V).prod volume)
      (μ.restrict (P.project ⁻¹' T.image)) := by
  refine ⟨T.local_measurable h,?_⟩
  ext1 s hs
  rw [Measure.map_apply (T.local_measurable h) hs, Measure.restrict_apply hs,
    hv T.i (s ∩ P.project ⁻¹' T.image) (fun x hx => hx.2.1) (hs.inter (T.open_image.preimage h.continuous).measurableSet),
    T.read_image,Measure.volume_eq_prod,← Measure.restrict_apply (T.local_measurable h hs),
    ← Measure.prod_restrict,Measure.restrict_univ]

include h hv in
theorem phase_change :
    MeasurePreserving T.phase ((volume.restrict T.domain).prod volume)
      (μ.restrict (P.project ⁻¹' T.image)) :=
  (T.physical_measure h hv).comp (T.rep_measure.prod (PiLp.volume_preserving_toLp (Fin d)))


end Tile
end BerryTabor.Canonical.Unity

