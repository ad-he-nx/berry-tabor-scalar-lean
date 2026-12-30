module

public import BerryTabor.RephaseReadPhase

@[expose] public section


/-! # Continuity of the action charts and properness of their projections -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)}
    [TopologicalSpace X] [ChartedSpace (Space b) X]

namespace ActionCoordinates
variable (A : ActionCoordinates P D)

theorem phase_continuous (h : P.Smooth b) : Continuous A.phase := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨i,hi⟩ := P.cover (A.base u)
  have hc := A.read_continuous hi
  have hm := P.read_maps i (show A.phase u ∈ P.domain i from hi)
  apply (((h.back i).continuousOn.continuousAt ((P.product_open i).mem_nhds hm)).comp (f := P.read i ∘ A.phase) hc).congr_of_eventuallyEq
  filter_upwards [A.continuous.continuousAt.eventually ((P.chart i).e.open_source.eventually_mem hi)]
    with y hy
  exact (P.read_back i hy).symm

theorem tube_compact (h : P.Smooth b) {K : Set (E d)} (hk : IsCompact K) (hs : K ⊆ D) :
    IsCompact (A.tube K) := (base_compact hk hs).image (A.phase_continuous h)

end ActionCoordinates

namespace ActionBall
variable (F : ActionBall P)

omit [TopologicalSpace X] [ChartedSpace (Space b) X] in
theorem restrict_action {K : Set (Rare.Box.Point d)} (hs : K ⊆ F.O) :
    F.U ∩ F.A.action ⁻¹' K = F.A.tube (coord d ⁻¹' K) := by
  have he : (coord d ⁻¹' K) ⊆ F.zone := by rw [← F.preimage]; exact preimage_mono hs
  ext x
  constructor
  · rintro ⟨⟨u,_,rfl⟩,hk⟩
    rw [mem_preimage,F.A.action_phase] at hk
    exact ⟨u,hk,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨⟨u,he hu,rfl⟩,by rw [mem_preimage,F.A.action_phase]; exact hu⟩

theorem proper (h : P.Smooth b) (K : Set (Rare.Box.Point d)) (hk : IsCompact K) (hs : K ⊆ F.O) :
    IsCompact (F.U ∩ F.A.action ⁻¹' K) := by
  rw [F.restrict_action hs]
  apply F.A.tube_compact h ((coord d).toHomeomorph.isCompact_preimage.mpr hk)
  exact (preimage_mono hs).trans (by change coord d ⁻¹' F.O ⊆ _; rw [F.preimage]; exact F.inside)

end ActionBall
end BerryTabor.Canonical.Unity
