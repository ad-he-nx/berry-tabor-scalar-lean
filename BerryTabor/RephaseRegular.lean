module

public import BerryTabor.RephaseShrink

@[expose] public section


/-! # The angular transitions of extended physical action charts -/
noncomputable section
namespace BerryTabor.Liouville.Coordinates
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Canonical Canonical.Unity Canonical.Unity.ActionCoordinates Canonical.Calibration
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {L : Liouville μ W ι b d}
    {P : CotangentAtlas m d X I} {j : ι} (F : L.Coordinates P j)

def chart : ActionCoordinates P (coord d ⁻¹' L.O j) :=
  F.A.shrink ((L.base j).preimage (coord d).continuous) F.subset

theorem parametrizes : L.Parametrizes j F.chart where
  inside u := F.inside (includeBase F.subset u) u.property.2
  action u := F.action _ (F.inside (includeBase F.subset u) u.property.2)
  covers y hy hm := by
    obtain ⟨u,rfl⟩ := F.covers y hy
    rw [F.action u hy,ContinuousLinearEquiv.symm_apply_apply] at hm
    exact ⟨⟨u.val,mem_univ _,hm⟩,rfl⟩

theorem regular (G : ∀ i, L.Coordinates P i) : L.RegularCoordinates P := by
  intro i x hx
  refine ⟨_,(G i).chart,(G i).parametrizes,?_⟩
  rw [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
  exact L.maps i hx

theorem lifted (G : ∀ i, L.Coordinates P i) : L.LiftedChanges := (regular G).lifted

theorem affine (G : ∀ i, L.Coordinates P i) : L.Affine := (regular G).affine

end BerryTabor.Liouville.Coordinates
