module

public import BerryTabor.UnitySlice

@[expose] public section


/-! # Smoothness and the constant energy law on original action charts -/

noncomputable section
namespace BerryTabor.Liouville
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Canonical Canonical.Unity Canonical.Unity.ActionCoordinates Canonical.Calibration
open Toroidal Angular
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {L : Liouville μ W ι b d}
    {P : CotangentAtlas m d X I} {j : ι}
    [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X]


namespace Coordinates
variable [Nonempty ι] (F : L.Coordinates P j) (u : L.foliation.atlas.fixed)

theorem energy_leaf (x : E d) (hx : x ∈ coord d ⁻¹' L.O j) (z : X)
    (hz : z ∈ F.A.tube {x}) :
    L.foliation.atlas.energy u z = F.hamiltonian (L.foliation.atlas.energy u) x := by
  obtain ⟨v,hv,rfl⟩ := hz
  have he : v.val.2 = x := hv
  have h := F.subset hx
  let w : Base F.D := ⟨(0,x),mem_univ _,h⟩
  have ha := F.inside v (he.symm ▸ hx)
  have hb := F.inside w hx
  have hc : L.π j (F.A.phase v) = L.π j (F.A.phase w) := by
    rw [F.action v ha,F.action w hb,he]
  have hh : L.leaf (F.A.phase v) (F.A.phase w) := .inr ⟨j,ha,hb,hc⟩
  rw [hamiltonian,dite_eq_left h]
  exact L.foliation.atlas.energy_eq u hh

theorem hamiltonian_smooth :
    ContDiffOn ℝ ∞ (F.hamiltonian (L.foliation.atlas.energy u)) (coord d ⁻¹' L.O j) := by
  intro x hx
  let v : Base F.D := ⟨(0,x),mem_univ _,F.subset hx⟩
  let s := (j,F.A.phase v)
  have hv := F.inside v hx
  have he : L.π j (F.A.phase v) = coord d x := F.action _ hv
  have hy : x ∈ coord d ⁻¹' L.foliation.O s := by
    change coord d x ∈ (L.localSlice s).D
    rw [← he]
    exact (L.localSlice s).center hv
  have hs : ContDiffOn ℝ ∞ (L.foliation.chartAction u s ∘ coord d)
      (coord d ⁻¹' L.foliation.O s) :=
    (L.foliation.chartAction_smooth u s).comp (coord d).contDiff.contDiffOn (fun _ hx => hx)
  have h := (L.slice_open s).mem_nhds hy
  exact ((hs.contDiffAt h).congr_of_eventuallyEq
    ((F.slice_energy (s := s) u).eventuallyEq_of_mem h)).contDiffWithinAt

end Coordinates
end BerryTabor.Liouville
