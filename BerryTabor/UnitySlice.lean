module

public import BerryTabor.UnityChecks
public import BerryTabor.LocalProductPrediction
public import BerryTabor.RephaseExactSelection

@[expose] public section


/-!
# Original action coordinates and smaller foliation slices

The smaller section of a foliation chart and the zero-angle section
give the same Hamiltonian on their common base. The physical tube of
every subset of that base is also the same in both descriptions.
-/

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


variable (L) in
theorem slice_sub (s : ι × X) :
    coord d ⁻¹' L.foliation.O s ⊆ coord d ⁻¹' L.O s.1 :=
  preimage_mono (L.localSlice s).sub

variable (L) in
theorem slice_open (s : ι × X) : IsOpen (coord d ⁻¹' L.foliation.O s) :=
  (L.localSlice s).opened.preimage (coord d).continuous

def sliced (L : Liouville μ W ι b d) {r : ι → ℕ}
    (g : ∀ j, OpenPrescription (coord d ⁻¹' L.O j) (r j)) (s : ι × X) :
    OpenPrescription (coord d ⁻¹' L.foliation.O s) (r s.1) :=
  (g s.1).restrict (L.slice_open s) (L.slice_sub s)

namespace Coordinates
variable (F : L.Coordinates P j)

open Classical in
def hamiltonian (H : X → ℝ) (x : E d) : ℝ :=
  if h : x ∈ F.D then H (F.A.phase ⟨(0,x),mem_univ _,h⟩) else 0

variable {s : ι × X}

theorem slice_tube (F : L.Coordinates P s.1) {K : Set (E d)}
    (hk : K ⊆ coord d ⁻¹' L.foliation.O s) :
    F.A.tube K = L.foliation.fullTube s K := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hu := F.inside x (L.slice_sub s (hk hx))
    have he := F.action x hu
    exact ⟨⟨hu,show L.π s.1 (F.A.phase x) ∈ (L.localSlice s).D from he.symm ▸ hk hx⟩,
      ⟨x.val.2,hx,he.symm⟩⟩
  rintro ⟨hy,⟨v,hv,he⟩⟩
  obtain ⟨x,rfl⟩ := F.covers _ hy.1
  have hc : v = x.val.2 := (coord d).injective (he.trans (F.action x hy.1))
  exact ⟨x,show x.val.2 ∈ K from hc ▸ hv,rfl⟩

variable [Nonempty ι]

theorem slice_energy (F : L.Coordinates P s.1) (u : L.foliation.atlas.fixed) :
    EqOn (F.hamiltonian (L.foliation.atlas.energy u))
      (L.foliation.chartAction u s ∘ coord d) (coord d ⁻¹' L.foliation.O s) := by
  intro x hx
  have h := L.slice_sub s hx
  have hm := F.subset h
  let v : Base F.D := ⟨(0,x),mem_univ _,hm⟩
  have hu := F.inside v h
  have he : L.π s.1 (F.A.phase v) = coord d x := F.action v hu
  have ht : F.A.phase v ∈ L.foliation.U s :=
    ⟨hu,show L.π s.1 (F.A.phase v) ∈ (L.localSlice s).D from he.symm ▸ hx⟩
  have hv := L.foliation.chartAction_eq u s _ ht
  change L.foliation.chartAction u s (L.π s.1 (F.A.phase v)) = _ at hv
  rw [he] at hv
  rw [hamiltonian,dite_eq_left hm]
  exact hv.symm

end Coordinates
end BerryTabor.Liouville
