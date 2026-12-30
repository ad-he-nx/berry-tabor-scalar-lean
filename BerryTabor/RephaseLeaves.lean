module

public import BerryTabor.RephaseAtlas

@[expose] public section


/-! # The action projection and the overlap law on nested action balls -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)}

namespace ActionCoordinates
variable (A : ActionCoordinates P D)

def action (x : X) := coord d (A.coords x).2

theorem action_phase (u : Base D) : A.action (A.phase u) = coord d u.val.2 := by
  rw [action,coords_phase]

theorem action_outside {x : X} (hx : x ∉ range A.phase) : A.action x = 0 := by
  have hn : ¬∃ u, x = A.phase u := fun h => hx ⟨_,h.choose_spec.symm⟩
  rw [action,coords,dite_eq_right hn]
  exact map_zero _

theorem tube_action {K : Set (E d)} :
    A.tube K = range A.phase ∩ A.action ⁻¹' (coord d '' K) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,rfl⟩,u.val.2,hu,(A.action_phase _).symm⟩
  rintro ⟨⟨u,rfl⟩,hu⟩
  rw [mem_preimage,action_phase] at hu
  obtain ⟨v,hv,he⟩ := hu
  exact ⟨u,show u.val.2 ∈ K from (coord d).injective he ▸ hv,rfl⟩

end ActionCoordinates

namespace ActionBall
variable (F : ActionBall P)

def O := coord d '' F.zone

theorem preimage : coord d ⁻¹' F.O = F.zone :=
  Set.preimage_image_eq _ (coord d).injective

theorem base : IsOpen F.O := (coord d).toHomeomorph.isOpenMap _ F.opened

theorem maps : MapsTo F.A.action F.U F.O := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u.val.2,hu,(F.A.action_phase _).symm⟩

theorem law {G : ActionBall P} (h : F.A.Saturates G.A)
    {x y : X} (hx : x ∈ F.U) (hy : y ∈ F.U) (he : F.A.action x = F.A.action y)
    (hk : x ∈ G.U) : y ∈ G.U ∧ G.A.action x = G.A.action y := by
  obtain ⟨u,-,rfl⟩ := hx
  obtain ⟨w,-,rfl⟩ := hy
  obtain ⟨v,hv,hv'⟩ := hk
  rw [F.A.action_phase,F.A.action_phase] at he
  obtain ⟨z,hz,hz'⟩ := h _ _ hv'.symm w ((coord d).injective he.symm)
  refine ⟨⟨z,show z.val.2 ∈ G.zone from by rw [hz']; exact hv,hz.symm⟩,?_⟩
  rw [← hv',hz,G.A.action_phase,G.A.action_phase,hz']

end ActionBall
end BerryTabor.Canonical.Unity
