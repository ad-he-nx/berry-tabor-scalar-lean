module

public import BerryTabor.RephaseCoordinates

@[expose] public section


/-! # Restricting a regular action map to an arbitrary open subdomain -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    {A : ActionCoordinates P D} {B : ActionCoordinates P D'}

def includeBase (hs : D' ⊆ D) (u : Base D') : Base D :=
  ⟨u.val,mem_univ _,hs u.property.2⟩

theorem shrink_cover (ho : IsOpen D') (hs : D' ⊆ D) (a : Base D → E d)
    (x : Cover D') : onCover (a ∘ includeBase hs) =ᶠ[𝓝 x.val] onCover a := by
  filter_upwards [(isOpen_univ.prod ho).eventually_mem x.property] with y hy
  have hh : y ∈ univ ×ˢ D := ⟨mem_univ _,hs hy.2⟩
  rw [onCover,onCover,dite_eq_left hy,dite_eq_left hh]
  rfl

def shrink (A : ActionCoordinates P D) (ho : IsOpen D') (hs : D' ⊆ D) :
    ActionCoordinates P D' where
  opened := ho
  phase := A.phase ∘ includeBase hs
  injective := A.injective.comp (fun _ _ h => Subtype.ext (congrArg (fun z : Base D => z.val) h))
  continuous := A.continuous.comp (show Continuous (includeBase hs) from
    continuous_subtype_val.subtype_mk _)
  canonical i x hx := by
    let y : Cover D := ⟨x.val,mem_univ _,hs x.property.2⟩
    have hc := A.canonical i y hx
    have hq := shrink_cover ho hs ((P.chart i).e ∘ P.project ∘ A.phase) x
    have hp := shrink_cover ho hs (P.momentum i ∘ A.phase) x
    refine ⟨hc.1.congr_of_eventuallyEq hq,hc.2.1.congr_of_eventuallyEq hp,?_⟩
    exact (hq.fderiv_eq (𝕜 := ℝ)).symm ▸ (hp.fderiv_eq (𝕜 := ℝ)).symm ▸ hc.2.2

end BerryTabor.Canonical.Unity.ActionCoordinates
