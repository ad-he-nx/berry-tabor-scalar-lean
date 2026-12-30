module

public import BerryTabor.RephaseBalls

@[expose] public section


/-!
# An atlas of saturated canonical action-angle maps

No normalization, compact collars or preferred lifts are required of
these maps. We refine them at all base points by normalized action balls.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}

namespace ActionCoordinates
variable {A : ActionCoordinates P D} {B : ActionCoordinates P D'}

theorem Saturates.normalized (h : A.Saturates B) (a : Base D) (b : Base D') :
    (A.normalizedBall a).A.Saturates (B.normalizedBall b).A := by
  intro u v he w hw
  obtain ⟨z,hz,hz'⟩ := h (movedBase (A.recenter a) u) (movedBase (B.recenter b) v) he
    (movedBase (A.recenter a) w) (congrArg (fun y => y + A.translation a) hw)
  let t : Base (ball (B.normalizedBall b).center (B.normalizedBall b).radius) :=
    ⟨(z.val.1,v.val.2),mem_univ _,v.property.2⟩
  have ht : movedBase (B.recenter b) t = z := Subtype.ext (Prod.ext rfl hz'.symm)
  exact ⟨t,hz.trans (congrArg B.phase ht.symm),rfl⟩

end ActionCoordinates

variable [MeasurableSpace X] {μ : Measure X} {W : Set X} {ι : Type*}

structure TorusCover (μ : Measure X) (W : Set X) (P : CotangentAtlas m d X I) (ι : Type*) where
  D : ι → Set (E d)
  A : ∀ i, ActionCoordinates P (D i)
  inside : ∀ i, range (A i).phase ⊆ W
  full : (⋃ i, range (A i).phase) =ᵐ[μ] W
  saturated : ∀ i j, (A i).Saturates (A j)

namespace TorusCover
variable (T : TorusCover μ W P ι)

abbrev Index := Σ i : ι, Base (T.D i)

def block (j : T.Index) := (T.A j.1).normalizedBall j.2

theorem same (j k : T.Index) : (T.block j).A.Saturates (T.block k).A :=
  (T.saturated j.1 k.1).normalized _ _

theorem project (j : T.Index) : (T.block j).U ⊆ range (T.A j.1).phase :=
  (image_subset_range _ _).trans ((T.A j.1).normalized_image j.2)

theorem covered : (⋃ j : T.Index, (T.block j).U) = ⋃ i, range (T.A i).phase := by
  refine Subset.antisymm (iUnion_subset fun j => (T.project j).trans (subset_iUnion (fun i => range (T.A i).phase) j.1)) ?_
  intro x hx
  obtain ⟨i,u,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨i,u⟩,(T.A i).centered u⟩

end TorusCover
end BerryTabor.Canonical.Unity
