module

public import BerryTabor.RephaseLiouville

@[expose] public section


/-! # The refinement preserves precisely the original regular tori -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {ι : Type*}

namespace ActionCoordinates
variable {D : Set (E d)} (A : ActionCoordinates P D) (u : Base D)

theorem normalized_fiber (v : Base D) (he : u.val.2 = v.val.2) :
    A.phase v ∈ (A.normalizedBall u).U ∧
    (A.normalizedBall u).A.action (A.phase v) = coord d (A.normalizedBall u).center := by
  let B := A.normalizedBall u
  let w : Base (ball B.center B.radius) :=
    ⟨(v.val.1,B.center),mem_univ _,mem_ball_self B.pos⟩
  have hw : B.A.phase w = A.phase v := by
    refine congrArg A.phase (Subtype.ext (Prod.ext rfl ?_))
    change A.originActions u.val.2 + A.translation u = v.val.2
    rw [translation,add_sub_cancel,he]
  exact ⟨⟨w,B.member,hw⟩,hw ▸ B.A.action_phase w⟩

end ActionCoordinates

namespace TorusCover
variable [MeasurableSpace X] {μ : Measure X} {W : Set X} (T : TorusCover μ W P ι)

def sameLeaf (x y : X) : Prop :=
  x = y ∨ ∃ (i : ι) (u v : Base (T.D i)),
    (T.A i).phase u = x ∧ (T.A i).phase v = y ∧ u.val.2 = v.val.2

theorem nonempty (hw : μ W ≠ 0) : Nonempty T.Index := by
  have he : μ (⋃ i, range (T.A i).phase) ≠ 0 := (measure_congr T.full).trans_ne hw
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero he
  obtain ⟨i,u,_⟩ := mem_iUnion.mp hx
  exact ⟨⟨i,u⟩⟩

variable [TopologicalSpace X] [ChartedSpace (Space (d+d)) X]
    [IsManifold 𝓘(ℝ,Space (d+d)) ∞ X]
    [BorelSpace X]
    (h : P.Smooth (d+d)) (hv : P.PhaseVolume μ) [CompactSpace M]

theorem leaf (x y : X) : (T.liouville h hv).leaf x y ↔ T.sameLeaf x y := by
  apply or_congr_right
  constructor
  · rintro ⟨j,hx,hy,he⟩
    change x ∈ (T.block j).U at hx
    change y ∈ (T.block j).U at hy
    change (T.block j).A.action x = (T.block j).A.action y at he
    obtain ⟨u,-,rfl⟩ := hx
    obtain ⟨v,-,rfl⟩ := hy
    rw [ActionCoordinates.action_phase,ActionCoordinates.action_phase] at he
    refine ⟨j.1,ActionCoordinates.movedBase ((T.A _).recenter j.2) u,
      ActionCoordinates.movedBase ((T.A _).recenter j.2) v,rfl,rfl,?_⟩
    exact congrArg (fun z => z + (T.A j.1).translation j.2) ((coord d).injective he)
  rintro ⟨i,u,v,rfl,rfl,he⟩
  have ha := (T.A i).normalized_fiber u u rfl
  have hb := (T.A i).normalized_fiber u v he
  exact ⟨⟨i,u⟩,ha.1,hb.1,ha.2.trans hb.2.symm⟩

end TorusCover
end BerryTabor.Canonical.Unity
