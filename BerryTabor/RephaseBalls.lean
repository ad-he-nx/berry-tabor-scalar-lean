module

public import BerryTabor.RephaseNormalize

@[expose] public section


/-! # Nested normalized action balls about an arbitrary regular torus -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}

structure ActionBall (P : CotangentAtlas m d X I) where
  center : E d
  radius : ℝ
  pos : 0 < radius
  A : ActionCoordinates P (ball center radius)
  normalized : A.Normalized 0 center

namespace ActionBall
variable (F : ActionBall P)

def zone := ball F.center (F.radius / 2)
def U := F.A.tube F.zone

theorem opened : IsOpen F.zone := isOpen_ball

theorem member : F.center ∈ F.zone := mem_ball_self (half_pos F.pos)

theorem compact : IsCompact (closure F.zone) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

theorem room : closure F.zone ⊆ ball F.center F.radius :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self F.pos))

theorem inside : F.zone ⊆ ball F.center F.radius := subset_closure.trans F.room

end ActionBall

namespace ActionCoordinates
variable (A : ActionCoordinates P D) (u : Base D)

def size := (isOpen_iff.mp A.opened _ u.property.2).choose

theorem size_pos : 0 < A.size u := (isOpen_iff.mp A.opened _ u.property.2).choose_spec.1

def translation := u.val.2 - A.originActions u.val.2

theorem recenter (x : E d) (hx : x ∈ ball (A.originActions u.val.2) (A.size u)) :
    x + A.translation u ∈ D := by
  apply (isOpen_iff.mp A.opened _ u.property.2).choose_spec.2
  rw [mem_ball,dist_eq_norm,translation,show x + (u.val.2 - A.originActions u.val.2) -
    u.val.2 = x - A.originActions u.val.2 by abel,← dist_eq_norm]
  exact hx

def normalizedBall : ActionBall P where
  center := A.originActions u.val.2
  radius := A.size u
  pos := A.size_pos u
  A := A.moved isOpen_ball (A.recenter u)
  normalized := A.moved_normalized isOpen_ball (A.recenter u) (mem_ball_self (A.size_pos u))
    (by rw [translation,add_sub_cancel])

theorem centered : A.phase u ∈ (A.normalizedBall u).U := by
  let B := A.normalizedBall u
  let w : Base (ball B.center B.radius) :=
    ⟨(u.val.1,B.center),mem_univ _,mem_ball_self B.pos⟩
  refine ⟨w,B.member,congrArg A.phase ?_⟩
  refine Subtype.ext (Prod.ext rfl ?_)
  change A.originActions u.val.2 + A.translation u = u.val.2
  rw [translation,add_sub_cancel]

theorem normalized_image : range (A.normalizedBall u).A.phase ⊆ range A.phase := by
  rintro _ ⟨w,rfl⟩
  exact ⟨movedBase (A.recenter u) w,rfl⟩

end ActionCoordinates
end BerryTabor.Canonical.Unity
