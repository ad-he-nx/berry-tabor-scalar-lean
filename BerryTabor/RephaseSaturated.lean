module

public import BerryTabor.RephaseActionChart

@[expose] public section


/-!
# Saturated changes of regular action charts

Saturation is an assertion about the leaves only. Angles are recovered
from the chart and projected to their quotient before taking derivatives.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    {A : ActionCoordinates P D} {B : ActionCoordinates P D'}
    {x : Cover D} {y : Cover D'}

def Saturates (A : ActionCoordinates P D) (B : ActionCoordinates P D') :=
  ∀ (u : Base D) (v : Base D'), A.phase u = B.phase v →
    ∀ w : Base D, w.val.2 = u.val.2 →
      ∃ z : Base D', A.phase w = B.phase z ∧ z.val.2 = v.val.2

open Classical in
def coords (B : ActionCoordinates P D') (p : X) : Angular.Angle d × E d :=
  if h : ∃ v, p = B.phase v then h.choose.val else 0

theorem coords_phase (B : ActionCoordinates P D') (v : Base D') :
    B.coords (B.phase v) = v.val := by
  have h : ∃ w, B.phase v = B.phase w := ⟨v,rfl⟩
  rw [coords,dite_eq_left h,B.injective h.choose_spec.symm]

open Classical in
def pulled (A : ActionCoordinates P D) (B : ActionCoordinates P D') (z : E d × E d) :
    Angular.Angle d × E d :=
  if h : z ∈ univ ×ˢ D then B.coords (A.phase (projectBase ⟨z,h⟩)) else 0

theorem pulled_cover (A : ActionCoordinates P D) (B : ActionCoordinates P D') (x : Cover D) :
    A.pulled B x.val = B.coords (A.phase (projectBase x)) := by
  rw [pulled,dite_eq_left x.property]

def newAction (A : ActionCoordinates P D) (B : ActionCoordinates P D') (a : E d) :=
  (A.pulled B (0,a)).2

def newAngle (A : ActionCoordinates P D) (B : ActionCoordinates P D') (z : E d × E d) :=
  (A.pulled B z).1

theorem action_at (h : A.Saturates B) {u : Base D} {v : Base D'}
    (he : A.phase u = B.phase v) : A.newAction B u.val.2 = v.val.2 := by
  let z : Cover D := ⟨(0,u.val.2),mem_univ _,u.property.2⟩
  obtain ⟨w,hw,ha⟩ := h u v he (projectBase z) rfl
  change (A.pulled B z.val).2 = _
  rw [pulled_cover,hw,coords_phase]
  exact ha

theorem angle_at (he : A.phase (projectBase x) = B.phase (projectBase y)) :
    A.newAngle B x.val = Angular.project (coord d y.val.1) := by
  rw [newAngle,pulled_cover,he,coords_phase]
  rfl

theorem axis_lattice (i : Fin d) : TorusTransition.axis i =
    (integerAction d (Pi.basisFun ℤ (Fin d) i) : E d) := by
  apply (coord d).injective
  rw [integerAction_coord]
  funext j
  change (EuclideanSpace.single i (1 : ℝ) : E d) j = _
  simp [Pi.basisFun_apply,Pi.single_apply,PiLp.single_apply]

theorem angle_periodic (A : ActionCoordinates P D) (B : ActionCoordinates P D')
    (a : E d) (ha : a ∈ D) (i : Fin d) :
    A.newAngle B (TorusTransition.axis i,a) = A.newAngle B (0,a) := by
  let z : Cover D := ⟨(0,a),mem_univ _,ha⟩
  let k := Pi.basisFun ℤ (Fin d) i
  have he : (TorusTransition.axis i,a) = (shift k z).val := by
    change _ = (0 + (integerAction d k : E d),a + 0)
    rw [zero_add,add_zero,axis_lattice]
  change A.newAngle B _ = A.newAngle B z.val
  rw [he,newAngle,newAngle,pulled_cover,pulled_cover,projectBase_shift]

end BerryTabor.Canonical.Unity.ActionCoordinates
