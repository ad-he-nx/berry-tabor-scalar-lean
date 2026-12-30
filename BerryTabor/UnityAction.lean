module

public import BerryTabor.UnityTransport

@[expose] public section


/-!
# Action coordinates in a physical cotangent atlas

The canonical condition concerns the ordinary position and momentum in
each chart. Their compatibility, the periodicity of the lifts and the
open cover used by the Maslov construction are derived below.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

open Calibration Maslov Maslov.Geometry IntegralActions
open Rare.Box (Label)
open scoped RealInnerProductSpace
variable {P : CotangentAtlas m d X I} {D : Set (E d)}


open Classical in
def onCover (a : Base D → E d) (x : E d × E d) : E d :=
  if h : x ∈ univ ×ˢ D then a (projectBase ⟨x,h⟩) else 0

theorem onCover_apply (a : Base D → E d) (x : Cover D) :
    onCover a x.val = a (projectBase x) := by simp [onCover,x.property]

structure ActionCoordinates (P : CotangentAtlas m d X I) (D : Set (E d)) where
  opened : IsOpen D
  phase : Base D → X
  injective : Function.Injective phase
  continuous : Continuous (P.project ∘ phase)
  canonical : ∀ i (x : Cover D), P.project (phase (projectBase x)) ∈ (P.chart i).e.source →
    CanonicalAt (onCover ((P.chart i).e ∘ P.project ∘ phase))
      (onCover (P.momentum i ∘ phase)) x.val

namespace ActionCoordinates
variable (A : ActionCoordinates P D) [Fintype J] (R : Rack P J)

def q (i : I) := onCover ((P.chart i).e ∘ P.project ∘ A.phase)
def p (i : I) := onCover (P.momentum i ∘ A.phase)

def base (x : Base D) := P.project (A.phase x)

theorem position (i : I) (x : Cover D) :
    A.q i x.val = (P.chart i).e (A.base (projectBase x)) :=
  onCover_apply _ x

theorem momentum (i : I) (x : Cover D) :
    A.p i x.val = P.momentum i (A.phase (projectBase x)) :=
  onCover_apply _ x

theorem periodic (i : I) (k : Label d) (x : Cover D) :
    A.q i (shift k x).val = A.q i x.val ∧ A.p i (shift k x).val = A.p i x.val := by
  rw [A.position,A.position,A.momentum,A.momentum,projectBase_shift]
  exact ⟨rfl,rfl⟩

def window (i : J) : Set (Base D) := {y | (R.pair.test i).val (A.base y) ≠ 0}

theorem domain (i : J) : IsOpen (A.window R i) :=
  isOpen_ne_fun ((R.pair.smooth i).continuous.comp A.continuous) continuous_const

theorem covers (y : Base D) : ∃ i, y ∈ A.window R i := by
  by_contra! h
  have he : ∀ i, (R.pair.test i).val (A.base y) = 0 := fun i => not_not.mp (h i)
  have hz := R.pair.sum (A.base y)
  simp [he] at hz

theorem near {i : J} {x : Cover D} (h : projectBase x ∈ A.window R i) :
    ∀ᶠ y in 𝓝 x.val, ∃ hy : y ∈ univ ×ˢ D, projectBase ⟨y,hy⟩ ∈ A.window R i := by
  have he := (isOpen_univ.prod A.opened).isOpenMap_subtype_val _
    ((A.domain R i).preimage projectBase_continuous)
  filter_upwards [he.eventually_mem (show x.val ∈ _ from ⟨x,h,rfl⟩)] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z.property,hz⟩

theorem stays {i : J} {x : Base D} (h : x ∈ A.window R i) : A.base x ∈ R.cover.U i :=
  (R.test i).member h

theorem represents {i : J} {x : Cover D} (h : projectBase x ∈ A.window R i) :
    P.physical (R.cover.label i) (A.q (R.cover.label i) x.val,A.p (R.cover.label i) x.val) =
      A.phase (projectBase x) := by
  rw [A.position,A.momentum]
  exact P.inverse _ _ (R.member (A.stays R h))

end ActionCoordinates
end BerryTabor.Canonical.Unity
