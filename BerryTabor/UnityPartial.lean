module

public import BerryTabor.UnityDensity

@[expose] public section


/-!
# Invertibility of the extended coordinate change near the closed support

No global invertibility of a transition outside its chart is required.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

namespace Rack
variable {P : CotangentAtlas m d X I} [Fintype J] (R : Rack P J)


namespace Extension
variable {R} {i j : J} (F : R.Extension i j)

theorem at_point {u : M} (h : u ∈ R.cover.U i ∩ R.cover.U j) :
    F.f ((R.chart i).e u) = (R.chart j).e u :=
  (F.agrees u h).eq_of_nhds.trans
    ((R.chart i).into_from (R.chart j) (R.member h.1))

def original : OpenPartialHomeomorph (E d) (E d) :=
  (R.transition i j).restr {x | F.f x = R.transition i j x}

theorem eqOn : EqOn F.f F.original F.original.source :=
  fun x hx => (show x ∈ {y | F.f y = R.transition i j y} from interior_subset hx.2)

def localEquiv : OpenPartialHomeomorph (E d) (E d) where
  toFun := F.f
  invFun := F.original.symm
  source := F.original.source
  target := F.original.target
  map_source' := by
    intro x hx
    rw [F.eqOn hx]
    exact F.original.map_source hx
  map_target' := fun _ hy => F.original.map_target hy
  left_inv' := by
    intro x hx
    rw [F.eqOn hx]
    exact F.original.left_inv hx
  right_inv' := by
    intro y hy
    rw [F.eqOn (F.original.map_target hy)]
    exact F.original.right_inv hy
  continuousOn_toFun := F.smooth.continuous.continuousOn
  continuousOn_invFun := F.original.symm.continuousOn
  open_source := F.original.open_source
  open_target := F.original.open_target

theorem mem_source {u : M} (h : u ∈ R.cover.U i ∩ R.cover.U j) :
    (R.chart i).e u ∈ F.localEquiv.source :=
  ⟨(R.chart i).mem_into (R.chart j) (R.member h.1) (R.member h.2),
    mem_interior_iff_mem_nhds.mpr (F.agrees u h)⟩

theorem back {y : E d} (hy : y ∈ F.localEquiv.target) :
    ContDiffAt ℝ ∞ F.localEquiv.symm y :=
  (R.chart i).into_back (R.chart j) hy.1

theorem along [CompactSpace M] [BorelSpace M] (C : R.Cut i) (D : R.Cut j) :
    tsupport (C.weight D) ⊆ F.localEquiv.source := by
  intro x hx
  obtain ⟨ht,hu⟩ := C.position D hx
  simpa only [(R.chart i).e.right_inv ht] using F.mem_source hu

end Extension
end Rack
end BerryTabor.Canonical.Unity
