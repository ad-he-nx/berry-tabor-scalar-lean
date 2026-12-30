module

public import BerryTabor.RephaseLeaves

@[expose] public section


/-!
# Smooth cotangent coordinates and the phase volume

In a configuration chart, phase points have the usual position and
momentum coordinates. Smoothness and Lebesgue volume in these charts
are stated independently of the action maps.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.CotangentAtlas
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    (P : CotangentAtlas m d X I) {D : Set (E d)}

def domain (i : I) := P.project ⁻¹' (P.chart i).e.source

def product (i : I) := (P.chart i).e.target ×ˢ (univ : Set (E d))

def read (i : I) (x : X) := ((P.chart i).e (P.project x),P.momentum i x)

theorem product_open (i : I) : IsOpen (P.product i) := (P.chart i).e.open_target.prod isOpen_univ

theorem read_maps (i : I) : MapsTo (P.read i) (P.domain i) (P.product i) :=
  fun _ h => ⟨(P.chart i).e.map_source h,mem_univ _⟩

theorem physical_maps (i : I) : MapsTo (P.physical i) (P.product i) (P.domain i) := by
  rintro ⟨q,p⟩ h
  change P.project (P.physical i (q,p)) ∈ (P.chart i).e.source
  rw [P.base _ _ h.1]
  exact (P.chart i).e.map_target h.1

theorem read_back (i : I) : LeftInvOn (P.physical i) (P.read i) (P.domain i) :=
  fun _ h => P.inverse _ _ h

theorem physical_back (i : I) : LeftInvOn (P.read i) (P.physical i) (P.product i) := by
  rintro ⟨q,p⟩ h
  rw [read,P.base _ _ h.1,P.mom _ _ h.1,(P.chart i).e.right_inv h.1]

section
variable [MeasurableSpace X]

def PhaseVolume (μ : Measure X) : Prop :=
  ∀ i, ∀ U ⊆ P.domain i, MeasurableSet U → μ U = volume (P.read i '' U)

end
variable [TopologicalSpace X] [ChartedSpace (Space b) X]

structure Smooth (P : CotangentAtlas m d X I) (b : ℕ) [ChartedSpace (Space b) X] : Prop where
  continuous : Continuous P.project
  forward : ∀ i, ContMDiffOn 𝓘(ℝ,Space b) 𝓘(ℝ,E d × E d) ∞ (P.read i) (P.domain i)
  back : ∀ i, ContMDiffOn 𝓘(ℝ,E d × E d) 𝓘(ℝ,Space b) ∞ (P.physical i) (P.product i)

namespace Smooth
variable {P} (h : P.Smooth b)

include h in
theorem domain_open (i : I) : IsOpen (P.domain i) :=
  (P.chart i).e.open_source.preimage h.continuous

def chart (i : I) : OpenPartialHomeomorph X (E d × E d) where
  toFun := P.read i
  invFun := P.physical i
  source := P.domain i
  target := P.product i
  map_source' := P.read_maps i
  map_target' := P.physical_maps i
  left_inv' := P.read_back i
  right_inv' := P.physical_back i
  open_source := h.domain_open i
  open_target := P.product_open i
  continuousOn_toFun := (h.forward i).continuousOn
  continuousOn_invFun := (h.back i).continuousOn

end Smooth
end BerryTabor.Canonical.Unity.CotangentAtlas
