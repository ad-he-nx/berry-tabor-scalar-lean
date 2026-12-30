module

public import BerryTabor.ScalarHomeomorphism

@[expose] public section


/-! # The whole ambient space of smooth invariant Hamiltonians -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    (T : TorusCover μ W P ι)
open Rare.Box (Point)

structure Hamiltonian where
  val : X → ℝ
  invariant : T.SmoothInvariant val

namespace Hamiltonian
variable {T}

def traces (f : T.Hamiltonian) (r : ℕ) (σ : Variation.Plot n X r) : Batch.FunctionSpace r :=
  ⟨f.val ∘ σ.val,contMDiff_iff_contDiff.mp (f.invariant.1.comp σ.property)⟩

@[ext] theorem ext {f g : T.Hamiltonian} (he : f.val = g.val) : f = g := by
  cases f; cases g; congr

theorem traces_injective : Function.Injective (traces (T := T)) := by
  intro u v he
  apply ext
  funext x
  let c : Variation.Plot n X 1 := ⟨fun _ => x,contMDiff_const⟩
  exact congrArg (fun w => (w 1 c).val 0) he

instance : TopologicalSpace T.Hamiltonian := TopologicalSpace.induced traces inferInstance
instance : T2Space T.Hamiltonian := (IsEmbedding.induced (traces_injective (T := T))).t2Space
instance : MeasurableSpace T.Hamiltonian := borel _
instance : BorelSpace T.Hamiltonian := ⟨rfl⟩

def vary (f : T.Hamiltonian) (v : T.Variation) : T.Hamiltonian :=
  ⟨f.val + v.val,v.add_invariant f.invariant⟩

theorem family {r : ℕ} (σ : Variation.Plot n X r) :
    Cube.Family (fun v : T.Hamiltonian => v.val ∘ σ.val) :=
  (show Cube.Family (fun u : Batch.FunctionSpace r => u.val) from
    ⟨fun u => u.smooth,Cube.variation_joint r⟩).reparam
      ((continuous_apply σ).comp ((continuous_apply r).comp
        (show Continuous (traces (T := T)) from continuous_induced_dom)))

theorem continuous_vary (f : T.Hamiltonian) : Continuous f.vary := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro r
  apply continuous_pi
  intro σ
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((Cube.Family.constant (f.traces r σ).smooth).add (Variation.family (T := T) σ)).joint k

end Hamiltonian
end BerryTabor.Canonical.Unity.TorusCover
