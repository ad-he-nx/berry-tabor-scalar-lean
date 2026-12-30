module

public import BerryTabor.ScalarVariation

@[expose] public section


/-!
# Compact-open smooth topology on invariant variations

Take all smooth Euclidean plots into phase space. On the pullbacks take
all derivatives, each with the compact-open topology. Varying a family
continuously in this topology is equivalent to joint continuity of
every derivative along every plot.
-/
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

namespace Variation
variable {T}

abbrev Plot (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X]
    (r : ℕ) :=
  {σ : Rare.Box.Point r → X // ContMDiff 𝓘(ℝ,Rare.Box.Point r) 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ σ}

def traces (v : T.Variation) (r : ℕ) (σ : Plot n X r) : Batch.FunctionSpace r :=
  ⟨v.val ∘ σ.val,contMDiff_iff_contDiff.mp (v.mem.1.1.comp σ.property)⟩

theorem traces_injective : Function.Injective (traces (T := T)) := by
  intro u v he
  apply ext
  funext x
  let c : Plot n X 1 := ⟨fun _ => x,contMDiff_const⟩
  exact congrArg (fun w => (w 1 c).val 0) he

instance : TopologicalSpace T.Variation := TopologicalSpace.induced traces inferInstance
instance : T2Space T.Variation := (IsEmbedding.induced (traces_injective (T := T))).t2Space
instance : MeasurableSpace T.Variation := borel _
instance : BorelSpace T.Variation := ⟨rfl⟩

theorem family {r : ℕ} (σ : Plot n X r) :
    Cube.Family (fun v : T.Variation => v.val ∘ σ.val) :=
  (show Cube.Family (fun u : Batch.FunctionSpace r => u.val) from
    ⟨fun u => u.smooth,Cube.variation_joint r⟩).reparam
      ((continuous_apply σ).comp ((continuous_apply r).comp
        (show Continuous (traces (T := T)) from continuous_induced_dom)))

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → T.Variation} :
    Continuous f ↔ ∀ (r : ℕ) (σ : Plot n X r),
      Cube.Family (fun z => (f z).val ∘ σ.val) := by
  refine ⟨fun hf _ σ => (family σ).reparam hf,fun hu => ?_⟩
  apply continuous_induced_rng.2
  apply continuous_pi
  intro r
  apply continuous_pi
  intro σ
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hu r σ).joint k

end Variation
end BerryTabor.Canonical.Unity.TorusCover
