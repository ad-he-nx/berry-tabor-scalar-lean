module

public import BerryTabor.LiouvilleSmooth

@[expose] public section


/-! # Hessian nondegeneracy for every local expression in the original actions -/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Liouville
open Probe.Jets

/-- This predicate quantifies over all local representatives in all the
given action charts, whether or not a chart was selected in the subcover. -/
def Regular (A : Liouville μ W ι b d) (f : X → ℝ) : Prop :=
  ∀ᵐ x ∂μ.restrict W, ∀ j, x ∈ A.U j →
    ∀ g : Point d → ℝ, f =ᶠ[𝓝 x] g ∘ A.π j → (hessian g (A.π j x)).det ≠ 0

end Liouville

namespace Liouville
variable [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    {n : ℕ} (A : Liouville μ W ι b (n+2))
open Parametrization (family covers)

open Probe.Jets

theorem representative {j : ι} {x : X} (hx : x ∈ A.U j) (u : A.foliation.atlas.fixed)
    {g : Point (n+2) → ℝ} (he : A.foliation.atlas.energy u =ᶠ[𝓝 x] g ∘ A.π j) :
    g =ᶠ[𝓝 (A.π j x)] A.foliation.chartAction u (j,x) := by
  obtain ⟨s,D,ho,hD,hs,hc,hr⟩ := local_section (A.submersion j x hx)
  have ht : x ∈ A.tube (j,x) := ⟨hx,(A.localSlice (j,x)).center hx⟩
  have hn := ho.mem_nhds hD
  have h : Tendsto s (𝓝 (A.π j x)) (𝓝 x) := by
    have ht' := (hc.continuousOn.continuousAt hn).tendsto
    rwa [hs] at ht'

  filter_upwards [hn,he.comp_tendsto h,h ((A.tube_open (j,x)).mem_nhds ht)] with y hy hey hty
  have he' : A.foliation.atlas.energy u (s y) = g (A.π j (s y)) := hey
  have hr' : A.foliation.π (j,x) (s y) = y := hr hy
  rw [hr hy] at he'
  exact he'.symm.trans ((A.foliation.chartAction_eq u (j,x) (s y) hty).symm.trans
    (congrArg (A.foliation.chartAction u (j,x)) hr'))

theorem regular {u : A.foliation.atlas.fixed} (hu : A.foliation.Nondegenerate u) :
    A.Regular (A.foliation.atlas.energy u) := by
  filter_upwards [hu] with x hx
  intro j hj g he
  have h := A.representative hj u he
  have hh : hessian g (A.π j x) = hessian (A.foliation.chartAction u (j,x)) (A.π j x) := by
    ext a b
    exact (part_eq a (part_eq b h)).eq_of_nhds
  rw [hh]
  exact hx (j,x) ⟨hj,(A.localSlice (j,x)).center hj⟩

end Liouville
end BerryTabor
