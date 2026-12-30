module

public import BerryTabor.LiouvilleFoliation
public import BerryTabor.MatchingAmbientLaw

@[expose] public section


/-! # Intrinsic smooth Hamiltonians, smooth plots and the topology of the probe -/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Liouville
variable [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    (A : Liouville μ W ι b d)
open Parametrization (family covers)

theorem open_chart (i : ℕ) : IsOpenMap (A.foliation.atlas.chart i) :=
  (family b X i).isOpenMap

theorem smooth_iff (f : X → ℝ) :
    ContMDiff 𝓘(ℝ,Space b) 𝓘(ℝ,ℝ) ∞ f ↔
      ∀ i, ContDiff ℝ ∞ (f ∘ A.foliation.atlas.chart i) := by
  constructor
  · intro h i
    exact contMDiff_iff_contDiff.mp (h.comp (family b X i).smooth)
  intro h x
  obtain ⟨i,hi⟩ := covers b X x
  let e := family b X i
  have hc : ContMDiffAt 𝓘(ℝ,Space b) 𝓘(ℝ,Point b) ∞ e.inv x :=
    e.inverse.contMDiffAt (e.opened.mem_nhds hi)
  have hf : ContDiff ℝ ∞ (f ∘ e.map) := h i
  apply ((hf.contMDiff _).comp x hc).congr_of_eventuallyEq
  filter_upwards [e.opened.mem_nhds hi] with y hy
  exact congrArg f (e.right y hy).symm


theorem fields (f : X → ℝ) :
    (∃ h : A.foliation.atlas.Field, h.val = f) ↔
      ContMDiff 𝓘(ℝ,Space b) 𝓘(ℝ,ℝ) ∞ f ∧
        ∀ j x y, x ∈ A.U j → y ∈ A.U j → A.π j x = A.π j y → f x = f y := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨(A.smooth_iff _).mpr h.smooth,fun j x y hx hy he =>
      h.invariant (show A.leaf x y from .inr ⟨j,hx,hy,he⟩)⟩
  rintro ⟨hf,he⟩
  refine ⟨⟨f,(A.smooth_iff _).mp hf,?_⟩,rfl⟩
  rintro x y (rfl | ⟨j,hx,hy,h⟩)
  · rfl
  · exact he j x y hx hy h

theorem smooth_plot {r : ℕ} {σ : Point r → X}
    (hσ : ContMDiff 𝓘(ℝ,Point r) 𝓘(ℝ,Space b) ∞ σ) :
    A.foliation.atlas.SmoothPlot σ := by
  apply A.foliation.atlas.smoothPlot_of_local
  intro x
  obtain ⟨i,hi⟩ := covers b X (σ x)
  let e := family b X i
  exact ⟨i,e.inv ∘ σ,σ ⁻¹' e.image,e.opened.preimage hσ.continuous,hi,
    contMDiffOn_iff_contDiffOn.mp (e.inverse.comp hσ.contMDiffOn (Subset.refl _)),
    fun y hy => (e.right (σ y) hy).symm⟩

end Liouville
end BerryTabor
