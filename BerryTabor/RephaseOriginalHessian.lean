module

public import BerryTabor.RephaseFinite

@[expose] public section


/-! # Hessian nondegeneracy in every original unnormalized action chart -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Calibration Maslov Maslov.Geometry Probe.Jets
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {ι : Type*}

namespace ActionCoordinates
variable {D : Set (E d)} (A : ActionCoordinates P D) (u : Base D)

theorem translated_action {y : X} (hy : y ∈ (A.normalizedBall u).U) :
    A.action y = (A.normalizedBall u).A.action y + coord d (A.translation u) := by
  obtain ⟨w,-,rfl⟩ := hy
  rw [action_phase]
  change A.action (A.phase (movedBase (A.recenter u) w)) = _
  rw [action_phase]
  exact map_add (coord d) _ _

theorem hessian_translate (g : Rare.Box.Point d → ℝ) (x v : Rare.Box.Point d) :
    hessian (fun z => g (z+v)) x = hessian g (x+v) := by
  ext i j
  have he : part j (fun z => g (z+v)) = fun z => part j g (z+v) := by
    funext y
    simp only [part,fderiv_comp_add_right]
  simp only [hessian,Matrix.of_apply,he]
  change fderiv ℝ (fun z => part j g (z+v)) x _ = _
  rw [fderiv_comp_add_right]
  rfl

end ActionCoordinates

namespace TorusCover
variable [MeasurableSpace X] {μ : Measure X} {W : Set X} (T : TorusCover μ W P ι)
    [TopologicalSpace X] [ChartedSpace (Space (d+d)) X]
    [IsManifold 𝓘(ℝ,Space (d+d)) ∞ X] [BorelSpace X]
    (h : P.Smooth (d+d)) (hv : P.PhaseVolume μ) [CompactSpace M]

theorem regular_original {f : X → ℝ} (hf : (T.liouville h hv).Regular f) :
    ∀ᵐ x ∂μ.restrict W, ∀ i, x ∈ range (T.A i).phase →
      ∀ g : Rare.Box.Point d → ℝ, f =ᶠ[𝓝 x] g ∘ (T.A i).action →
        (hessian g ((T.A i).action x)).det ≠ 0 := by
  filter_upwards [hf] with x hx
  rintro i ⟨u,rfl⟩ g hg
  let j : T.Index := ⟨i,u⟩
  let v := coord d ((T.A i).translation u)
  have hu : (T.A i).phase u ∈ (T.liouville h hv).U j := (T.A i).centered u
  have h₀ : f =ᶠ[𝓝 ((T.A i).phase u)] (fun z => g (z+v)) ∘ (T.liouville h hv).π j := by
    filter_upwards [hg,((T.liouville h hv).opened j).eventually_mem hu] with y hy hm
    exact hy.trans (congrArg g ((T.A i).translated_action u hm))
  have hr := hx j hu _ h₀
  rw [ActionCoordinates.hessian_translate] at hr
  rw [(T.A i).translated_action u ((T.A i).centered u)]
  exact hr

end TorusCover
end BerryTabor.Canonical.Unity
