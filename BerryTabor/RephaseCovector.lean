module

public import BerryTabor.RephaseIntrinsicSmooth

@[expose] public section


/-! # The coordinate cocycle for covectors -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff ENNReal NNReal
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}

namespace VolumeChart
open scoped RealInnerProductSpace
variable (A B C : VolumeChart m d) {u : M}

def transform (u : M) (ξ : E d) := covector (A.into B) (A.e u) ξ

theorem transform_id (ha : u ∈ A.e.source) (ξ : E d) :
    A.transform A u ξ = ξ := by
  have he : (A.into A : E d → E d) =ᶠ[𝓝 (A.e u)] id := by
    filter_upwards [A.e.open_target.eventually_mem (A.e.map_source ha)] with x hx
    exact A.e.right_inv hx
  apply ext_inner_right ℝ
  intro v
  rw [transform,covector_apply,he.fderiv_eq (𝕜 := ℝ),fderiv_id]
  rfl

theorem transform_chain (ha : u ∈ A.e.source) (hb : u ∈ B.e.source)
    (hc : u ∈ C.e.source) (ξ : E d) :
    A.transform B u (B.transform C u ξ) = A.transform C u ξ := by
  have he : (B.into C : E d → E d) ∘ (A.into B : E d → E d) =ᶠ[𝓝 (A.e u)] A.into C := by
    filter_upwards [(A.into B).open_source.eventually_mem (A.mem_into B ha hb)] with x hx
    change C.e (B.e.symm (B.e (A.e.symm x))) = C.e (A.e.symm x)
    rw [B.e.left_inv (show A.e.symm x ∈ B.e.source from hx.2)]
  have hs : A.into B (A.e u) ∈ (B.into C).source := by
    rw [A.into_from B ha]
    exact B.mem_into C hb hc
  have hd := fderiv_comp (A.e u)
    ((B.into_smooth C hs).differentiableAt (by simp))
    ((A.into_smooth B (A.mem_into B ha hb)).differentiableAt (by simp))
  rw [he.fderiv_eq (𝕜 := ℝ),A.into_from B ha] at hd
  apply ext_inner_right ℝ
  intro v
  simp only [transform,covector_apply,hd,ContinuousLinearMap.comp_apply]

end VolumeChart

end BerryTabor.Canonical.Unity
