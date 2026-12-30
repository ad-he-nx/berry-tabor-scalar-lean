module

public import BerryTabor.ScalarAsymptoticBounds

@[expose] public section


/-! # A norm estimate on smooth tests gives the physical joint quantization law -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {C : Coefficients P k N} {f : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

namespace Coefficients
variable [BorelSpace M]

theorem AsymptoticQuantization.joint (hq : C.AsymptoticQuantization f q) :
    C.JointQuantization f q := by
  refine ⟨hq.self,fun W => ?_⟩
  obtain ⟨a,b,r,ha,ht⟩ := hq.chart W.i
  have ha' : C.ExpansionAt W.i f a b r := ha
  have hb := ExpansionAt.bounds (W := W) ha'
  refine ⟨ExpansionAt.growth (W := W) ha',outputSymbol W.outerCut a,r,?_,hb,?_⟩
  · have hn : ∀ x ∈ tsupport W.ρ.val, W.outerCut.val =ᶠ[𝓝 x] 1 :=
      (Plane.cut_exists W.ρ.compact W.opened W.inner).choose_spec.2
    obtain ⟨B,hB,he⟩ := ht W.ρ W.outerCut (W.outer_supported.trans W.outer) hn
    obtain ⟨j,D,hD,hu⟩ := ExpansionAt.tail (W := W) ha' hq.order
    have hh : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
    refine ⟨_,j,D+B,W.outerCut.compact,add_nonneg hD hB,?_⟩
    filter_upwards [he,hu,hb.smooth.filter_mono hh,self_mem_nhdsWithin]
      with h h₁ h₂ h₃ (hp : 0 < h)
    obtain ⟨R,hR,hR'⟩ := h₁.localEquation (by positivity) h₃
    refine ⟨R,⟨h₂.continuous,h₂.foot,fun x ξ => (h₂.major x ξ).trans ?_⟩,
      hR.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (by positivity)),hR'⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)) (by positivity)
  exact .of_forall fun h x hx ξ => by
    have hh : W.outerCut.val x = 0 := by_contra fun he =>
      hx (W.outer_supported (subset_tsupport W.outerCut.val he))
    simp [outputSymbol,hh]

end Coefficients
end BerryTabor.Canonical.Unity
