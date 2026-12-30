module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section


/-! # The inverse function theorem with smoothness on neighborhoods -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


variable [CompleteSpace V]

theorem near_equiv {f : V → V} {x₀ : V} {T : V ≃L[ℝ] V} (hs : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x)
    (hd : HasFDerivAt f T.toContinuousLinearMap x₀) :
    ∃ e : OpenPartialHomeomorph V V, (e : V → V) = f ∧ x₀ ∈ e.source ∧
      ∀ᶠ y in 𝓝 (f x₀), ContDiffAt ℝ ∞ e.symm y := by
  have hc := hs.self_of_nhds
  let e := hc.toOpenPartialHomeomorph f hd (by simp)
  have he : (e : V → V) = f := rfl
  have hx : x₀ ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hy : f x₀ ∈ e.target := e.map_source hx
  have hi : (fderiv ℝ f x₀).IsInvertible := by
    rw [hd.fderiv]
    exact ⟨_,rfl⟩
  have hn := (hc.fderiv_right (m := 1) (by simp)).continuousAt.tendsto.eventually hi.eventually_nhds
  have ht : Tendsto e.symm (𝓝 (f x₀)) (𝓝 x₀) := by
    have hh := (e.continuousAt_symm hy).tendsto
    have h : e.symm (f x₀) = x₀ := by
      simpa only [he] using e.left_inv hx
    rwa [h] at hh
  refine ⟨e,he,hx,?_⟩
  filter_upwards [e.open_target.mem_nhds hy,ht.eventually hs,ht.eventually hn] with y hy hcy hdy
  obtain ⟨L,hL⟩ := hdy
  apply e.contDiffAt_symm hy (f₀' := L)
  · change HasFDerivAt f _ _
    rw [hL]
    exact (hcy.differentiableAt (by simp)).hasFDerivAt
  · exact hcy

end BerryTabor.Canonical
