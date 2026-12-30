module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section


/-! # The inverse function theorem with smoothness on neighborhoods -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


variable [CompleteSpace V]

theorem near_identity {f : V → V} (hs : ∀ᶠ x in 𝓝 (0 : V), ContDiffAt ℝ ∞ f x)
    (hz : f 0 = 0)
    (hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0) :
    ∃ e : OpenPartialHomeomorph V V, (e : V → V) = f ∧ (0 : V) ∈ e.source ∧
      ∀ᶠ y in 𝓝 (0 : V), ContDiffAt ℝ ∞ e.symm y := by
  have hc := hs.self_of_nhds
  let e := hc.toOpenPartialHomeomorph f hd (by simp)
  have he : (e : V → V) = f := rfl
  have hx : (0 : V) ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hy : (0 : V) ∈ e.target := hz ▸ (show f 0 ∈ e.target from e.map_source hx)
  have hi : (fderiv ℝ f 0).IsInvertible := by
    rw [hd.fderiv]
    exact ⟨_,rfl⟩
  have hn := (hc.fderiv_right (m := 1) (by simp)).continuousAt.tendsto.eventually hi.eventually_nhds
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    have hh := (e.continuousAt_symm hy).tendsto
    have h : e.symm 0 = 0 := by
      simpa only [he,hz] using e.left_inv hx
    rwa [h] at hh
  refine ⟨e,he,hx,?_⟩
  filter_upwards [e.open_target.mem_nhds hy,ht.eventually hs,ht.eventually hn] with y hy hcy hdy
  obtain ⟨L,hL⟩ := hdy
  apply e.contDiffAt_symm hy (f₀' := L)
  · change HasFDerivAt f _ _
    rw [hL]
    exact (hcy.differentiableAt (by simp)).hasFDerivAt
  · exact hcy

end BerryTabor.Morse
