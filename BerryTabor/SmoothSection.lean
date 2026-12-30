module

public import BerryTabor.SmoothCover
public import Mathlib.Geometry.Manifold.Submersion

@[expose] public section


/-! # A smooth local section through each point of a submersion -/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions
open Rare.Box (Point)
open Manifold
open scoped ContDiff Manifold

variable {b d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    {p : X → Point d} {x : X}

theorem local_section (h : IsSubmersionAt 𝓘(ℝ,Space b) 𝓘(ℝ,Point d) ∞ p x) :
    ∃ (g : Point d → X) (s : Set (Point d)), IsOpen s ∧ p x ∈ s ∧ g (p x) = x ∧
      ContMDiffOn 𝓘(ℝ,Point d) 𝓘(ℝ,Space b) ∞ g s ∧ LeftInvOn p g s := by
  let c := h.domChart
  let a := h.codChart
  let e := h.equiv
  have he : EqOn (a ∘ p ∘ c.symm) (Prod.fst ∘ e) c.target := by
    intro z hz
    have hz' : z ∈ (h.domChart.extend 𝓘(ℝ,Space b)).target := by simpa [c] using hz
    exact h.writtenInCharts hz'
  have hc : x ∈ c.source := h.mem_domChart_source
  have ha : p x ∈ a.source := h.mem_codChart_source
  have hf : a (p x) = (e (c x)).1 := by
    simpa only [Function.comp_apply,c.left_inv hc] using he (c.map_source hc)
  let f : Point d → Space b := fun y => e.symm (y,(e (c x)).2)
  have hd : ContDiff ℝ ∞ f :=
    e.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hx : f (a (p x)) = c x := by simp [f,hf]
  have had := contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hcd := contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
  have hg : ContMDiffOn 𝓘(ℝ,Point d) 𝓘(ℝ,Space b) ∞ (f ∘ a) a.source :=
    hd.contMDiff.comp_contMDiffOn had

  refine ⟨c.symm ∘ f ∘ a,a.source ∩ (f ∘ a) ⁻¹' c.target,
    hg.continuousOn.isOpen_inter_preimage a.open_source c.open_target,
    ⟨ha,by simpa only [mem_preimage,Function.comp_apply,hx] using c.map_source hc⟩,
    by simp only [Function.comp_apply,hx,c.left_inv hc],
    hcd.comp (hg.mono inter_subset_left) inter_subset_right,?_⟩
  rintro y ⟨hy,hz⟩
  apply a.injOn (h.source_subset_preimage_source (c.map_target hz)) hy
  change a (p (c.symm (f (a y)))) = _
  have ht := he (show f (a y) ∈ c.target from hz)
  simp only [Function.comp_apply] at ht
  rw [ht]
  simp [f]

end BerryTabor
