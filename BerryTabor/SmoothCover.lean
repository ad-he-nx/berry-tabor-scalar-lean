module

public import BerryTabor.IntegralActions
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section


/-! # Countable covers by smooth Euclidean parametrizations

Starting with a second-countable manifold without boundary, the global
parametrizations used by the probability argument are obtained by shrinking
ordinary charts and reparametrizing their target balls.
-/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace Metric IntegralActions
open Rare.Box (Point)
open scoped ContDiff Manifold

variable (b : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Space b) X]

structure Parametrization where
  map : Point b → X
  inv : X → Point b
  image : Set X
  opened : IsOpen image
  maps : ∀ x, map x ∈ image
  right : ∀ x ∈ image, map (inv x) = x
  left : ∀ x, inv (map x) = x
  smooth : ContMDiff 𝓘(ℝ,Point b) 𝓘(ℝ,Space b) ∞ map
  inverse : ContMDiffOn 𝓘(ℝ,Space b) 𝓘(ℝ,Point b) ∞ inv image

namespace Parametrization
variable {b X} (e : Parametrization b X)

theorem isOpenMap : IsOpenMap e.map := by
  intro s hs
  have he : e.map '' s = e.image ∩ e.inv ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.maps y,by simpa only [mem_preimage,e.left] using hy⟩
    · exact fun ⟨hx,hy⟩ => ⟨e.inv x,hy,e.right x hx⟩
  rw [he]
  exact e.inverse.continuousOn.isOpen_inter_preimage e.opened hs

variable (b) [IsManifold 𝓘(ℝ,Space b) ∞ X]

theorem through (x : X) : ∃ e : Parametrization b X, x ∈ e.image := by
  let c := chartAt (Space b) x
  have hx : x ∈ c.source := mem_chart_source (Space b) x
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp c.open_target (c x) (c.map_source hx)
  let a := OpenPartialHomeomorph.univBall (c x) r
  have ha (u : Space b) : u ∈ a.source := by rw [OpenPartialHomeomorph.univBall_source]; trivial
  have ht : a.target = ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hm (u : Space b) : a u ∈ c.target := hs (ht ▸ a.map_source (ha u))
  have hd : ContDiff ℝ ∞ a := OpenPartialHomeomorph.contDiff_univBall
  have hd' : ContDiffOn ℝ ∞ a.symm (ball (c x) r) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hc : ContMDiffOn 𝓘(ℝ,Space b) 𝓘(ℝ,Space b) ∞ c c.source := contMDiffOn_chart
  have hc' : ContMDiffOn 𝓘(ℝ,Space b) 𝓘(ℝ,Space b) ∞ c.symm c.target := contMDiffOn_chart_symm

  refine ⟨{
    map := c.symm ∘ a ∘ (coord b).symm
    inv := coord b ∘ a.symm ∘ c
    image := c.source ∩ c ⁻¹' ball (c x) r
    opened := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
    maps := ?_
    right := ?_
    left := ?_
    smooth := ?_
    inverse := ?_
  }, hx,mem_ball_self hr⟩
  · intro y
    refine ⟨c.map_target (hm _),?_⟩
    simp only [mem_preimage,Function.comp_apply,c.right_inv (hm _),← ht]
    exact a.map_source (ha _)
  · rintro y ⟨hy,hz⟩
    have hu : c y ∈ a.target := ht.symm ▸ hz
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      a.right_inv hu,c.left_inv hy]
  · intro y
    simp only [Function.comp_apply,c.right_inv (hm _),a.left_inv (ha _),
      ContinuousLinearEquiv.apply_symm_apply]
  · exact hc'.comp_contMDiff (hd.contMDiff.comp (coord b).symm.contDiff.contMDiff) (fun _ => hm _)
  · exact (coord b).contDiff.contMDiff.comp_contMDiffOn
      (hd'.contMDiffOn.comp (hc.mono inter_subset_left) inter_subset_right)

variable (X) [SecondCountableTopology X] [Nonempty X]

theorem cover : ∃ e : ℕ → Parametrization b X, ∀ x : X, ∃ i, x ∈ (e i).image := by
  choose e he using through b (X := X)
  obtain ⟨i,hi⟩ := (HereditarilyLindelofSpace.isLindelof (univ : Set X)).indexed_countable_subcover
    (fun x => (e x).image) (fun x => (e x).opened) (fun x _ => mem_iUnion.mpr ⟨x,he x⟩)
  exact ⟨e ∘ i,fun x => mem_iUnion.mp (hi (mem_univ x))⟩

end Parametrization
end BerryTabor
