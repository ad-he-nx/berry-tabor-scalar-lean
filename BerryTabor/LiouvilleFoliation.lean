module

public import BerryTabor.LiouvilleTubes

@[expose] public section


/-! # The foliation and its transition law derived from submersions -/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Liouville
variable [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    (A : Liouville μ W ι b d)

open Parametrization (family covers)

variable [T2Space X] [BorelSpace X]

def foliation : Foliation μ W (ι × X) b d where
  chart i := (family b X i).map
  cover x := by
    obtain ⟨i,hi⟩ := covers b X x
    exact ⟨i,_,(family b X i).right x hi⟩
  rel := A.leaf
  refl _ := .inl rfl
  U := A.tube
  O j := (A.localSlice j).D
  π j := A.π j.1
  measurableSet j := (A.tube_open j).measurableSet
  full := A.tubes ▸ A.full
  measurable j := A.measurable j.1
  projection := A.volume_tube
  opened j := (A.localSlice j).opened
  phase_open i j := (A.tube_open j).preimage (family b X i).smooth.continuous
  inside j := inter_subset_left.trans (A.inside _)
  saturated j _ _ h := A.saturated j h
  invariant j _ _ h hx := (A.along h j.1).2 hx.1
  coords i j := contMDiffOn_iff_contDiffOn.mp ((A.smooth j.1).comp
    (family b X i).smooth.contMDiffOn fun _ hx => hx.1)
  closed i j _ hc hs := (A.proper_tube j hc hs).isClosed.preimage
    (family b X i).smooth.continuous
  maps _ _ hx := hx.2
  index j := (A.localSlice j).i
  anchor j := (A.localSlice j).a
  smooth j := (A.localSlice j).smooth
  section_mem j x hx := ⟨(A.localSlice j).maps hx,by
    rw [mem_preimage,(A.localSlice j).right hx]; exact hx⟩
  right_inv j := (A.localSlice j).right
  fiber j x hx := .inr ⟨j.1,hx.1,(A.localSlice j).maps hx.2,((A.localSlice j).right hx.2).symm⟩

theorem affine (h : A.Affine) : A.foliation.Affine := by
  intro j k x hj hk
  let s := A.foliation.chart (A.foliation.index j) ∘ A.foliation.anchor j
  let t := A.foliation.π j x
  have ht := A.foliation.maps j hj
  have he : A.leaf x (s t) := A.foliation.fiber j x hj
  have hj' := (A.saturated j he).mp hj
  have hk' := (A.saturated k he).mp hk
  obtain ⟨L,v,hv⟩ := h j.1 k.1 (s t) hj'.1 hk'.1
  refine ⟨L,v,?_⟩
  have hn := (A.foliation.opened j).mem_nhds ht
  have hs : ContinuousAt s t := (family b X (A.localSlice j).i).smooth.continuous.continuousAt.comp
    ((A.foliation.smooth j).continuousOn.continuousAt hn)
  filter_upwards [hn,hv.comp_tendsto hs] with y hy hey
  exact hey.trans (congrArg (Probe.Jets.change L v) (A.foliation.right_inv j hy))

end Liouville
end BerryTabor
