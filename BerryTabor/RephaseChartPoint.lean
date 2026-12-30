module

public import BerryTabor.RephaseNativeInverse

@[expose] public section


/-!
# A smooth physical action-angle chart at an arbitrary point

The inverse function theorem applies to the pair of position and
momentum maps with no restriction on the rank of the position alone.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)}
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    (A : ActionCoordinates P D)

theorem action_chart (h : P.Smooth b) {p : X} (hp : p ∈ range A.phase) :
    ∃ e : OpenPartialHomeomorph (E d × E d) X, p ∈ e.target ∧
      ContMDiffOn 𝓘(ℝ,E d × E d) 𝓘(ℝ,Space b) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,Space b) 𝓘(ℝ,E d × E d) ∞ e.symm e.target ∧
      ∀ z ∈ e.source, A.action (e z) = coord d z.2 := by
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨x,rfl⟩ := projectBase_surjective u
  obtain ⟨i,hi⟩ := P.cover (A.base (projectBase x))
  obtain ⟨e,he,hx,hs⟩ := A.inverse_pair hi
  let f := e.trans (h.chart i).symm
  have he' : (f : E d × E d → X) = P.physical i ∘ A.pair i := by
    change P.physical i ∘ e = _
    rw [he]
  have hpx : f x.val = A.phase (projectBase x) := by
    rw [he',Function.comp_apply,A.physical_phase hi]
  have hf : ∀ᶠ z in 𝓝 x.val, z ∈ f.source ∧
      ContMDiffAt 𝓘(ℝ,E d × E d) 𝓘(ℝ,Space b) ∞ f z ∧
      ContMDiffAt 𝓘(ℝ,Space b) 𝓘(ℝ,E d × E d) ∞ f.symm (f z) ∧
      A.action (f z) = coord d z.2 := by
    have hc := canonical_near hi
    have ht : ContinuousAt (A.pair i) x.val :=
      hc.self_of_nhds.1.continuousAt.prodMk_nhds hc.self_of_nhds.2.1.continuousAt
    filter_upwards [e.open_source.eventually_mem hx,hc,physical_near hi,ht.eventually hs]
      with z hz hu hv hw
    obtain ⟨hm,hm'⟩ := hv
    let y : Cover D := ⟨z,hm⟩
    have hr : A.pair i z ∈ P.product i := by
      rw [← A.read_phase i y]
      exact P.read_maps i hm'
    have hpair : ContDiffAt ℝ ∞ (A.pair i) z := hu.1.prodMk hu.2.1
    have hez : f z = A.phase (projectBase y) := by
      rw [he',Function.comp_apply,A.physical_phase (x := y) hm']
    refine ⟨⟨hz,show e z ∈ P.product i from he.symm ▸ hr⟩,?_,?_,?_⟩
    · rw [he']
      exact ((h.back i).contMDiffAt ((P.product_open i).mem_nhds hr)).comp _
        hpair.contMDiffAt
    · rw [hez]
      have hv : ContDiffAt ℝ ∞ e.symm (P.read i (A.phase (projectBase y))) := by
        rw [A.read_phase]
        exact hw
      exact hv.contMDiffAt.comp _ ((h.forward i).contMDiffAt ((h.domain_open i).mem_nhds hm'))
    rw [hez,action_phase]
    rfl
  obtain ⟨U,hU,ho,hxU⟩ := _root_.mem_nhds_iff.mp hf
  let g := f.restrOpen U ho
  have hg (z : E d × E d) (hz : z ∈ g.source) := hU hz.2
  refine ⟨g,?_,fun z hz => (hg z hz).2.1.contMDiffWithinAt,?_,fun z hz => (hg z hz).2.2.2⟩
  · rw [← hpx]
    exact g.map_source ⟨(hU hxU).1,hxU⟩
  intro z hz
  have hez := (hg _ (g.map_target hz)).2.2.1
  change ContMDiffAt _ _ _ g.symm (g (g.symm z)) at hez
  rw [g.right_inv hz] at hez
  exact hez.contMDiffWithinAt

end BerryTabor.Canonical.Unity.ActionCoordinates
