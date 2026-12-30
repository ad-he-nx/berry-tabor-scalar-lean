module

public import BerryTabor.ScalarMain

@[expose] public section


/-! # The action representative is an actual smooth function on every original chart -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    (T : TorusCover μ W P ι)
open Rare.Box (Point)

open Calibration Maslov Maslov.Geometry

abbrev Domain (i : ι) := coord (n+2) '' T.D i

open Classical in
def profile (f : X → ℝ) (i : ι) (I : Rare.Box.Point (n+2)) : ℝ :=
  if hi : (coord (n+2)).symm I ∈ T.D i then
    f ((T.A i).phase ⟨(0,(coord (n+2)).symm I),mem_univ _,hi⟩)
  else 0

variable {T} {f : X → ℝ}

theorem profile_eq (hf : T.SmoothInvariant f) {i : ι} {x : X} (hx : x ∈ range (T.A i).phase) :
    f x = T.profile f i ((T.A i).action x) := by
  obtain ⟨u,rfl⟩ := hx
  rw [(T.A i).action_phase,profile,dite_eq_left (by simp only [ContinuousLinearEquiv.symm_apply_apply]; exact u.property.2)]
  exact hf.2 _ _ (.inr ⟨i,u,_,rfl,rfl,(ContinuousLinearEquiv.symm_apply_apply _ _).symm⟩)

theorem profile_germ (h : P.Smooth ((n+2)+(n+2))) (hf : T.SmoothInvariant f)
    {i : ι} {x : X} (hx : x ∈ range (T.A i).phase) :
    f =ᶠ[𝓝 x] T.profile f i ∘ (T.A i).action :=
  ((T.A i).range_open h).eventually_mem hx |>.mono fun _ hy => profile_eq hf hy

theorem profile_smooth (h : P.Smooth ((n+2)+(n+2))) (hf : T.SmoothInvariant f) (i : ι) :
    ContDiffOn ℝ ∞ (T.profile f i) (T.Domain i) := by
  rintro _ ⟨J,hJ,rfl⟩
  let d := n+2
  let u : Base (T.D i) := ⟨(0,J),mem_univ _,hJ⟩
  let x := (T.A i).phase u
  have hx : x ∈ range (T.A i).phase := ⟨u,rfl⟩
  obtain ⟨e,he,hf',-,hm⟩ := (T.A i).action_chart h hx
  let σ (z : Rare.Box.Point d) := ((e.symm x).1,(coord d).symm z)
  have hc : ContDiff ℝ ∞ σ := contDiff_const.prodMk (coord d).symm.contDiff
  have hu : σ (coord d J) = e.symm x := by
    refine Prod.ext rfl ((ContinuousLinearEquiv.symm_apply_apply _ _).trans ?_)
    apply (coord d).injective
    rw [← hm _ (e.map_target he),e.right_inv he]
    exact ((T.A i).action_phase u).symm
  have hs : σ (coord d J) ∈ e.source := hu.symm ▸ e.map_target he
  have ho := hf'.contMDiffAt (e.open_source.mem_nhds hs)
  have ha := contMDiffAt_iff_contDiffAt.mp ((hf.1 _).comp _ ho)
  apply ContDiffAt.contDiffWithinAt
  apply (ha.comp (coord d J) hc.contDiffAt).congr_of_eventuallyEq
  have ht := (e.continuousAt hs).comp hc.continuous.continuousAt
  have hr : (e ∘ σ) (coord d J) ∈ range (T.A i).phase := by
    rw [Function.comp_apply,hu,e.right_inv he]; exact hx
  filter_upwards [hc.continuous.continuousAt.eventually (e.open_source.eventually_mem hs),
    ht.eventually (((T.A i).range_open h).eventually_mem hr)] with z hz hz'
  have hg := profile_eq hf hz'
  rw [Function.comp_apply,hm _ hz] at hg
  have hz'' : coord (n+2) (σ z).2 = z := (coord d).apply_symm_apply z
  rw [hz''] at hg
  exact hg.symm

end BerryTabor.Canonical.Unity.TorusCover
