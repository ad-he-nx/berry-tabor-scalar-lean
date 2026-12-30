module

public import BerryTabor.RephaseTile

@[expose] public section


/-! # The angular representative is smooth on the chosen open cell -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


theorem measurable_rep (o : Rare.Box.Point d) : Measurable (rep o) :=
  (coord d).symm.continuous.measurable.comp
    (measurable_subtype_coe.comp (measurableEquivPiIoc o).measurable)

theorem rep_continuous : ContinuousOn (rep T.o) T.domain := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  obtain ⟨x,hx,rfl⟩ := ht
  have ho : IsOpenMap (torus (d := d)) :=
    (project_open d).comp (coord d).toHomeomorph.isOpenMap
  have he : rep T.o ∘ torus =ᶠ[𝓝 x] id :=
    (T.inner_open.eventually_mem hx).mono fun _ hz => rep_torus (T.cell_inside hz)
  have hc : ContinuousAt (rep T.o ∘ torus) x :=
    continuousAt_id.congr_of_eventuallyEq he
  unfold ContinuousAt Tendsto
  rw [← ho.map_nhds_eq torus_continuous.continuousAt,Filter.map_map]
  exact hc

theorem rep_smooth {x : Rare.Box.Point d} (hx : Angular.project x ∈ T.domain) :
    ContDiffAt ℝ ∞ (rep T.o ∘ Angular.project) x := by
  let v := rep T.o (Angular.project x)
  let g (z : Rare.Box.Point d) := (coord d).symm z - (coord d).symm x + v
  have hg : ContDiff ℝ ∞ g := ((coord d).symm.contDiff.sub contDiff_const).add contDiff_const
  have hv : g x ∈ T.V := by simpa [g,v] using T.rep_mem_iff.mpr hx
  apply hg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hg.continuous.continuousAt.eventually (T.inner_open.eventually_mem hv)] with y hy
  have he : torus (g y) = Angular.project y := by
    have ht (w z : E d) : torus (w+z) = torus w + torus z := by
      rw [torus,map_add,project_add]; rfl
    have hs (w) : torus ((coord d).symm w) = Angular.project w := by
      rw [torus,ContinuousLinearEquiv.apply_symm_apply]
    rw [show g y = (coord d).symm y - (coord d).symm x + v from rfl,ht,show torus v = Angular.project x from torus_rep _ _,
      ← hs x,← ht,sub_add_cancel,hs]
  exact (congrArg (rep T.o) he.symm).trans (rep_torus (T.cell_inside hy))

theorem from_continuous : ContinuousOn T.fromChart T.domain :=
  (P.chart T.i).e.continuousOn_symm.comp T.rep_continuous
    (fun _ ht => T.target (T.rep_mem_iff.mpr ht))

theorem smooth : ContMDiffOn 𝓘(ℝ,Rare.Box.Point d) 𝓘(ℝ,E d) ∞
    (T.fromChart ∘ Angular.project) (Angular.project ⁻¹' T.domain) := by
  intro x hx
  exact (((P.chart T.i).back _ (T.target (T.rep_mem_iff.mpr hx))).comp x
    (T.rep_smooth hx).contMDiffAt).contMDiffWithinAt

end Tile
end BerryTabor.Canonical.Unity

