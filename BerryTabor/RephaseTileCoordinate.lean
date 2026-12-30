module

public import BerryTabor.RephaseTileVolume

@[expose] public section


/-! # Local Fourier charts from physical cotangent charts -/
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


variable [BorelSpace M]
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

def coordinate : Coordinate m P.project μ d where
  domain := T.domain
  image := T.image
  image_measurable := T.open_image.measurableSet
  fromChart := T.fromChart
  amplitude := T.amplitude
  measurable := T.amp_measurable
  vanish := fun _ h => indicator_of_notMem h _
  change := T.density
  open_domain := T.open_domain
  open_image := T.open_image
  toChart := T.toChart
  chart_measurable := torus_continuous.measurable.comp (P.chart T.i).measurable
  chart_continuous := torus_continuous.comp_continuousOn
    ((P.chart T.i).e.continuousOn.mono inter_subset_left)
  maps := T.maps
  inverse := T.inverse
  right := T.right
  from_continuous := T.from_continuous
  from_maps := T.from_maps
  smooth := T.smooth
  phase := T.phase
  momentum := T.mom
  momentum_measurable := T.mom_measurable h
  base_eq := T.base_eq
  mom_eq := T.mom_eq
  phase_change := T.phase_change h hv
  cover := T.covers

theorem amplitude_continuous :
    ContinuousOn (T.coordinate h hv).amplitude (T.coordinate h hv).domain :=
  T.amp_continuous

theorem output (v : Lp ℂ 2 m) {χ : E d → ℂ}
    (hχ : ∀ᵐ x ∂volume, x ∈ T.V → (P.chart T.i).forward.pull v x = χ x) :
    ∀ᵐ t ∂volume, t ∈ (T.coordinate h hv).domain →
      (T.coordinate h hv).pull v t = χ (rep T.o t) := by
  have he : ∀ᵐ x ∂volume, x ∈ T.V → ((P.chart T.i).w x : ℂ) * v ((P.chart T.i).e.symm x) = χ x := by
    filter_upwards [hχ,(P.chart T.i).forward.pull_apply v] with x hx he
    exact fun hm => he.symm.trans (hx hm)
  filter_upwards [(rep_preserving T.o).quasiMeasurePreserving.tendsto_ae.eventually
    (ae_restrict_of_ae he),(T.coordinate h hv).pull_apply v] with t ht he
  intro hm
  rw [he]
  change (T.amplitude t : ℂ) * v (T.fromChart t) = _
  rw [T.amp_eq hm]
  exact ht (T.rep_mem_iff.mpr hm)


end Tile
end BerryTabor.Canonical.Unity

