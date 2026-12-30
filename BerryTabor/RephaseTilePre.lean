module

public import BerryTabor.RephaseTileCoordinate

@[expose] public section


/-! # Pulling the unwrapped torus vector back to a compact cell -/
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


def period : HalfDensityMap (volume : Measure (Angle d)) (volume : Measure (E d)) where
  domain := cell T.o
  image := univ
  image_measurable := MeasurableSet.univ
  fromChart := torus
  amplitude := (cell T.o).indicator 1
  measurable := measurable_one.indicator (cell_measurable _)
  vanish := fun _ h => indicator_of_notMem h _
  change := by
    have he : (fun x => (ampSquare ((cell T.o).indicator 1) x : ℝ≥0∞)) =
        (cell T.o).indicator 1 := by
      funext x
      by_cases h : x ∈ cell T.o
      · simp [indicator_of_mem h,ampSquare]; rfl
      · simp [indicator_of_notMem h,ampSquare]; rfl
    rw [he,withDensity_indicator (cell_measurable _),withDensity_one,Measure.restrict_univ]
    exact cell_preserving _

def cut : SquareCut (E d) := ⟨T.ρ.val,T.ρ.smooth.continuous.measurable,T.bound⟩

def pre : Vec d →L[ℂ] PhysicalSpace d := (T.cut.op volume).comp T.period.pull

theorem pre_ae {u : Vec d} {z : Angle d → ℂ} (hu : u =ᵐ[volume] z) :
    ∀ᵐ x ∂volume, T.pre u x = (T.ρ.val x : ℂ) * z (torus x) := by
  filter_upwards [T.period.pull_apply u,T.period.ae_local hu,T.cut.op_apply (T.period.pull u)]
    with x h₁ h₂ h₃
  rw [pre,ContinuousLinearMap.comp_apply,h₃,h₁]
  change (T.ρ.val x : ℂ) * _ = _
  by_cases hx : T.ρ.val x = 0
  · simp [hx]
  have hc : x ∈ cell T.o := interior_subset (T.small (T.inner (subset_closure hx)))
  have hp : T.period.amplitude x = 1 := indicator_of_mem hc _
  rw [h₂ (by rw [hp]; exact one_ne_zero),hp,Complex.ofReal_one,one_mul]
  rfl

variable [BorelSpace M]
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

def insert (_h : P.Smooth b) (_hv : P.PhaseVolume μ) : Vec d →L[ℂ] Lp ℂ 2 m :=
  (P.raw T.i).insert.comp T.pre


end Tile
end BerryTabor.Canonical.Unity

