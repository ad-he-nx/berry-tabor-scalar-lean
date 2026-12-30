module

public import BerryTabor.UnitySources
public import BerryTabor.MatchingLocalFourierCover

@[expose] public section


/-!
# Half-density maps from ordinary volume charts

A volume chart records the square root of the local density of a measure.
Coordinates outside the chart are arbitrary measurable extensions. We use
the same measure identity to construct both directions on L².
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] [BorelSpace M] {m : Measure M}


structure VolumeChart (m : Measure M) (d : ℕ) [ChartedSpace (E d) M] where
  e : OpenPartialHomeomorph M (E d)
  measurable : Measurable e
  inverse_measurable : Measurable e.symm
  smooth : ∀ u ∈ e.source, ContMDiffAt 𝓘(ℝ,E d) 𝓘(ℝ,E d) ∞ e u
  back : ∀ x ∈ e.target, ContMDiffAt 𝓘(ℝ,E d) 𝓘(ℝ,E d) ∞ e.symm x
  w : E d → ℝ
  regular : ∀ x ∈ e.target, ContDiffAt ℝ ∞ w x
  positive : ∀ x ∈ e.target, 0 < w x
  outside : ∀ x ∉ e.target, w x = 0
  b_measurable : Measurable w
  density : (m.restrict e.source).map e =
    volume.withDensity fun x => (ampSquare w x : ℝ≥0∞)

namespace VolumeChart
variable (A : VolumeChart m d)

def forward : HalfDensityMap m (volume : Measure (E d)) where
  domain := A.e.target
  image := A.e.source
  image_measurable := A.e.open_source.measurableSet
  fromChart := A.e.symm
  amplitude := A.w
  measurable := A.b_measurable
  vanish := A.outside
  change := by
    refine ⟨A.inverse_measurable, ?_⟩
    rw [← A.density, Measure.map_map A.inverse_measurable A.measurable]
    refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
    filter_upwards [ae_restrict_mem A.e.open_source.measurableSet] with x hx
    exact A.e.left_inv hx

def wInv : M → ℝ := A.e.source.indicator (fun u => (A.w (A.e u))⁻¹)

theorem inv_measurable : Measurable A.wInv :=
  (A.b_measurable.comp A.measurable).inv.indicator A.e.open_source.measurableSet

omit [BorelSpace M] in
theorem inv_mem {u : M} (h : u ∈ A.e.source) : A.wInv u = (A.w (A.e u))⁻¹ :=
  indicator_of_mem h _

def reciprocal (x : E d) : ℝ≥0∞ := (ampSquare (fun t => (A.w t)⁻¹) x : ℝ≥0∞)

theorem inv_change :
    (m.withDensity fun x => (ampSquare A.wInv x : ℝ≥0∞)).map A.e =
      (volume : Measure (E d)).restrict A.e.target := by
  have he : (fun x => (ampSquare A.wInv x : ℝ≥0∞)) =
      A.e.source.indicator (A.reciprocal ∘ A.e) := by
    funext x
    by_cases h : x ∈ A.e.source
    · rw [indicator_of_mem h]; simp only [Function.comp_apply,reciprocal,ampSquare,A.inv_mem h]
    rw [indicator_of_notMem h]
    simp [wInv,ampSquare,h]
    rfl
  have hr : Measurable A.reciprocal :=
    ((measurable_coe_nnreal_real_iff (f := ampSquare (fun t => (A.w t)⁻¹))).mp
      (A.b_measurable.inv.pow_const (2 : ℕ))).coe_nnreal_ennreal
  have hc : (fun t => (ampSquare A.w t : ℝ≥0∞)) * A.reciprocal = A.e.target.indicator 1 := by
    ext x
    simp only [Pi.mul_apply, reciprocal, ← ENNReal.coe_mul]
    by_cases h : x ∈ A.e.target
    · rw [indicator_of_mem h,Pi.one_apply,← ENNReal.coe_one,ENNReal.coe_inj]
      apply NNReal.eq
      change A.w x ^ 2 * (A.w x)⁻¹ ^ 2 = 1
      rw [← mul_pow,mul_inv_cancel₀ (A.positive x h).ne',one_pow]
    rw [indicator_of_notMem h]
    simp [ampSquare,A.outside x h]
    apply NNReal.eq
    exact zero_mul _
  rw [he,withDensity_indicator A.e.open_source.measurableSet]
  ext s hs
  rw [Measure.map_apply A.measurable hs,withDensity_apply _ (A.measurable hs)]
  change (∫⁻ x in A.e ⁻¹' s, A.reciprocal (A.e x) ∂m.restrict A.e.source) = _
  have hw : Measurable (fun t => (ampSquare A.w t : ℝ≥0∞)) :=
    A.forward.measurable_sq.coe_nnreal_ennreal
  rw [← setLIntegral_map hs hr A.measurable,A.density,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hw hr hs]
  change (∫⁻ x in s, ((fun t => (ampSquare A.w t : ℝ≥0∞)) * A.reciprocal) x) = _
  rw [hc,← withDensity_apply _ hs,withDensity_indicator A.e.open_target.measurableSet,
    withDensity_one]

def inverse : HalfDensityMap (volume : Measure (E d)) m where
  domain := A.e.source
  image := A.e.target
  image_measurable := A.e.open_target.measurableSet
  fromChart := A.e
  amplitude := A.wInv
  measurable := A.inv_measurable
  vanish := fun _ hx => indicator_of_notMem hx _
  change := ⟨A.measurable,A.inv_change⟩

end VolumeChart
end BerryTabor.Canonical.Unity
