module

public import BerryTabor.UnityOverlap
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section


/-!
# The half-density Jacobian is forced by the measure

Equality on all Borel subsets of a chart overlap determines the densities
almost everywhere. Smoothness upgrades this to an equality at every point.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}

namespace VolumeChart
variable (A B : VolumeChart m d)


theorem moved_eq (x : E d) :
    A.moved B x = ENNReal.ofReal (|(fderiv ℝ (A.into B) x).det| * B.w (A.into B x)^2) := by
  rw [moved,B.dens_eq,ENNReal.ofReal_mul (abs_nonneg _)]

theorem dens_continuous : ContinuousOn A.dens A.e.target := by
  rw [show A.dens = (fun x => ENNReal.ofReal (A.w x ^ 2)) from funext A.dens_eq]
  exact ENNReal.continuous_ofReal.comp_continuousOn
    ((show ContinuousOn A.w A.e.target from
      fun x hx => (A.regular x hx).continuousAt.continuousWithinAt).pow 2)

theorem moved_continuous : ContinuousOn (A.moved B) (A.into B).source := by
  intro x hx
  rw [show A.moved B = (fun y => ENNReal.ofReal (|(fderiv ℝ (A.into B) y).det| * B.w (A.into B y)^2)) from funext (A.moved_eq B)]
  have hw : ContinuousAt (fun y => B.w (A.into B y)) x :=
    (B.regular _ ((A.into B).map_source hx).1).continuousAt.comp
      (A.into_smooth B hx).continuousAt
  have hd : ContinuousAt (fun y => (fderiv ℝ (A.into B) y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((A.into_smooth B hx).continuousAt_fderiv (by simp))
  exact (ENNReal.continuous_ofReal.continuousAt.comp
    (hd.abs.mul (hw.pow 2))).continuousWithinAt

theorem overlap : EqOn A.dens (A.moved B) (A.into B).source := by
  have ha := A.dens_continuous.mono (show (A.into B).source ⊆ A.e.target from fun _ h => h.1)
  have hb := A.moved_continuous B
  have hs := (A.into B).open_source
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hs ha hb
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (ha.aemeasurable hs.measurableSet) (hb.aemeasurable hs.measurableSet) ?_
  intro s h _
  rw [Measure.restrict_restrict h]
  exact A.overlap_integral B (h.inter hs.measurableSet) inter_subset_right

theorem jacobian {x : E d} (hx : x ∈ (A.into B).source) :
    A.w x / B.w (A.into B x) = Real.sqrt |(fderiv ℝ (A.into B) x).det| := by
  have he := congrArg ENNReal.toReal (A.overlap B hx)
  rw [A.dens_eq,A.moved_eq,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (sq_nonneg _))] at he
  have hp := B.positive _ ((A.into B).map_source hx).1
  have hq := A.positive _ hx.1
  have ht := div_pos hq hp
  have hu : (A.w x / B.w (A.into B x)) ^ 2 = |(fderiv ℝ (A.into B) x).det| := by
    rw [div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero 2 hp.ne')]
  rw [← hu,Real.sqrt_sq ht.le]

end VolumeChart
end BerryTabor.Canonical.Unity
