module

public import BerryTabor.CanonicalPairTransform
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


/-! # A smooth half-density near the centre of a canonical patch -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} (W : Window F)

namespace Window
def di (u : Input m) := W.chart.e (joinPair (u,u))

theorem di_smooth : ContDiff ℝ ∞ W.di := by
  unfold di
  rw [W.chart.eqn]
  have hs : ContDiff ℝ ∞ (Fiber.total (averageAngle F.S)) :=
    contDiff_fst.prodMk W.chart.smooth
  apply hs.comp
  unfold joinPair
  fun_prop

theorem di_near : ∀ᶠ u in 𝓝 (focus q p t r), W.di u ∈ W.chart.D := by
  apply W.di_smooth.continuous.continuousAt.eventually
  apply W.chart.opened.eventually_mem
  have hh := mem_of_mem_nhds W.near
  obtain ⟨x,hx,he⟩ := W.common (show (focus q p t r,focus q p t r) ∈ W.U ×ˢ W.U from ⟨hh,hh⟩)
  unfold di
  rwa [← he,W.chart.e.right_inv (W.chart.target hx)]

theorem positive {u : Actions m} (hu : u ∈ W.chart.D) : 0 < W.chart.density u := by
  rcases u with ⟨p,x⟩
  rw [Fiber.Chart.density,W.chart.transverse_eq hu]
  exact abs_pos.mpr (W.chart.det_ne_zero hu)

theorem half_density :
    ∃ b : Input m → ℝ, ContDiff ℝ ∞ b ∧
      ∀ᶠ u in 𝓝 (focus q p t r), W.chart.density (W.di u) * (b u)^2 = 1 := by
  have hs : ∀ᶠ u in 𝓝 (focus q p t r), ContDiffAt ℝ ∞
      (fun x => (Real.sqrt (W.chart.density (W.di x)))⁻¹) u := by
    filter_upwards [W.di_near] with u hu
    have hp := W.positive hu
    exact (((W.chart.smooth_density hu).comp u W.di_smooth.contDiffAt).sqrt hp.ne').inv
      (Real.sqrt_pos.mpr hp).ne'
  obtain ⟨b,hb,he⟩ := smooth_extension hs
  refine ⟨b,hb,?_⟩
  filter_upwards [W.di_near,he] with u hu heu
  have hp := W.positive hu
  rw [heu,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']

end Window
end BerryTabor.Canonical
