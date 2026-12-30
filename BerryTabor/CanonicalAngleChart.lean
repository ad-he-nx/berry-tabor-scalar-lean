module

public import BerryTabor.CanonicalAngle
public import BerryTabor.FiberIntegrate

@[expose] public section


/-! # Local invertibility of the averaged angle on the action diagonal -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

open Fiber

theorem angle_injective (hs : ContDiff ℝ ∞ S)
    (hg : ∀ᶠ u in 𝓝 y, GeneratedAt q p t z S u) :
    Function.Injective (fderiv ℝ (total (averageAngle S)) (marker y)) := by
  let T := fderiv ℝ (averageAngle S) (marker y)
  let Z := fderiv ℝ z y
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := marker y)).prodMk
    (((angle_smooth hs).differentiable (by simp)) (marker y)).hasFDerivAt
  rw [show fderiv ℝ (total (averageAngle S)) (marker y) = _ from hh.fderiv]
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨p₀,v⟩ hv
  have hp : p₀ = 0 := congrArg Prod.fst hv
  subst p₀
  have hm := hg.self_of_nhds.1.2.2.2 (v,0)
  have he : T (0,v) = 0 := congrArg Prod.snd hv
  have hm' := congrArg Prod.snd hm
  have hz : Z (v,0) = 0 :=
    Prod.ext ((angle_derivative hs hg v).symm.trans he) hm'
  dsimp only [Z] at hz
  rw [hz,map_zero] at hm
  exact Prod.ext rfl (congrArg Prod.fst hm.symm)


theorem angle_chart (hs : ContDiff ℝ ∞ S)
    (hg : ∀ᶠ u in 𝓝 y, GeneratedAt q p t z S u) :
    ∃ c : Fiber.Chart (averageAngle S), marker y ∈ c.domain :=
  chart_exists (angle_smooth hs) _ (angle_injective hs hg)

end BerryTabor.Canonical
