module

public import BerryTabor.MatchingProfile
public import BerryTabor.RareBox

@[expose] public section


/-!
# Projection of a smooth level on a unit cube

The distribution of a uniformly sampled action has a bounded density whenever
one coordinate derivative is positive on the cube. This uses the sup norm on
the actual action coordinates.
-/

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

open MeasureTheory Set Matching
open scoped ENNReal

variable {d : ℕ}

def profile (H : Point d → ℝ) : Profile :=
  projectionProfile ((volume.restrict (core 0 1)).map H)

theorem profile_projects {H : Point d → ℝ} (hf : ContDiff ℝ 1 H) (i : Fin d)
    (hp : ∀ x ∈ core 0 1, 0 < fderiv ℝ H x (Pi.single i 1)) :
    (volume.restrict (core 0 1)).map H =
      volume.withDensity fun x => ENNReal.ofReal ((profile H).r x) := by
  obtain ⟨K,hK,hs⟩ := convex_projection_bound volume
    (ContinuousLinearEquiv.refl ℝ (Point d)) hf (R := core 0 1)
    isCompact_Icc (convex_Icc _ _) i (fun x hx => by simpa using (hp x hx).ne')
  apply projectionProfile_eq hK
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.map_apply hf.continuous.measurable ht,
    Measure.restrict_apply (hf.continuous.measurable ht), Measure.smul_apply, smul_eq_mul]
  exact hs t ht

end BerryTabor.Rare.Box.UnitGrid
