module

public import BerryTabor.ProductHamiltonian
public import BerryTabor.WeylOrigin

@[expose] public section


/-! # The scalar point process assertion, independent of coordinates -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {H : X → ℝ} {a c : ℝ} {Q : ℝ → Y →ₗ.[ℂ] Y}

/-- For each compact band in the perturbation region with positive
volume, count eigenvalues with actual eigenspace dimensions. Retain all
of them even when the origin is sampled from a smaller interval.
Taking the endpoints of F(J) gives the full-band assertion. -/
def Prediction (μ : Measure X) (W : Set X) (H : X → ℝ)
    (Q : ℝ → Y →ₗ.[ℂ] Y) (d : ℕ) :=
  ∀ a c : ℝ, a ≤ c → H ⁻¹' Icc a c ⊆ W → 0 < μ (H ⁻¹' Icc a c) →
    let F := phaseSublevel μ H
    F a < F c ∧
    (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) ∧
    ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) →
      ∀ v w (hvw : v < w), F a ≤ v → w ≤ F c →
        Tendsto (fun h => weylOrigin F hvw (Z h) d h)
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)


theorem prediction_of_law
    (hw : ∀ a c, a ≤ c → 0 < μ (H ⁻¹' Icc a c) → PhaseWindow μ H a c)
    (hν : ∀ a c (V : PhaseWindow μ H a c), H ⁻¹' Icc a c ⊆ W → V.band.ν ≪ volume)
    (hr : ∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
      ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h))
    (hl : AllOrigins μ H W Q d) : Prediction μ W H Q d := by
  intro a c hac hs hp
  have V := hw a c hac hp
  refine ⟨V.sublevel_lt (hν a c V hs),hr a c,?_⟩
  intro Z hz v w hvw hv hw'
  simp only [weylOrigin_eq]
  exact hl a c V hs v w hvw hv hw' Z hz

end BerryTabor
