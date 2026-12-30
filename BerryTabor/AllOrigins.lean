module

public import BerryTabor.RestrictedLaw
public import BerryTabor.ConcentrationHarmonicLaw

@[expose] public section


/-! # The subinterval clause with the original band retained -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open scoped ENNReal Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b c e u v : ℝ} {Y : ℝ → Spectrum} {d : ℕ}


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] 
  {Q : ℝ → G →ₗ.[ℂ] G} {W : Set X}

/-- Positive length in unfolded coordinates, allowing endpoints and any fixed fraction. -/
def AllOrigins (μ : Measure X) (H : X → ℝ) (W : Set X)
    (Q : ℝ → G →ₗ.[ℂ] G) (d : ℕ) :=
  ∀ a b, PhaseWindow μ H a b → H ⁻¹' Icc a b ⊆ W →
    ∀ u v (hu : u < v), phaseSublevel μ H a ≤ u → v ≤ phaseSublevel μ H b →
      ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a b) (Y h)) →
      Tendsto (fun r => intervalLaw (phaseSublevel μ H) hu (Y r) (r^d))
        (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem all_origins (hd : 0 < d)
    (h : ∀ a b (V : PhaseWindow μ H a b), H ⁻¹' Icc a b ⊆ W →
      ∃ hν : V.band.ν ≪ volume, ∀ Z : ℝ → Spectrum,
        (∀ᶠ r : ℝ in 𝓝[>] 0, Enumerates (Q r) (Icc a b) (Z r)) →
        Tendsto (fun r => V.absoluteLaw hν (Z r) (r^d)) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    AllOrigins μ H W Q d := by
  intro a b V hw u v huv hu hv Y hY
  obtain ⟨hν,_⟩ := h a b V hw
  refine V.restricted hν hd huv hu hv hY ?_

  intro c e L hs
  obtain ⟨hl,ht⟩ := h c e L ((preimage_mono hs).trans hw)
  exact ⟨hl,ht⟩

namespace Toroidal.RapidModes

open Probe
open Rare.Box (Point)

variable {f : Point d → ℝ} {U : Set (Point d)} {A : BoundedLower d}

theorem BoundedPhysicalLimit.origins (hl : BoundedPhysicalLimit A U f)
    (hd : 0 < d) (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (θ : Offset d) :
    AllOrigins volume f U (A.physical f θ) d := by
  apply all_origins hd
  intro a b V hw
  obtain ⟨hν,hs⟩ := hl hf a b V hw
  exact ⟨hν,(hs θ).1.2.2.2⟩

theorem BoundedPhysicalLimit.origins_tail (hl : BoundedPhysicalLimit A U f)
    (hd : 0 < d) (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (θ : Offset d)
    {R : ℝ → Operator d} (hs : ∀ h, IsSelfAdjoint (R h))
    (hr : Tendsto (fun h => ‖R h‖/h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    AllOrigins volume f U (fun h => transport (torusUnitary d) (A.withTail f θ R h)) d := by
  apply all_origins hd
  intro a b V hw
  obtain ⟨hν,ht⟩ := hl hf a b V hw
  exact ⟨hν,((ht θ).2 R hs hr).2.2.2⟩

end Toroidal.RapidModes
end BerryTabor
