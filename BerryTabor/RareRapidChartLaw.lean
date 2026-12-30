module

public import BerryTabor.RareRapidCharts
public import BerryTabor.RareRapidScalarLaw

@[expose] public section


/-!
# Scalar atlas law from smooth trace and chart comparison estimates

A fixed prescription for the lower Weyl coefficients is the only input
concerning the local symbols. The proof constructs a self-adjoint
quantization, computes all of its normal form corrections and transfers
the point process to the given physical spectrum. The chart comparison
is made against the explicit untransformed quantization.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.ActionAtlas
open Probe Selection Toroidal
open IntegralActions (Space)

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (S : ℝ → SpectralBand)

/-- Only the flat shifts and the physical comparison maps need be
provided. Every chart operator in this hypothesis is constructed. -/
def ChartEgorov : Prop :=
  ∀ (hp : V.Projects A.O (A.action u)) (hr : A.regular u)
    (B : Selection V A.O (A.action u)), 0 < B.m →
      ∃ θ : ℝ → Fin B.m → Space (n+2),
        Symbol.Egorov ((B.compactCharts p (A.smooth u) θ).model
          (A.smooth u) hp (A.nonzero u hr)) S

theorem rapid_of_charts (ht : Nonempty (TraceLaw V (n+2) S)) (h : A.ChartEgorov p u V S) :
    A.RapidInput (RapidModes.physicalRecipe p) u V S := by
  refine ⟨ht,fun hp hr B hm => ?_⟩
  obtain ⟨θ,hθ⟩ := h hp hr B hm
  exact ⟨_,B.compactCharts p (A.smooth u) θ,hθ⟩

variable [TopologicalSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    [IsTopologicalAddGroup E] [CompleteSpace E] [IsIsometricVAdd E E]
    (hc : ∀ u, Continuous (shift u))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : Set X}
    (P : ActionPartition μ W A.O) (energy : H → X → ℝ)
    (he : ∀ u j, ∀ x ∈ P.U j, energy u x = A.action u j (P.π j x))

include hc he

/-- One transverse set works for all positive-volume windows and all
spectral readouts meeting the trace and Egorov assumptions. The point
process uses true phase volume, including the offset below the window. -/
theorem chart_scalar : Prevalent shift (fun u => A.regular u ∧
    ∀ a b (V : PhaseWindow μ (energy u) a b), energy u ⁻¹' Icc a b ⊆ W →
      ∃ hν : V.band.ν ≪ volume, ∀ S,
        Nonempty (TraceLaw V.band (n+2) S) → A.ChartEgorov p u V.band S →
          ∀ Y : ℝ → Spectrum, (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r,
            (S h).read.multiplicity r = (Y h).multiplicity r) →
          Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
            (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.rapid_scalar (RapidModes.physicalRecipe p) hc P energy he
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro a b V hw
  obtain ⟨hν,h⟩ := (hp u hu).2 a b V hw
  exact ⟨hν,fun S ht hego => h S (A.rapid_of_charts p u V.band S ht hego)⟩

end BerryTabor.ActionAtlas
