module

public import BerryTabor.PacketAtlas
public import BerryTabor.ConcentrationManifoldLaw

@[expose] public section


/-! # Phase-space localization and fixed action cutoffs suffice -/
open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.ActionAtlas
open Probe Selection Toroidal Symbol
open IntegralActions (Space lattice)

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (S : ℝ → SpectralBand)

variable [TopologicalSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    [IsTopologicalAddGroup E] [CompleteSpace E] [IsIsometricVAdd E E]
    (hc : ∀ u, Continuous (shift u))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : Set X}
    (P : ActionPartition μ W A.O) (energy : H → X → ℝ)
    (he : ∀ u j, ∀ x ∈ P.U j, energy u x = A.action u j (P.π j x))

include hc he

theorem packet_scalar : Prevalent shift (fun u => A.regular u ∧
    ∀ a b (V : PhaseWindow μ (energy u) a b), energy u ⁻¹' Icc a b ⊆ W →
      ∃ hν : V.band.ν ≪ volume, ∀ S,
        LocalizedBand μ (energy u) a b (n+2) S → A.LocalComparison p u V.band S →
          ∀ Y : ℝ → Spectrum, (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r,
            (S h).read.multiplicity r = (Y h).multiplicity r) →
          Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
            (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.prepared hc
    (fun q j => RapidModes.rule (RapidModes.physicalRecipe p j) q)
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro a b V hw
  have h := V.projects P hw (fun i => (A.smooth u i).continuous.measurable) (he u)
  have hν := h.ac (A.smooth u) (A.nonzero u (hp u hu).1)
  refine ⟨hν,fun S ht hl Y hy => ?_⟩
  have hlaw := A.upper_conclusion p u V.band S (hp u hu).1 (hp u hu).2 h ht.band (ht.upper V) hl
  exact V.absolute_poisson_of_multiplicity hν ht.band hlaw hy

end BerryTabor.ActionAtlas
