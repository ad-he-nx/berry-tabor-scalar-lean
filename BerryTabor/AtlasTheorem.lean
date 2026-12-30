module

public import BerryTabor.AtlasQuantization

@[expose] public section


/-! # The general action-atlas reduction with absolute unfolding

One Borel transverse set works for all positive-volume admissible bands.
A change of enumeration, including at a multiple eigenvalue, has no effect.
-/
noncomputable section
namespace BerryTabor.ActionAtlas
open Filter MeasureTheory Set Probe Topology

variable {H E : Type} [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H]
    [MetricSpace E] [AddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [IsTopologicalAddGroup E] [CompleteSpace E] [IsIsometricVAdd E E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (R : ℚ → ℕ → Jet.Rule (n+2)) (hc : ∀ u, Continuous (shift u))

include hc

theorem prevalent : Prevalent shift (fun u => A.regular u ∧
    ∀ V S, V.Projects A.O (A.action u) → A.Quantized R u V S → V.Conclusion (n+2) S) := by
  obtain ⟨D,hD,hp,hk⟩ := A.prepared hc R
  exact ⟨D,hD,fun u hu => ⟨(hp u hu).1,fun V S =>
    A.conclusion R u V S (hp u hu).1 (hp u hu).2⟩,hk⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : Set X}
    (P : ActionPartition μ W A.O) (energy : H → X → ℝ)
    (he : ∀ u j, ∀ x ∈ P.U j, energy u x = A.action u j (P.π j x))
include he

theorem scalar : Prevalent shift (fun u => A.regular u ∧
    ∀ a b (V : PhaseWindow μ (energy u) a b), energy u ⁻¹' Icc a b ⊆ W →
      ∃ hν : V.band.ν ≪ volume, ∀ S, A.Quantized R u V.band S →
        ∀ Y : ℝ → Spectrum, (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r,
          (S h).read.multiplicity r = (Y h).multiplicity r) →
        Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.prevalent R hc
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro a b V hw
  have h := V.projects P hw (fun i => (A.smooth u i).continuous.measurable) (he u)
  have hν := h.ac (A.smooth u) (A.nonzero u (hp u hu).1)
  refine ⟨hν,fun S hq Y hy => ?_⟩
  exact V.absolute_poisson_of_multiplicity hν hq.1.some.band ((hp u hu).2 V.band S h hq) hy

end BerryTabor.ActionAtlas
