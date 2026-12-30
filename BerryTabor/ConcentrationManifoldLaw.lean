module

public import BerryTabor.ConcentrationManifold
public import BerryTabor.AtlasTheorem

@[expose] public section


/-!
# Scalar reduction in the smooth leaf-constant function space

The measure is supported on smooth leaf-constant variations vanishing
off W. It is common to all background Hamiltonians and all admissible
energy bands. The remaining analytic assumptions are the trace and
quantization inputs to the spectral theorem.
-/

noncomputable section

namespace BerryTabor.PhaseAtlas

open Filter MeasureTheory Set Topology
open Rare.Box (Point)
open scoped ContDiff

variable {b n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {O : ℕ → Set (Point (n+2))} {P : ActionPartition μ W O}
    (A : PhaseAtlas P b) (R : ℚ → ℕ → Jet.Rule (n+2))

/-- Every leaf-constant Hamiltonian smooth in the given ambient charts
appears in the domain of the prevalence statement. -/
theorem range_energy {f : X → ℝ} :
    f ∈ range A.energy ↔ (∀ i, ContDiff ℝ ∞ (f ∘ A.chart i)) ∧
      ∀ x y, A.rel x y → f x = f y := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨fun i => ?_,fun _ _ h => A.energy_eq u h⟩
    rw [show A.energy u ∘ A.chart i = (u.val i).val from funext (A.energy_chart u i)]
    exact (u.val i).smooth
  rintro ⟨hs,he⟩
  let u : A.fixed := ⟨fun i => ⟨f ∘ A.chart i,hs i⟩,fun _ _ _ _ h => he _ _ h⟩
  refine ⟨u,funext fun x => ?_⟩
  obtain ⟨i,y,rfl⟩ := A.cover x
  exact A.energy_chart u i y

theorem scalar : Prevalent A.shift (fun u => A.atlas.regular u ∧
    ∀ a c (V : PhaseWindow μ (A.energy u) a c), A.energy u ⁻¹' Icc a c ⊆ W →
      ∃ hν : V.band.ν ≪ volume, ∀ S, A.atlas.Quantized R u V.band S →
        ∀ Y : ℝ → Spectrum, (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r,
          (S h).read.multiplicity r = (Y h).multiplicity r) →
        Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :=
  A.atlas.scalar R A.shift_continuous P A.energy A.energy_action

end BerryTabor.PhaseAtlas

