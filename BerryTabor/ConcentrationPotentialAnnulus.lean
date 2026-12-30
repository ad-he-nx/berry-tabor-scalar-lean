module

public import BerryTabor.ConcentrationPotentialShell
public import BerryTabor.ConcentrationComplete

@[expose] public section


/-!
# Concrete Poisson family on the flat torus

For any given smooth real potential, choose a smooth perturbation
supported on the closed annulus. One transverse law works for every
fixed background perturbation. No assumptions on the resulting energy
levels, density, admissibility of the band, or spectrum are needed.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Potential

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff ENNReal ComplexConjugate Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


open Matching (TorusSpace)

variable {d n : ℕ}

theorem energy_add (u v : Changes d) :
    energy (u+v) = Cube.shiftOn (annulus d) (energy u) v := by
  apply Cube.variation_eq
  funext x
  exact (add_assoc ((kinetic d).val x) (u.val.val x) (v.val.val x)).symm

theorem pullback {P : Batch.FunctionSpace d → Prop}
    (hp : Prevalent (Cube.shiftOn (annulus d)) P) :
    Prevalent (fun u v : Changes d => u+v) (fun u => P (energy u)) := by
  have hc : Continuous (energy (d := d)) :=
    (Cube.translate_continuous (kinetic d)).comp continuous_subtype_val
  obtain ⟨D,hD,he,hk⟩ := hp
  refine ⟨energy ⁻¹' D,hD.preimage hc.measurable,
    fun u hu => he (energy u) hu,fun U hU => ?_⟩
  obtain ⟨μ,K,hK,hs,hm,ha⟩ := hk U hU
  refine ⟨μ,K,hK,hs,hm,fun u => ?_⟩
  filter_upwards [ha (energy u)] with v hv
  change energy (u+v) ∈ D
  rwa [energy_add]

/-- Let H(I) = |I|² + u(I), with u smooth and vanishing off
1 < |I|² < 4. For prevalent u the eigenvalues of H(hD) + hV have
Poisson local statistics on every interior energy window.
The shift θ can depend arbitrarily on the semiclassical parameter. -/
theorem annular_poisson (V : C(Angle (n+2), ℝ)) (hV : ContDiff ℝ ∞ (V ∘ project)) :
    Prevalent (fun u v : Changes (n+2) => u+v) (fun u =>
      (∀ᵐ x ∂volume.restrict (annulus (n+2)), Jets.Regular (energy u).val x) ∧
      ∀ a b : ℝ, 1 < a → a < b → b < 4 →
        ∃ hv : phaseSublevel volume (energy u).val a < phaseSublevel volume (energy u).val b,
        ∀ θ : Offset (n+2),
          (∀ h, IsSelfAdjoint (operator V (energy u).val θ h)) ∧
          (∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (DiscreteBasis (operator V (energy u).val θ h))) ∧
          (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0,
            Enumerates (operator V (energy u).val θ h) (Icc a b) (X h)) ∧
          AllOrigins volume (energy u).val (annulus (n+2)) (operator V (energy u).val θ) (n+2) ∧
          ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0,
            Enumerates (operator V (energy u).val θ h) (Icc a b) (Y h)) →
            Tendsto (fun h => intervalLaw (phaseSublevel volume (energy u).val)
              hv (Y h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ := pullback (poisson V hV (annulus_open _))
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro a b ha hab hb
  have hw := window u ha hab hb
  obtain ⟨hν,hl⟩ := (hp u hu).2 2 (elliptic u) a b hw (contained u ha hb)
  exact ⟨hw.sublevel_lt hν,hl⟩

end BerryTabor.Toroidal.Angular.Potential
