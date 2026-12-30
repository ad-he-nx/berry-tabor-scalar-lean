module

public import BerryTabor.LeftIntegral
public import BerryTabor.CanonicalGenerator
public import BerryTabor.CanonicalKernel

@[expose] public section


/-! # Composition of a local operator and a Lagrangian state -/
noncomputable section
namespace BerryTabor.Left
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {φ : E m × Z → ℝ} {a : Params m Z → ℂ} {b : Data m → ℂ}

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

theorem compose_packet (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ c : Params m Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ (ν : Measure Z) [IsLocallyFiniteMeasure ν] (h : ℝ), 0 < h → ∀ x,
        action b h x (packet ν φ a h) = packet ν φ c h x) ∧
      (∀ x z ξ, (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) →
        c (0,x,z) = b (0,x,ξ) * a (0,x,z)) := by
  obtain ⟨c,hc,hcc,he,hp⟩ := compose hφ ha hca hb hcb
  refine ⟨c,hc,hcc,?_,hp⟩
  intro ν _ h hh x
  rw [interchange ν hφ ha hca hb hcb]
  exact integral_congr_ae (Eventually.of_forall (he h hh x))

end BerryTabor.Left

