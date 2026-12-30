module

public import BerryTabor.RapidTransfer
public import BerryTabor.RapidPolynomial
public import BerryTabor.WaveCompact
public import BerryTabor.ConcentrationRapidWindow

@[expose] public section


/-! # The rapid, angle-dependent Poisson theorem on the torus -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

variable {f : Point (n+2) → ℝ} {U : Set (Point (n+2))}

theorem compact (A : Lower (n+2))
    (ho : IsOpen U) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hr : ∀ᵐ x ∂volume.restrict U, Jets.Regular f x)
    (ht : ∀ q : ℚ, Batch.Moving.On U ((rule A.recipe q).symbol f))
    (V : PhaseWindow volume f a b) (hz : 0 ∉ Icc a b) (hu : f ⁻¹' Icc a b ⊆ U) :
    ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset (n+2),
      (∀ h, IsSelfAdjoint (A.shortOperator f θ h)) ∧ (∃ S, Readout (A.shortOperator f θ) a b S) ∧
      ∀ S, Readout (A.shortOperator f θ) a b S →
        Tendsto (fun h => V.absoluteLaw hν (S h).read (h^(n+2)))
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have hp := projects V hu
  have ha := hp.ac (fun _ => hf) (fun j => Batch.Moving.partial_nonzero (regular_domains hr j))
  refine ⟨ha,fun θ => ?_⟩
  have hP := A.implements θ hf hc (A.shortOperator_sa θ hf hc) (A.short_error θ f _)
  obtain ⟨S,hS⟩ := A.short_reads θ hf hc hz
  refine ⟨hP.sa,⟨S,(show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono hS⟩,fun Y hY => ?_⟩
  have hj := hY.mono fun _ h => h.1
  have hs := hY.mono fun _ h => h.2
  exact V.absolute_poisson ha hj (hP.conclusion ho hf hc hr ht hp hj hs
    (by
      rw [V.mass]
      exact Weyl.rapid hf.continuous (band_lt V ha) ha hz
        (by unfold order; omega : 0 < order (n+2)) hP.rep hP.first hP.sa hj hs))

end BerryTabor.Toroidal.RapidModes
