module

public import BerryTabor.WaveTransfer
public import BerryTabor.WavePolynomial
public import BerryTabor.ConcentrationJetCountable

@[expose] public section


/-! # The finite-mode, angle-dependent Poisson theorem on the torus -/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

variable {f : Point (n+2) → ℝ} {U : Set (Point (n+2))}

theorem band_lt (V : PhaseWindow volume f a b) (ha : V.band.ν ≪ volume) : a < b := by
  by_contra hn
  have he : a = b := le_antisymm V.ab (le_of_not_gt hn)
  have hh := V.sublevel_lt ha
  exact (ne_of_lt hh) (congrArg (phaseSublevel volume f) he)

def Readout (P : Family (Operator d)) (a b : ℝ) (S : ℝ → SpectralBand) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b ∧ Reads (P h) (S h)

theorem compact (A : Lower (n+2))
    (ho : IsOpen U) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hr : ∀ᵐ x ∂volume.restrict U, Jets.Regular f x)
    (ht : ∀ q : ℚ, Batch.Moving.On U ((rule A.recipe q).symbol f))
    (V : PhaseWindow volume f a b) (hz : 0 ∉ Icc a b) (hu : f ⁻¹' Icc a b ⊆ U) :
    ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset (n+2),
      (∀ h, IsSelfAdjoint (A.operator f θ h)) ∧ (∃ S, Readout (A.operator f θ) a b S) ∧
      ∀ S, Readout (A.operator f θ) a b S →
        Tendsto (fun h => V.absoluteLaw hν (S h).read (h^(n+2)))
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have hp := projects V hu
  have ha := hp.ac (fun _ => hf) (fun j => Batch.Moving.partial_nonzero (regular_domains hr j))
  refine ⟨ha,fun θ => ?_⟩
  have hP := A.implements θ hf hc
  obtain ⟨⟨S,hS⟩,hw⟩ := Weyl.polynomial θ hf.continuous (band_lt V ha) ha hz
    (by unfold order; omega : 0 < order (n+2)) (A.good hf hc) (A.first f) (A.adjoint f)
  refine ⟨hP.sa,⟨S,(show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono hS⟩,fun Y hY => ?_⟩
  have hj := hY.mono fun _ h => h.1
  have hs := hY.mono fun _ h => h.2
  exact V.absolute_poisson ha hj (hP.conclusion ho hf hc hr ht hp hj hs
    (by rw [V.mass]; exact hw Y hY))

end BerryTabor.Toroidal
