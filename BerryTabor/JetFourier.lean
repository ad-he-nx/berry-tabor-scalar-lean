module

public import BerryTabor.ConcentrationJetPrevalent
public import BerryTabor.ConcentrationJetRule
public import BerryTabor.Fourier

@[expose] public section


/-! # The Poisson process on a torus for smooth local quantization rules

The rule is fixed first. A single Borel set of Hamiltonians then works for
all admissible bands, semiclassical parameters, shifts and smaller remainders.
-/
noncomputable section
namespace BerryTabor.Jet
open Probe Filter MeasureTheory Set Topology Batch Batch.Moving
open scoped ENNReal ContDiff
open Rare.Box (Point partial₀)

variable {n : ℕ} {W : Set (Point (n+2))}

theorem fourier_prevalent (hW : IsOpen W) (T : Rule (n+2)) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ FourierExpansion W (T.symbol H.val)) := by
  obtain ⟨A,hA,hp,hk⟩ := Jet.supported_prevalent T hW
  refine ⟨A,hA,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  apply fourier_of_frames _ ((hp H hH).2.frames (by rw [Rule.symbol_zero]; exact H.smooth))
  rw [Rule.symbol_zero]
  exact partial_nonzero (hp H hH).1

theorem finite_jet (hW : IsOpen W) (k : ℕ) (u : Input (n+2) k → ℝ)
    (hu : ContDiff ℝ ∞ u) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        FourierLimit W (fun h x => H.val x + h * u (h,x,jetData k H.val x))) := by
  let T := Rule.ofJet k u hu
  obtain ⟨A,hA,hp,hk⟩ := Jet.fourier_prevalent hW T
  exact ⟨A,hA,fun H hH => ⟨(hp H hH).1,
    (hp H hH).2.exact (T.symbol_smooth H.smooth)⟩,hk⟩

end BerryTabor.Jet
