module

public import BerryTabor.ConcentrationJetTransfer
public import BerryTabor.JetLaw

@[expose] public section


/-!
# Supported prevalence for local lower symbols

The countably many action grids and almost everywhere nondegeneracy use
one transverse measure on smooth perturbations vanishing outside W.
-/

noncomputable section

namespace BerryTabor.Jet

open Filter MeasureTheory Set Topology Probe
open Rare.Box (Point)

variable {n : ℕ} {W : Set (Point (n+2))}

theorem supported_prevalent (T : Rule (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ Batch.Moving.On W (T.symbol H.val)) :=
  Rule.supported_prevalent T (fun R H N hs => rational_ae R H N hs) hW

end BerryTabor.Jet

