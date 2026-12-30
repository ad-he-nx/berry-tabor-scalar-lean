module

public import BerryTabor.ConcentrationHarmonicBounded
public import BerryTabor.BoundedLaw
public import BerryTabor.MatchingWaveBoundedPhysical

@[expose] public section


/-!
# Physical torus law for Hamiltonian-dependent smooth angular data

The Hamiltonian is chosen after the smooth rule has been fixed. The
rule uses the action, the full finite jet at that action and the angle.
The boundedness required of its output concerns only angular derivatives.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (BoundedLower)
open scoped ContDiff Classical

variable {n d k : ℕ}

theorem label_integerAction (z : Label d) : label (integerAction d z) = z := by
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [← label_coord,integerAction_coord]

namespace Prescription

theorem bounded_poisson {W : Set (Point (n+2))} (A : Prescription (n+2) k) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ hb : ∀ i, AngleBounds (A.eval H i),
          RapidModes.BoundedPhysicalLimit (A.bounded H hb) W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := RapidModes.bounded_prevalent A.recipe hW
  exact ⟨D,hD,fun H hH => ⟨(hp H hH).1,
    fun hb => ((hp H hH).2 _ (A.bounded_follows H hb)).physical⟩,hk⟩

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem physical_entry (A : Prescription d k) (H : Batch.FunctionSpace d)
    (hb : ∀ i, AngleBounds (A.eval H i))
    (θ : Offset d) (h : ℝ) (z w : Label d) :
    inner ℂ (mFourierLp 2 (z+w))
      ((A.bounded H hb).physical H.val θ h
        ⟨_,(A.bounded H hb).physical_dom H.val θ h z⟩) =
      (if w = 0 then (H.val (location θ h ((),integerAction d z)) : ℂ) else 0) +
      ∑ i ∈ Finset.Ico 1 (order d), (h:ℂ)^i * mFourierCoeff
        (fun t => (A.eval H i (mid θ h (integerAction d w) () (integerAction d z)) t : ℂ)) w := by
  rw [BoundedLower.physical_entry]
  simp only [bounded,A.recipe_fourier,label_integerAction]

end Prescription
end BerryTabor.Toroidal.Angular
