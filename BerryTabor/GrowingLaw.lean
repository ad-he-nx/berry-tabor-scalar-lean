module

public import BerryTabor.GrowingRecipe
public import BerryTabor.MatchingWaveGrowingPhysical
public import BerryTabor.AllOrigins

@[expose] public section


/-! # Lower coefficients with the full growth of the elliptic symbol -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology
open Rare.Box (Point)

variable {n d : ℕ} {W : Set (Point (n+2))} {U : Set (Point d)} {f : Point d → ℝ}
  {A : GrowingLower f}

theorem growing_prevalent (p : Recipe (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ A : GrowingLower H.val, GrowingLower.follows (H := H) A p →
          GeneralLimit A W ∧ GrowingPhysicalLimit A W) := by
  obtain ⟨D,hD,hp,hk⟩ := growing_prepared p hW
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,fun A hh => ?_⟩,hk⟩
  have he := A.generalLimit (by omega) ((hp H hH).2 A hh)
  exact ⟨he,he.growing.physical⟩

theorem GrowingPhysicalLimit.origins (hl : GrowingPhysicalLimit A U)
    (hd : 0 < d) (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (θ : Offset d) :
    AllOrigins volume f U (A.physical θ) d := by
  apply all_origins hd
  intro a b V hw
  obtain ⟨hν,hs⟩ := hl hf a b V hw
  exact ⟨hν,(hs θ).1.2.2⟩

end BerryTabor.Toroidal.RapidModes
