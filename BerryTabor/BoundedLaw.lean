module

public import BerryTabor.MatchingWaveLocalization
public import BerryTabor.BoundedRecipe

@[expose] public section


/-! # Smooth germ-local toroidal quantization with bounded lower symbols -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open Compactification

variable {W : Set (Point (n+2))} {H : Batch.FunctionSpace d}


theorem bounded_prevalent (p : Recipe (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ A : BoundedLower (n+2), A.follows p H → BoundedLimit A W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := bounded_prepared p hW
  exact ⟨D,hD,fun H hH => ⟨(hp H hH).1,fun A hh =>
    A.limit (by omega) ((hp H hH).2 A hh)⟩,hk⟩

end BerryTabor.Toroidal.RapidModes
