module

public import BerryTabor.MatchingWaveGrowing
public import BerryTabor.RapidMasked

@[expose] public section


/-! # One set of Hamiltonians covers all spatial cutoffs of a relatively bounded rule -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open Compactification

variable {W : Set (Point (n+2))} {H : Batch.FunctionSpace d}


def GrowingLower.follows (A : GrowingLower H.val) (p : Recipe d) :=
  ∀ i ∈ Finset.Ico 1 (order d), A.a i = p.val (lift H.val) i

theorem growing_prepared (p : Recipe (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ A : GrowingLower H.val, GrowingLower.follows (H := H) A p → ∀ m : ℕ, Limit (A.cut m) W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := Cube.supported_all (fun m => local_prevalent (croppedRecipe p m) hW)
  refine ⟨D,hD,fun H hH => ⟨(hp H hH 0).1,fun A hh m => ?_⟩,hk⟩
  apply (hp H hH m).2
  intro i hi
  change mask _ (A.a i) = mask _ (hermitian (p.val (lift H.val) i))
  rw [← hh i hi,hermitian_eq (A.hermitian i)]

end BerryTabor.Toroidal.RapidModes
