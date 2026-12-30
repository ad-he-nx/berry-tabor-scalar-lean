module

public import BerryTabor.RapidLocal
public import BerryTabor.MatchingWaveStatistics

@[expose] public section


/-! # Simultaneous physical laws for arbitrary local rules cut off at any integer radius -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open Compactification

variable {W : Set (Point (n+2))} {H : Batch.FunctionSpace d}


def cropped (p : Recipe d) (m : ℕ) (H : Batch.FunctionSpace d) : Lower d where
  a i := mask (lift (χ m)) (hermitian (p.val (lift H.val) i))
  nice i := (p.rule i).hermitian.compactify
    (fun _ => H.smooth.comp (coord d).contDiff)
    (fun _ => (χ m).contDiff.comp (coord d).contDiff)
    (fun _ => (χ m).hasCompactSupport.comp_homeomorph (coord _).toHomeomorph)
  uniform _ := mask_uniform
    (fun _ => (χ m).hasCompactSupport.comp_homeomorph (coord _).toHomeomorph) _
  hermitian i := by rw [mask_adj,adj_hermitian]

def croppedRecipe (p : Recipe d) (m : ℕ) : Recipe d where
  val G i := mask (lift (χ m)) (hermitian (p.val G i))
  rule i := (p.rule i).hermitian.masked
    (fun _ => (χ m).contDiff.comp (coord d).contDiff)
    (fun _ => (χ m).hasCompactSupport.comp_homeomorph (coord _).toHomeomorph)


theorem masked_prevalent (p : Recipe (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ m : ℕ, Limit (cropped p m H) W H.val ∧ PhysicalLimit (cropped p m H) W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := Cube.supported_all (fun m => local_prevalent (croppedRecipe p m) hW)
  refine ⟨D,hD,fun H hH => ⟨(hp H hH 0).1,fun m => ?_⟩,hk⟩
  have hh := (hp H hH m).2 (cropped p m H) (fun _ _ => rfl)
  exact ⟨hh,hh.physical⟩

theorem physical_local_prevalent (p : Recipe (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ A, Follows p H A → PhysicalLimit A W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := local_prevalent p hW
  exact ⟨D,hD,fun H hH => ⟨(hp H hH).1,fun A hh => ((hp H hH).2 A hh).physical⟩,hk⟩

end BerryTabor.Toroidal.RapidModes
