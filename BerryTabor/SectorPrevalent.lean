module

public import BerryTabor.SectorLaw

@[expose] public section


/-! # Simultaneous Poisson laws in every character sector of every N-torsion group -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable {W : Set (Point (n+2))}

/-- Fix the lower-order prescription once. The limit in each sector is marginal.
No joint independence of different sectors is asserted. -/
theorem prevalent (T : Jet.Rule (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Probe.Jets.Regular H.val x) ∧
        ∀ N : ℕ, [NeZero N] → Limit N W (T.symbol H.val)) := by
  obtain ⟨D,hD,hp,hk⟩ := Cube.supported_all (fun N : ℕ =>
    Jet.fourier_prevalent hW (rescale T N))
  refine ⟨D,hD,fun H hH => ⟨(hp H hH 1).1,?_⟩,hk⟩
  intro N hN
  apply limit_of_slow
  have he : slow N (T.symbol H.val) = (rescale T N).symbol H.val :=
    funext fun _ => (symbol_scale T _ _).symm
  rw [he]
  exact (hp H hH N).2.exact ((rescale T N).symbol_smooth H.smooth)

end BerryTabor.Sector
