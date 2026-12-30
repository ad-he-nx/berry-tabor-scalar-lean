module

public import BerryTabor.CubeLaw

@[expose] public section


/-! # The finite union of normalized action cubes -/
noncomputable section
namespace BerryTabor.Batch
open Probe MeasureTheory
open Rare.Box (Point)
open Rare.Box.UnitGrid (Q I active point spectrum)

variable {m d : ℕ}

def shift (u : Shift (m*d)) (k : Fin m) : Shift d := fun i => u (finProdFinEquiv (k,i))

def grid (H : Fin m → Point d → ℝ) (h : ℝ) (u : Shift (m*d)) : Spectrum where
  Label := Σ k, (spectrum (H k) h (shift u k)).Label
  finite := inferInstance
  level x := (spectrum (H x.1) h (shift u x.1)).level x.2

def kept (H : Fin m → Point d → ℝ) (h : ℝ) (u : Shift (m*d)) : Spectrum where
  Label := Σ q : Fin m × Q d h, { i // i ∈ active h (shift u q.1) q.2 }
  finite := inferInstance
  level x := H x.1.1 (point h (shift u x.1.1) x.2.val)

def density (r : Fin m → Profile) : Profile where
  r x := ∑ k, (r k).r x
  measurable := Finset.measurable_fun_sum _ (fun k _ => (r k).measurable)
  nonneg x := Finset.sum_nonneg fun k _ => (r k).nonneg x
  bounded := by
    choose b hb using fun k => (r k).bounded
    exact ⟨∑ k, b k,fun x => Finset.sum_le_sum fun k _ => hb k x⟩

end BerryTabor.Batch

