module

public import BerryTabor.ConcentrationJetRule

@[expose] public section


/-!
# Coordinate descriptions of smooth finite-jet rules

Every slot is a finite-dimensional multilinear space. Alternatively a
readout can use the finite array of mixed partials in action coordinates,
including the value at order zero, with the time and base action.
-/

noncomputable section

namespace BerryTabor.Jet

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point)

variable {d k : ℕ}

theorem finite_order (d k : ℕ) :
    FiniteDimensional ℝ (Point d [×k]→L[ℝ] ℝ) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (Point d) ℝ).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Point d) ℝ).symm.toLinearEquiv.finiteDimensional

theorem finite_input (d k : ℕ) : FiniteDimensional ℝ (Input d k) := by
  have : ∀ i : Fin (k+1), FiniteDimensional ℝ (Point d [×i.val]→L[ℝ] ℝ) :=
    fun i => finite_order d i.val
  unfold Input Data
  infer_instance

abbrev Slot (d k : ℕ) := Σ j : Fin (k+1), (Fin j.val → Fin d)
abbrev Coordinates (d k : ℕ) := ℝ × Point d × (Slot d k → ℝ)

def coordinate (i : Slot d k) : Data d k →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i.1.val => Point d) ℝ
    (fun j => Pi.single (i.2 j) 1)).comp (ContinuousLinearMap.proj i.1)

theorem coordinate_jetData (i : Slot d k) (f : Point d → ℝ) (x : Point d) :
    coordinate i (jetData k f x) =
      iteratedFDeriv ℝ i.1.val f x (fun j => Pi.single (i.2 j) 1) := rfl

def zeroSlot (d k : ℕ) : Slot d k := ⟨0,fun j => Fin.elim0 j⟩
def firstSlot (k : ℕ) (i : Fin d) : Slot d (k+1) := ⟨⟨1,by omega⟩,fun _ => i⟩

@[simp] theorem coordinate_zero (k : ℕ) (f : Point d → ℝ) (x : Point d) :
    coordinate (zeroSlot d k) (jetData k f x) = f x := by
  change iteratedFDeriv ℝ 0 f x (fun j => Pi.single ((zeroSlot d k).2 j) 1) = _
  rw [iteratedFDeriv_zero_apply]

@[simp] theorem coordinate_first (k : ℕ) (i : Fin d) (f : Point d → ℝ) (x : Point d) :
    coordinate (firstSlot k i) (jetData (k+1) f x) = Probe.Jets.part i f x := by
  change iteratedFDeriv ℝ 1 f x (fun _ => Pi.single i 1) = _
  rw [iteratedFDeriv_one_apply]
  rfl

/-- A rule presented using a finite array of coordinate derivatives. -/
def Rule.ofPartials (k : ℕ) (u : Coordinates d k → ℝ) (hu : ContDiff ℝ ∞ u) : Rule d :=
  Rule.ofJet k (fun p => u (p.1,p.2.1,fun i => coordinate i p.2.2))
    (hu.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_pi.mpr fun i => (coordinate i).contDiff.comp (contDiff_snd.comp contDiff_snd)))))

theorem Rule.ofPartials_apply (u : Coordinates d k → ℝ) (hu : ContDiff ℝ ∞ u)
    (f : Point d → ℝ) (h : ℝ) (x : Point d) :
    (Rule.ofPartials k u hu).symbol f h x =
      f x + h * u (h,x,fun i => coordinate i (jetData k f x)) := rfl

end BerryTabor.Jet

