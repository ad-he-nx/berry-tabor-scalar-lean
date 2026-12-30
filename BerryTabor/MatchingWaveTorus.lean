module

public import BerryTabor.MatchingWaveTransport
public import BerryTabor.MatchingWaveRapid
public import BerryTabor.MatchingTorus

@[expose] public section


/-!
# Physical torus and Fourier representation

The canonical unitary from normalized Haar L² sends each character
to its own action label. The twist enters the operator through the shifted
action and is arbitrary in h.
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open IntegralActions (lattice coord Space member)
open Rare.Box (Point Label)
open Matching (TorusSpace)
open scoped Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (d : ℕ)

def integerPoint (z : Label d) : lattice d :=
  ⟨(coord d).symm (fun i => (z i : ℝ)), (member _).mpr ⟨z,(coord d).apply_symm_apply _⟩⟩

theorem integerPoint_coord (z : Label d) :
    coord d (integerPoint d z) = fun i => (z i : ℝ) :=
  (coord d).apply_symm_apply _

theorem integerPoint_bijective : Function.Bijective (integerPoint d) := by
  constructor
  · intro z w he
    have hu := congrArg (fun y : lattice d => coord d y) he
    change coord d (integerPoint d z) = coord d (integerPoint d w) at hu
    rw [integerPoint_coord,integerPoint_coord] at hu
    exact funext fun a => Int.cast_injective (α := ℝ) (congrFun hu a)
  · intro x
    obtain ⟨z,hz⟩ := (member _).mp x.property
    exact ⟨z,Subtype.ext ((coord d).injective ((integerPoint_coord d z).trans hz.symm))⟩

def integerAction : Label d ≃ lattice d :=
  Equiv.ofBijective _ (integerPoint_bijective d)

@[simp] theorem integerAction_coord (z : Label d) :
    coord d (integerAction d z) = fun i => (z i : ℝ) :=
  integerPoint_coord d z

@[simp] theorem integerAction_add (z w : Label d) :
    integerAction d (z+w) = integerAction d z + integerAction d w := by
  apply Subtype.ext
  apply (coord d).injective
  simp only [Submodule.coe_add,map_add,integerAction_coord]
  ext i
  simp

def torusIndex : Index d ≃ Label d where
  toFun i := (integerAction d).symm i.2
  invFun z := ((),integerAction d z)
  left_inv i := by cases i; simp
  right_inv z := (integerAction d).symm_apply_apply _

def physicalBasis : HilbertBasis (Index d) ℂ (TorusSpace (Fin d)) :=
  HilbertBasis.mk (UnitAddTorus.mFourierBasis.orthonormal.comp
    (torusIndex d) (torusIndex d).injective)
    (by rw [(torusIndex d).surjective.range_comp,HilbertBasis.dense_span])

theorem physicalBasis_apply (z : Label d) :
    physicalBasis d ((),integerAction d z) = UnitAddTorus.mFourierLp 2 z := by
  simp [physicalBasis,torusIndex]

def torusUnitary : TorusSpace (Fin d) ≃ₗᵢ[ℂ] State d :=
  (physicalBasis d).repr

theorem torusUnitary_mode (z : Label d) :
    torusUnitary d (UnitAddTorus.mFourierLp 2 z) = e () (integerAction d z) := by
  rw [← physicalBasis_apply d z,torusUnitary,HilbertBasis.repr_self]
  exact ((basis Unit (lattice d)).repr_self ((),integerAction d z)).symm

end BerryTabor.Toroidal
