module

public import BerryTabor.RareRapidUnitary
public import BerryTabor.RareRapidClassical

@[expose] public section


/-!
# Local classical Weyl operators on Haar L² of the torus

The principal mode and each smooth angular correction are evaluated
at the Weyl midpoint in shifted actions. The Fourier formula specifies
matrix elements between the normalized characters on the actual torus.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.Angular

open Symbol IntegralActions RapidModes UnitAddTorus
open Rare.Box (Point Label)
open Matching (TorusSpace)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d k : ℕ} {S D : Set (Space d)} {H : Space d → ℝ}

abbrev Physical (d : ℕ) := TorusSpace (Fin d)

def actionOperator (θ : Offset d) (a : TestCut D) : Family (Operators (Physical d)) :=
  pullFamily (torusUnitary d) (a.A θ)

theorem action_character (θ : Offset d) (a : TestCut D) (h : ℝ) (z : Label d) :
    actionOperator θ a h (mFourierLp 2 z) =
      (a.χ (h • ((integerAction d z : Space d) + θ h ())) : ℂ) • mFourierLp 2 z := by
  apply (torusUnitary d).injective
  simp only [actionOperator,pullFamily,pulled_apply,LinearIsometryEquiv.apply_symm_apply,
    map_smul,torusUnitary_mode,a.on_mode]

namespace Collar

variable (C : Collar S H) (p : Prescription d k) (θ : Offset d)

def weyl : Family (Operators (Physical d)) :=
  pullFamily (torusUnitary d) (expand θ (order d) (C.coeffs p))

theorem weyl_entry (h : ℝ) (z w : Label d) :
    let x := mid θ h (integerAction d w) () (integerAction d z)
    inner ℂ (mFourierLp 2 (z+w)) (C.weyl p θ h (mFourierLp 2 z)) =
      ∑ i ∈ Finset.range (order d), (h:ℂ)^i *
        (if i = 0 then if w = 0 then (C.main x : ℂ) else 0
         else mFourierCoeff (fun t => (C.lowerSymbol p i x t : ℂ)) w) := by
  intro x
  rw [← (torusUnitary d).inner_map_map,weyl,pullFamily,pulled_apply,
    LinearIsometryEquiv.apply_symm_apply,torusUnitary_mode,torusUnitary_mode,integerAction_add,
    expand,sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    RapidModes.quant_entry θ h (C.rapid p i)]
  refine congrArg₂ (· * ·) (Complex.ofReal_pow h i) ?_
  by_cases hi : i = 0
  · have he : integerAction d (0 : Label d) = 0 :=
      add_left_cancel (a := integerAction d 0)
        (by rw [← integerAction_add,add_zero,add_zero])
    have hw : integerAction d w = 0 ↔ w = 0 := by
      rw [← he,(integerAction d).injective.eq_iff]
    simp [coeffs,hi,Symbol.principal,hw,x]
  · rw [coeffs,ite_eq_right hi,modes_apply,label_integerAction,ite_eq_right hi]

end Collar
end BerryTabor.Toroidal.Angular
