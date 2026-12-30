module

public import BerryTabor.RareRapidCore
public import BerryTabor.RareWaveTaylor

@[expose] public section


/-! # Weyl product coefficients with unrestricted angular modes -/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Submodule ℤ E}

def productTerm (a b : Modes J E L) (i : ℕ) : Modes J E L :=
  fun j x q => ∑' k : L, term (mode a k) (mode b (q-k)) (k:E) ((q-k):L) i j x

theorem productTerm_zero_comm (a b : Modes J E L) :
    productTerm a b 0 = productTerm b a 0 := by
  funext j x q
  rw [productTerm,productTerm]
  let e : Equiv L L := ⟨fun k => q-k,fun k => q-k,fun k => sub_sub_cancel _ _,
    fun k => sub_sub_cancel _ _⟩
  rw [← e.tsum_eq]
  simp only [e,Equiv.coe_fn_mk,sub_sub_cancel,term_zero,Pi.mul_apply,mul_comm]

end BerryTabor.Toroidal.RapidModes
