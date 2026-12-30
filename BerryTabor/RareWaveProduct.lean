module

public import BerryTabor.ModeLinear
public import BerryTabor.RareWaveTaylor

@[expose] public section


/-! # The finite-mode coefficients of a Weyl product -/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Modes J E L}

/-- All pairs are added at their output mode, including coincident sums. -/
def productTerm (s t : Finset L) (a b : Modes J E L) (i : ℕ) : Modes J E L :=
  ∑ k ∈ s, ∑ l ∈ t, spike (k+l) (term (mode a k) (mode b l) (k:E) (l:E) i)

theorem Nice.productTerm (ha : Nice a) (hb : Nice b) (s t : Finset L) (i : ℕ) :
    Nice (productTerm s t a b i) :=
  Nice.sum s fun k _ => Nice.sum t fun l _ =>
    Nice.single _ ((ha.good k).term_good (hb.good l) _ _ _)

theorem productTerm_zero_comm (s t : Finset L) (a b : Modes J E L) :
    productTerm s t a b 0 = productTerm t s b a 0 := by
  rw [productTerm,productTerm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [term_zero,term_zero,add_comm,mul_comm]

end BerryTabor.Toroidal
