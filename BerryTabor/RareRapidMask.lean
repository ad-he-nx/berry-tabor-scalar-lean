module

public import BerryTabor.RareRapidCut

@[expose] public section


/-!
# Compactly supported extensions of local coefficients

Multiplying a local symbol by a smooth action cutoff is the zeroth
coefficient of the product with the corresponding diagonal symbol.
Thus joint regularity is preserved even if the uncut symbol grows at
infinity.
-/

open Filter Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {a : Background J E → Modes J E L} {H χ : Background J E}

def mask (χ : Background J E) (b : Modes J E L) : Modes J E L :=
  fun j x k => χ j x • b j x k

theorem mask_eq_product (χ : Background J E) (b : Modes J E L) :
    mask χ b = productTerm (Symbol.principal χ L) b 0 := by
  funext j x q
  rw [productTerm,tsum_eq_single 0]
  · simp [term_zero,mode,Symbol.principal,mask,Complex.real_smul]
  · intro k hk
    have hn : (k : E) ≠ 0 := fun h => hk (Subtype.ext h)
    simp [term_zero,mode,Symbol.principal,hn]

omit [InnerProductSpace ℝ E] in
theorem mask_adj (χ : Background J E) (b : Modes J E L) :
    Toroidal.adj (mask χ b) = mask χ (Toroidal.adj b) := by
  funext j x k
  simp [mask,Toroidal.adj,Complex.real_smul]

omit [InnerProductSpace ℝ E] in
theorem mask_uniform (hc : ∀ j, HasCompactSupport (χ j)) (b : Modes J E L) :
    Uniform (mask χ b) := by
  intro j
  refine ⟨tsupport (χ j),hc j,fun k x hx => ?_⟩
  rw [mask,image_eq_zero_of_notMem_tsupport hx,zero_smul]

variable [Fintype J] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem ModeRule.masked (ha : ModeRule a) (hs : ∀ j, ContDiff ℝ ∞ (χ j))
    (hc : ∀ j, HasCompactSupport (χ j)) :
    ModeRule (fun H => mask χ (a H)) := by
  simp_rw [mask_eq_product]
  exact (constant (Nice.principal L hs hc).rapidModes).product ha 0

theorem ModeRule.compactify (ha : ModeRule a) (hh : ∀ j, ContDiff ℝ ∞ (H j))
    (hs : ∀ j, ContDiff ℝ ∞ (χ j)) (hc : ∀ j, HasCompactSupport (χ j)) :
    RapidModes (mask χ (a H)) :=
  (ha.masked hs hc).rapid hh (mask_uniform hc _)

omit [Fintype J] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem assemble_uniform {b : J → Modes Unit E L} (hb : ∀ j, Uniform (b j)) :
    Uniform (fun j => b j ()) := fun j => hb j ()

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem assemble {b : J → Modes Unit E L} (hb : ∀ j, RapidModes (b j)) :
    RapidModes (fun j => b j ()) where
  good k := ⟨fun j => ((hb j).good k).smooth (),fun j => ((hb j).good k).compact ()⟩
  decay n N := by
    choose B hB hb' using fun j => (hb j).decay n N
    exact ⟨∑ j, B j,Finset.sum_nonneg fun j _ => hB j,fun j y k =>
      (hb' j () y k).trans (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ _))⟩

end BerryTabor.Toroidal.RapidModes
