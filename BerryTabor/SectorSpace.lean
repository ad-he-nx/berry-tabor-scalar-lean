module

public import BerryTabor.SectorTranslation

@[expose] public section


/-! # Exact character subspaces and their congruence classes -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]



local instance spaceMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance spaceProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def space (N : ℕ) [NeZero N] (r : Label d) : Submodule ℂ (TorusSpace (Fin d)) where
  carrier := {x | ∀ g : Group d N, shift g x = value r g • x}
  zero_mem' := fun _ => by simp
  add_mem' := by
    intro x y hx hy g
    rw [map_add,hx,hy,smul_add]
  smul_mem' := by
    intro c x hx g
    rw [map_smul,hx,smul_comm]

theorem space_eq (r : Label d) : space N r = supported mFourierBasis (range (coset N r)) := by
  apply le_antisymm
  · intro x hx k hk
    by_contra hn
    apply hk
    apply (same_character _ _).mp
    intro g
    have hh := shift_coeff g k x
    rw [hx g,inner_smul_right] at hh
    exact mul_right_cancel₀ hn hh
  intro x hx g
  apply coeff_ext mFourierBasis
  intro k
  rw [shift_coeff,inner_smul_right]
  by_cases hk : k ∈ range (coset N r)
  · rw [(same_character r k).mpr hk g]
  rw [hx _ hk,mul_zero,mul_zero]


theorem commutes (f : Point d → ℝ) (u : Point d) (h : ℝ) (g : Group d N)
    (x : (quantum f u h).domain) :
    ∃ hx : shift g x.val ∈ (quantum f u h).domain,
      quantum f u h ⟨_,hx⟩ = shift g (quantum f u h x) := by
  let B := (mFourierBasis (d := Fin d))
  let a := fun k => f (site u h k)
  have he (k : Label d) : inner ℂ (B k) (shift g (quantum f u h x)) =
      (a k : ℂ) * inner ℂ (B k) (shift g x.val) := by
    unfold B
    rw [shift_coeff,shift_coeff]
    have he := multiplier_coeff B a x k
    exact (congrArg (fun t => value k g * t) he).trans (mul_left_comm _ _ _)
  refine ⟨⟨_,he⟩,?_⟩
  apply coeff_ext B
  intro k
  rw [he]
  exact multiplier_coeff B a _ k

end BerryTabor.Sector
