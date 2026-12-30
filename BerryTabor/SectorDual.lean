module

public import BerryTabor.SectorPrevalent
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

@[expose] public section


/-! # The translation characters exhaust the complex dual -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]


def lift (r : Group d N) : Label d := fun i => (r i).val

def character (r : Group d N) : AddChar (Group d N) ℂ where
  toFun := value (lift r)
  map_zero_eq_one' := by
    simp [value,vector,mFourier]
  map_add_eq_mul' g h := by
    have he : vector (g+h) = vector g + vector h := funext fun _ => map_add _ _ _
    rw [value,he,value_translate]
    rfl

theorem injective : Function.Injective (character (d := d) (N := N)) := by
  intro r s h
  funext i
  have he : value (lift r) (Pi.single i (1 : ZMod N)) =
      value (lift s) (Pi.single i (1 : ZMod N)) :=
    congrArg (fun c : AddChar (Group d N) ℂ => c (Pi.single i 1)) h
  rw [value_single,value_single] at he
  have hh := ZMod.toAddCircle_inj.mp
    (AddCircle.injective_toCircle one_ne_zero (Subtype.coe_injective he))
  simpa [lift] using hh


theorem characters : Function.Bijective (character (d := d) (N := N)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective,
    le_antisymm (Fintype.card_le_of_injective _ injective) (AddChar.card_addChar_le _ _)⟩

theorem all_characters (χ : AddChar (Group d N) ℂ) :
    ∃ r : Label d, ∀ g, χ g = value r g := by
  obtain ⟨a,rfl⟩ := characters.surjective χ
  exact ⟨lift a,fun _ => rfl⟩

end BerryTabor.Sector
