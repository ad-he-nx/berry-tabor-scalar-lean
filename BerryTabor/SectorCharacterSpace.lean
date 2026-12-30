module

public import BerryTabor.SectorDual

@[expose] public section


/-! # Character-sector multiplicities on the physical Hilbert space -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]


def component (χ : AddChar (Group d N) ℂ) : Submodule ℂ (TorusSpace (Fin d)) where
  carrier := {x | ∀ g : Group d N, shift g x = χ g • x}
  zero_mem' := fun _ => by simp
  add_mem' := by
    intro x y hx hy g
    rw [map_add,hx,hy,smul_add]
  smul_mem' := by
    intro c x hx g
    rw [map_smul,hx,smul_comm]

def Levels (χ : AddChar (Group d N) ℂ) (P : ℝ → Point d → ℝ)
    (u : ℝ → Point d) (a b : ℝ) (Y : ℝ → Spectrum) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, (∀ i, (Y h).level i ∈ Icc a b) ∧ ∀ e ∈ Icc a b,
    (Y h).multiplicity e =
      Module.finrank ℂ ↥(eigenspace (quantum (P h) (u h) h) e ⊓ component χ)

theorem readout (χ : AddChar (Group d N) ℂ) :
    ∃ r : Label d, Levels χ = Readout N r := by
  obtain ⟨r,rfl⟩ := characters.surjective χ
  exact ⟨lift r,rfl⟩

variable {W : Set (Point d)} {P : ℝ → Point d → ℝ}


theorem character_limit (hl : Limit N W P) (hab : a ≤ b) (hc : IsCompact (P 0 ⁻¹' Icc a b))
    (hv : 0 < volume.real (P 0 ⁻¹' Icc a b)) (hw : P 0 ⁻¹' Icc a b ⊆ W)
    (hf : volume (P 0 ⁻¹' Iio a) ≠ ⊤) {K : Set (Point d)} (hk : Bornology.IsBounded K)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, P h ⁻¹' Icc a b ⊆ K) :
    ∃ hp : sublevel (P 0) a < sublevel (P 0) b,
      ∀ (χ : AddChar (Group d N) ℂ) (u : ℝ → Point d),
        (∃ Y, Levels χ P u a b Y) ∧
        ∀ Y, Levels χ P u a b Y →
          Tendsto (fun h => intervalLaw (fun x => weight d N * sublevel (P 0) x)
              (mul_lt_mul_of_pos_left hp (weight_pos d N)) (Y h) (h^d))
            (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  obtain ⟨hp,hp'⟩ := hl a b hab hc hv hw hf K hk he
  refine ⟨hp,fun χ u => ?_⟩
  obtain ⟨r,hr⟩ := readout χ
  rw [hr]
  exact hp' r u

end BerryTabor.Sector
