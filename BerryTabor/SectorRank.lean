module

public import BerryTabor.SectorSpace
public import BerryTabor.SectorScale

@[expose] public section


/-! # Exact multiplicity in one translation sector -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

variable [NeZero N]


theorem rank (f : Point d → ℝ) (u : Point d) (r : Label d)
    (hh : 0 < h) (hb : Bornology.IsBounded (f ⁻¹' Icc a b))
    {e : ℝ} (he : e ∈ Icc a b) :
    Module.finrank ℂ ↥(eigenspace (quantum f u h) e ⊓ space N r) =
    Module.finrank ℂ (eigenspace (quantum f (twist N u r) (h*N)) e) := by
  let v := twist N u r
  let t := h*N
  have ht : 0 < t := mul_pos hh (Nat.cast_pos.mpr (NeZero.pos _))
  let s := (ambient (f ⁻¹' Icc a b) t v).filter fun k => f (site v t k) = e
  have hs (k : Label d) : k ∈ s ↔ f (site v t k) = e := by
    unfold s
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp fun hk => (mem_ambient hb ht).mpr ?_
    change f (site v t k) ∈ Icc a b
    rwa [hk]

  have hs' (k : Label d) : k ∈ s.map (coset N r) ↔
      k ∈ range (coset N r) ∧ f (site u h k) = e := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,by rw [← site_scale]; exact (hs j).mp hj⟩
    rintro ⟨⟨j,rfl⟩,hj⟩
    exact ⟨j,(hs j).mpr (by rw [← site_scale] at hj; exact hj),rfl⟩
  rw [space_eq]
  exact (supported_finrank mFourierBasis _ (fun k => f (site u h k)) e _ hs').trans
    ((Finset.card_map _).trans (multiplier_finrank mFourierBasis (fun k => f (site v t k)) e s hs).symm)

end BerryTabor.Sector
