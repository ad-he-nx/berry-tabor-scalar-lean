module

public import BerryTabor.MatchingUnitPhase

@[expose] public section


/-!
# The action-cutoff Fourier operator on a flat torus

Select all Fourier modes whose shifted action is in the closed unit cube.
The real multiplier with symbol H on their span is self-adjoint with full
domain. Its complete list of levels, with multiplicities, is the spectrum
used in the shift-uniform laws.
-/

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

open MeasureTheory Set Submodule Matching
open scoped Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} (h : ℝ) (u : Shift d)

/-- Integer labels in the finite search menu are ordinary torus frequencies. -/
def mode (i : I d h) : TorusSpace (Fin d) := UnitAddTorus.mFourierLp 2 i.val

theorem mode_orthonormal (d : ℕ) : Orthonormal ℂ (mode (d := d) h) :=
  UnitAddTorus.orthonormal_mFourier.comp Subtype.val Subtype.val_injective

/-- Only the modes in the cube enter the quantum space. -/
def space : Submodule ℂ (TorusSpace (Fin d)) :=
  span ℂ ((all h u).image (mode h) : Set (TorusSpace (Fin d)))

theorem space_eq (hh : 0 < h) :
    space h u = span ℂ (UnitAddTorus.mFourierLp 2 ''
      {k : Label d | site (fun i => (u i : ℝ)) h k ∈ core 0 1}) := by
  unfold space
  congr 1
  ext f
  change f ∈ (all h u).image (mode h) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.val,mem_all.mp hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,menu hh hi⟩,mem_all.mpr hi,rfl⟩

def modeBasis : OrthonormalBasis ↥(all h u) ℂ (space h u) :=
  OrthonormalBasis.span (mode_orthonormal h d) _

instance finite_space : FiniteDimensional ℂ (space h u) :=
  (modeBasis h u).toBasis.finiteDimensional_of_finite

local instance complete_space : CompleteSpace (space h u) :=
  FiniteDimensional.complete ℂ _

theorem dim_space : Module.finrank ℂ (space h u) = (all h u).card :=
  (Module.finrank_eq_card_basis (modeBasis h u).toBasis).trans (Fintype.card_coe _)

def fourierBasis : HilbertBasis ↥(all h u) ℂ (space h u) :=
  (modeBasis h u).toHilbertBasis

theorem fourierBasis_apply (i : ↥(all h u)) :
    (fourierBasis h u i : TorusSpace (Fin d)) = UnitAddTorus.mFourierLp 2 i.val.val := by
  rw [fourierBasis,OrthonormalBasis.coe_toHilbertBasis]
  exact OrthonormalBasis.span_apply _ _ _

variable (H : Point d → ℝ)

/-- The Fourier multiplier on the finite action window. -/
def hamiltonian : (space h u) →ₗ.[ℂ] (space h u) :=
  multiplier (fourierBasis h u) (fun i => H (point h u i.val))

theorem hamiltonian_selfAdjoint : IsSelfAdjoint (hamiltonian h u H) :=
  multiplier_selfAdjoint _ _

theorem mode_eigen (i : ↥(all h u)) :
    ∃ hi : fourierBasis h u i ∈ (hamiltonian h u H).domain,
      hamiltonian h u H ⟨fourierBasis h u i, hi⟩ =
        (H (point h u i.val) : ℂ) • fourierBasis h u i :=
  ⟨multiplier_dom _ _ i, multiplier_eigen _ _ i⟩

theorem hamiltonian_domain : (hamiltonian h u H).domain = ⊤ := by
  apply top_unique
  rw [← (modeBasis h u).toBasis.span_eq, OrthonormalBasis.coe_toBasis]
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have he := (mode_eigen h u H i).choose
  rwa [fourierBasis,OrthonormalBasis.coe_toHilbertBasis] at he

theorem multiplicity (r : ℝ) :
    Module.finrank ℂ (eigenspace (hamiltonian h u H) r) =
      (Finset.univ.filter (fun i => (spectrum H h u).level i = r)).card := by
  apply multiplier_finrank
  intro i
  erw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

end BerryTabor.Rare.Box.UnitGrid
