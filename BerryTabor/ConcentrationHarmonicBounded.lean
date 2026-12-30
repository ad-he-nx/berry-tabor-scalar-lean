module

public import BerryTabor.ConcentrationHarmonicJet
public import BerryTabor.BoundedRecipe

@[expose] public section


/-!
# Bounded real angular coefficients from finite Hamiltonian jets

There is no uniform bound required on the action derivatives. For
unrestricted action support we only bound the angular derivatives,
including the coefficient itself at angular order zero.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (BoundedLower)
open scoped ContDiff

variable {n d k : ℕ}

def AngleBounds (f : Space d → Angle d → ℝ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖iteratedFDeriv ℝ N (f x ∘ project) y‖ ≤ C

theorem coefficient_decay {f : Space d → Angle d → ℝ}
    (hs : ContDiff ℝ ∞ (fun p : Space d × Point d => f p.1 (project p.2)))
    (hb : AngleBounds f) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x (k : lattice d), ‖modes f j x k‖ * (1+‖k‖)^N ≤ B := by
  obtain ⟨C,hC,hc⟩ := hb N
  obtain ⟨D,hD,hd⟩ := hb 0
  have hh (x : Space d) : ContDiff ℝ ∞ (f x ∘ project) :=
    hs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨max D (C * factor d ^ N) * 2^N,
    mul_nonneg (hD.trans (le_max_left _ _)) (by positivity),fun j x k => ?_⟩
  have hf : Continuous (complex f x) := by
    have he := (project_open d).isQuotientMap (project_continuous d) (project_surjective d)
    exact he.continuous_iff.mpr (Complex.ofRealCLM.continuous.comp (hh x).continuous)
  apply avg_decay hf (Complex.ofRealCLM.contDiff.comp (hh x)) hC _ _ k
  · intro y
    change ‖iteratedFDeriv ℝ N (Complex.ofRealLI ∘ (f x ∘ project)) y‖ ≤ C
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hh x).contDiffAt (by simp)]
    exact hc x y
  intro y
  rw [complex,Complex.norm_real]
  simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using hd x y

namespace Prescription

variable (A : Prescription d k) (H : Batch.FunctionSpace d)

def bounded (hb : ∀ i, AngleBounds (A.eval H i)) : BoundedLower d where
  a i := A.recipe.val (lift H.val) i
  decay i := by
    rw [A.recipe_apply]
    exact coefficient_decay (A.eval_smooth H i) (hb i)
  nice i m := (A.recipe.rule i).compactify (fun _ => H.smooth.comp (coord d).contDiff)
    (fun _ => (Compactification.χ m).contDiff.comp (coord d).contDiff)
    (fun _ => (Compactification.χ m).hasCompactSupport.comp_homeomorph (coord _).toHomeomorph)
  hermitian i := A.hermitian _ i

theorem bounded_follows (hb : ∀ i, AngleBounds (A.eval H i)) :
    (A.bounded H hb).follows A.recipe H := fun _ _ => rfl

theorem compact_follows (hr : ∀ i, Regular (A.eval H i)) :
    RapidModes.Follows A.recipe H (lower (A.eval H) hr) :=
  fun i _ => (A.recipe_apply H i).symm

theorem compact_poisson {W : Set (Point (n+2))} (A : Prescription (n+2) k) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ hr : ∀ i, Regular (A.eval H i),
          RapidModes.PhysicalLimit (lower (A.eval H) hr) W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := RapidModes.physical_local_prevalent A.recipe hW
  exact ⟨D,hD,fun H hH => ⟨(hp H hH).1,
    fun hr => (hp H hH).2 _ (A.compact_follows H hr)⟩,hk⟩

end Prescription
end BerryTabor.Toroidal.Angular
