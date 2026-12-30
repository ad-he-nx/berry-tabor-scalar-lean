module

public import BerryTabor.MatchingWaveTorus

@[expose] public section


/-!
# Exact matrix elements on L² of the flat torus

These are matrix elements of the full unbounded operator, between
individual Fourier characters in the domain, at every h.
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open IntegralActions (lattice coord Space)
open Rare.Box (Point Label)
open Matching (TorusSpace)
open Symbol (order)
open scoped Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

theorem diagonal_entry (r : ℝ) (z w : Label d) :
    inner ℂ (e () (integerAction d (z+w))) ((r : ℂ) • e () (integerAction d z)) =
      if w = 0 then (r : ℂ) else 0 := by
  rw [inner_smul_right]
  unfold e
  rw [orthonormal_iff_ite.mp (basis _ _).orthonormal]
  have hi : (((),integerAction d (z+w)) = ((),integerAction d z)) ↔ w = 0 := by
    rw [Prod.mk.injEq,and_iff_right rfl,(integerAction d).injective.eq_iff,add_eq_left]
  simp only [hi,mul_ite,mul_one,mul_zero]

namespace RapidModes.Lower

variable (A : Lower d) (f : Point d → ℝ) (θ : Offset d) (h : ℝ)

/-- The physical operator on Haar L², with the flat twist incorporated
in the shifted actions. -/
def physical : TorusSpace (Fin d) →ₗ.[ℂ] TorusSpace (Fin d) :=
  transport (torusUnitary d) (A.full f θ h)

theorem physical_sa : IsSelfAdjoint (A.physical f θ h) :=
  transport_sa _ (A.selfAdjoint θ f h)

theorem physical_enumerates (I : Set ℝ) (X : Spectrum) :
    Enumerates (A.physical f θ h) I X ↔ Enumerates (A.full f θ h) I X :=
  transport_enumerates _ _ _ _

theorem physical_dom (z : Label d) :
    UnitAddTorus.mFourierLp 2 z ∈ (A.physical f θ h).domain := by
  rw [physical,transport_dom,torusUnitary_mode]
  exact Matching.multiplier_dom _ _ ((),integerAction d z)

theorem physical_basis (z : Label d) :
    torusUnitary d (A.physical f θ h ⟨_,A.physical_dom f θ h z⟩) =
      (f (location θ h ((),integerAction d z)) : ℂ) • e () (integerAction d z) +
        A.coupling θ h (e () (integerAction d z)) := by
  let i : Index d := ((),integerAction d z)
  have hi : basis Unit (lattice d) i ∈ (A.full f θ h).domain :=
    Matching.multiplier_dom _ _ i
  exact (transport_apply_of_eq (torusUnitary d) (A.full f θ h) ⟨_,A.physical_dom f θ h z⟩
    ⟨_,hi⟩ (torusUnitary_mode d z)).trans (perturbed_basis _ _ i)

theorem coupling_entry (n k : lattice d) :
    inner ℂ (e () (n+k)) ((A.coupling θ h) (e () n)) =
      ∑ i ∈ Finset.Ico 1 (order d), (h:ℂ)^i * A.a i () (mid θ h k () n) k := by
  rw [coupling,sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    RapidModes.quant_entry θ h (A.nice i)]
  simp

/-- Weyl midpoint formula with all off-diagonal harmonics included. -/
theorem physical_entry (z w : Label d) :
    inner ℂ (UnitAddTorus.mFourierLp 2 (z+w))
      (A.physical f θ h ⟨_,A.physical_dom f θ h z⟩) =
      (if w = 0 then (f (location θ h ((),integerAction d z)) : ℂ) else 0) +
      ∑ i ∈ Finset.Ico 1 (order d), (h:ℂ)^i *
        A.a i () (mid θ h (integerAction d w) () (integerAction d z)) (integerAction d w) := by
  rw [← (torusUnitary d).inner_map_map,torusUnitary_mode,A.physical_basis,
    inner_add_right,diagonal_entry,integerAction_add,A.coupling_entry]

end RapidModes.Lower
end BerryTabor.Toroidal
