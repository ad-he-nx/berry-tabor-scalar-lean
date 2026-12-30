module

public import BerryTabor.ConcentrationGrowthUnique

@[expose] public section


/-!
# Intrinsic formulation on Haar L²

The Fourier matrix alone specifies the quantization among self-adjoint
operators. Only the individual characters are required in the domain.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open Matching (TorusSpace)
open scoped ContDiff Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d k : ℕ}

abbrev Wave (d : ℕ) := TorusSpace (Fin d) →ₗ.[ℂ] TorusSpace (Fin d)

/-- Self-adjoint Weyl quantization specified by its Fourier matrix. -/
def Realizes (A : SmoothLower d k) (H : Batch.FunctionSpace d) (θ : Offset d)
    (h : ℝ) (P : Wave d) : Prop :=
  IsSelfAdjoint P ∧ ∀ z : Label d, ∃ hz : mFourierLp 2 z ∈ P.domain, ∀ w : Label d,
    inner ℂ (mFourierLp 2 (z+w)) (P ⟨_,hz⟩) =
      (if w = 0 then (H.val (location θ h ((),integerAction d z)) : ℂ) else 0) +
      (h:ℂ) * mFourierCoeff (fun t =>
        (A.val h (jet k (lift H.val) () (mid θ h (integerAction d w) () (integerAction d z)))
          t : ℂ)) w

variable {H : Batch.FunctionSpace d} {A : SmoothLower d k} {θ : Offset d} {h : ℝ}
    {P Q : Wave d}

theorem Realizes.agree (hp : A.Realizes H θ h P) (hq : A.Realizes H θ h Q)
    (z : Label d) (h₁ : mFourierLp 2 z ∈ P.domain) (h₂ : mFourierLp 2 z ∈ Q.domain) :
    P ⟨_,h₁⟩ = Q ⟨_,h₂⟩ := by
  apply Matching.coeff_ext (physicalBasis d)
  rintro ⟨⟨⟩,q⟩
  obtain ⟨w,rfl⟩ := (integerAction d).surjective q
  rw [physicalBasis_apply]
  have he := ((hp.2 z).choose_spec (w-z)).trans ((hq.2 z).choose_spec (w-z)).symm
  rw [add_sub_cancel] at he
  exact he

namespace Weight

variable (W : Weight H) (A : SmoothLower d k) (hb : A.RelativeBounds W)

include hb in
theorem realizes (hh : |h| ≤ 1) (hs : IsSelfAdjoint (W.physical A θ h)) :
    A.Realizes H θ h (W.physical A θ h) :=
  ⟨hs, fun z => ⟨_,W.physical_entry A hb θ h hh z⟩⟩

theorem unique (hs : A.Realizes H θ h (W.physical A θ h)) (hp : A.Realizes H θ h P) :
    P = W.physical A θ h := by
  refine transport_relative_unique (basis Unit (lattice d)) (H.val ∘ location θ h) W.c
    (W.coupling A θ h) (torusUnitary d) hs.1 P hp.1 ?_
  rintro ⟨⟨⟩,q⟩
  obtain ⟨z,rfl⟩ := (integerAction d).surjective q
  obtain ⟨hz,_⟩ := hp.2 z
  exact ⟨⟨_,hz⟩,torusUnitary_mode d z,(congrArg (torusUnitary d)
    (hp.agree hs z hz (W.physical_dom A θ h z))).trans (W.physical_basis A θ h z)⟩

end Weight
end BerryTabor.Toroidal.Angular.SmoothLower
