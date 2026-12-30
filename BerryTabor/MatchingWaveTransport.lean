module

public import BerryTabor.MatchingWaveUnitary

@[expose] public section


/-!
# Transport of compact resolvents and discrete eigenbases
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →ₗ.[ℂ] H} {c : ℝ} {K : H →L[ℂ] H}

def transportBounded (U : G ≃ₗᵢ[ℂ] H) (K : H →L[ℂ] H) : G →L[ℂ] G :=
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (K.comp U.toContinuousLinearEquiv.toContinuousLinearMap)

theorem transportBounded_apply (U : G ≃ₗᵢ[ℂ] H) (K : H →L[ℂ] H) (x : G) :
    U (transportBounded U K x) = K (U x) :=
  U.apply_symm_apply _

theorem Inverts.transport (h : Inverts P c K) (U : G ≃ₗᵢ[ℂ] H) :
    Inverts (Toroidal.transport U P) c (transportBounded U K) where
  right x := by
    obtain ⟨hx,he⟩ := h.right (U x)
    have hdom : transportBounded U K x ∈ (Toroidal.transport U P).domain := by
      rwa [transport_dom,transportBounded_apply]
    refine ⟨hdom,U.injective ?_⟩
    rw [map_add,map_smul,transport_apply_of_eq U P _ ⟨_,hx⟩ (transportBounded_apply U K x),
      transportBounded_apply,he]
  left y := by
    apply U.injective
    rw [transportBounded_apply,map_add,map_smul,transport_apply]
    exact h.left ⟨_,y.property⟩
  compact := (h.compact.comp_clm U.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  symmetric := by
    intro x y
    change inner ℂ (transportBounded U K x) y = inner ℂ x (transportBounded U K y)
    rw [← U.inner_map_map (transportBounded U K x),← U.inner_map_map x,
      transportBounded_apply,transportBounded_apply]
    exact h.symmetric _ _

def transportBasis {κ : Type} (U : G ≃ₗᵢ[ℂ] H) (b : HilbertBasis κ ℂ H) :
    HilbertBasis κ ℂ G :=
  .ofRepr (U.trans b.repr)

theorem transportBasis_apply {κ : Type} (U : G ≃ₗᵢ[ℂ] H) (b : HilbertBasis κ ℂ H) (i : κ) :
    U (transportBasis U b i) = b i := by
  apply b.repr.injective
  change (transportBasis U b).repr (transportBasis U b i) = _
  rw [HilbertBasis.repr_self,HilbertBasis.repr_self]

def DiscreteBasis.transport (D : DiscreteBasis P) (U : G ≃ₗᵢ[ℂ] H) :
    DiscreteBasis (Toroidal.transport U P) where
  Index := D.Index
  basis := transportBasis U D.basis
  level := D.level
  dom i := by rw [transport_dom,transportBasis_apply]; exact D.dom i
  eigen i := by
    apply U.injective
    rw [transport_apply_of_eq U P _ ⟨_,D.dom i⟩ (transportBasis_apply U D.basis i),
      map_smul,transportBasis_apply,D.eigen]
  finite := D.finite

end BerryTabor.Toroidal
