module

public import BerryTabor.MatchingWaveDiscrete

@[expose] public section


/-!
# Unitary transport, including the full unbounded domain

The direction of the unitary is from the new representation to the
reference Hilbert space. Unitary changes preserve the adjoint, finite
eigenspaces and every enumeration of a fixed spectral window.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set

variable {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G ≃ₗᵢ[ℂ] H) (P : H →ₗ.[ℂ] H)

/-- The domain of the transported operator is exactly the preimage
of the original domain. -/
def transport : G →ₗ.[ℂ] G where
  domain := P.domain.comap U.toLinearEquiv.toLinearMap
  toFun := {
    toFun := fun x => U.symm (P ⟨U x,x.property⟩)
    map_add' := by
      intro x y
      simp only [Submodule.coe_add,map_add]
      exact congrArg U.symm (LinearPMap.map_add P ⟨U x,x.property⟩ ⟨U y,y.property⟩)
        |>.trans (map_add U.symm _ _)
    map_smul' := by
      intro c x
      simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply]
      exact congrArg U.symm (LinearPMap.map_smul P c ⟨U x,x.property⟩)
        |>.trans (map_smul U.symm _ _) }

@[simp] theorem transport_dom (x : G) : x ∈ (transport U P).domain ↔ U x ∈ P.domain :=
  Iff.rfl

theorem transport_apply (x : (transport U P).domain) :
    U (transport U P x) = P ⟨U x,x.property⟩ :=
  U.apply_symm_apply _

theorem transport_apply_of_eq (x : (transport U P).domain) (y : P.domain)
    (hy : U x = y) : U (transport U P x) = P y := by
  rw [transport_apply]
  exact congrArg (fun z : P.domain => P z) (Subtype.ext hy)

theorem transport_mem (x : G) (t : ℝ) :
    x ∈ eigenspace (transport U P) t ↔ U x ∈ eigenspace P t := by
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨hx,by rw [← transport_apply U P ⟨x,hx⟩,he,map_smul]⟩
  · rintro ⟨hx,he⟩
    refine ⟨hx,U.injective ?_⟩
    rw [transport_apply,map_smul,he]

def transport_equiv (t : ℝ) :
    eigenspace (transport U P) t ≃ₗ[ℂ] eigenspace P t :=
  U.toLinearEquiv.submoduleMap (eigenspace (transport U P) t) |>.trans
    (LinearEquiv.ofEq _ _ (by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (transport_mem U P _ _).mp hx
      intro hy
      exact ⟨U.symm y,(transport_mem U P _ _).mpr (by rwa [U.apply_symm_apply]),
        U.apply_symm_apply _⟩))

theorem transport_enumerates (I : Set ℝ) (X : Spectrum) :
    Enumerates (transport U P) I X ↔ Enumerates P I X := by
  unfold Enumerates
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  rw [(transport_equiv U P t).finrank_eq]
  exact and_congr_left' ⟨fun h => FiniteDimensional.of_injective _ (transport_equiv U P t).symm.injective,
    fun h => FiniteDimensional.of_injective _ (transport_equiv U P t).injective⟩

variable [CompleteSpace G] [CompleteSpace H] {P}

theorem transport_sa (hp : IsSelfAdjoint P) :
    IsSelfAdjoint (transport U P) := by
  let T := transport U P
  have hd : Dense (T.domain : Set G) := hp.dense_domain.preimage U.toHomeomorph.isOpenMap
  have hsym : P.IsFormalAdjoint P := by
    have h := LinearPMap.adjoint_isFormalAdjoint hp.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hp] at h
  have hs : T.IsFormalAdjoint T := by
    intro x y
    rw [← U.inner_map_map (T x),← U.inner_map_map (x : G),transport_apply,transport_apply]
    exact hsym ⟨_,x.property⟩ ⟨_,y.property⟩
  have hle := hs.le_adjoint hd
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm _ hle
  refine ⟨?_,fun _ _ hxy => (hle.2 hxy.symm).symm⟩
  intro x hx
  change U x ∈ P.domain
  rw [← LinearPMap.isSelfAdjoint_def.mp hp]
  refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨U (T.adjoint ⟨x,hx⟩),?_⟩
  intro y
  have hdom : U.symm y ∈ T.domain := by
    change U (U.symm y) ∈ P.domain
    rw [U.apply_symm_apply]
    exact y.property
  let z : T.domain := ⟨U.symm y,hdom⟩
  have hu : U (z : G) = y := U.apply_symm_apply _
  have h := LinearPMap.adjoint_isFormalAdjoint hd ⟨x,hx⟩ z
  rw [← hu,← transport_apply_of_eq U P z y hu,U.inner_map_map,U.inner_map_map]
  exact h

end BerryTabor.Toroidal
