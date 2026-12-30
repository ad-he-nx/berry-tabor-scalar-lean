module

public import BerryTabor.RareRapidUnitary
public import BerryTabor.MatchingWaveTransport

@[expose] public section


/-!
# Local comparison with an exact unitary change of representation
-/

noncomputable section

namespace BerryTabor.Symbol

open Filter Topology Toroidal

variable {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {A Q T : Family (Operators F)} {d : ℕ} {P : ℝ → F →ₗ.[ℂ] F}

theorem identify_gram (U : G ≃ₗᵢ[ℂ] F) (A B : Operators F) :
    (ContinuousLinearMap.adjoint ((identify U.symm).comp A)).comp
      ((identify U.symm).comp B) = (ContinuousLinearMap.adjoint A).comp B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left]
  exact U.symm.inner_map_map _ _

theorem MapEstimate.of_unitary (U : ℝ → G ≃ₗᵢ[ℂ] F)
    (hr : ∀ h x, A h x ∈ (P h).domain)
    (he : ∀ h x, P h ⟨A h x,hr h x⟩ = T h x)
    (ht : Remainder (order d) (T-Q*A)) :
    MapEstimate d (fun h => transport (U h) (P h)) Q A (fun h => identify (U h).symm) := by
  obtain ⟨C,hC,h⟩ := ht
  refine ⟨1,C,0,zero_le_one,hC,le_rfl,?_⟩
  filter_upwards [h] with t hh
  let V := U t
  let L := (identify V.symm).comp (T t)
  have hdom (x : F) : identify V.symm (A t x) ∈ (transport V (P t)).domain := by
    change V.symm (A t x) ∈ _
    rw [transport_dom,V.apply_symm_apply]
    exact hr t x
  refine ⟨⟨identify V.symm,L,identify_bound _,hdom,?_,?_,?_⟩,rfl⟩
  · intro x
    apply V.injective
    rw [transport_apply_of_eq V (P t) _ ⟨A t x,hr t x⟩ (V.apply_symm_apply _),he]
    exact (V.apply_symm_apply _).symm
  · rw [identify_gram,sub_self,norm_zero,zero_mul]
  have hid : L - (identify V.symm).comp ((Q t).comp (A t)) =
      (identify V.symm).comp ((T-Q*A) t) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [L,sub_apply,ContinuousLinearMap.comp_apply,Pi.sub_apply,Pi.mul_apply,map_sub]
    rfl
  rw [hid]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (identify_bound _)).trans hh)

end BerryTabor.Symbol
