module

public import BerryTabor.PhaseBridgeDet

@[expose] public section


/-! # Two maximal semidefinite test planes for the mixed Hessian -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open scoped RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def quad (P : V →L[ℝ] V) (s t : ℝ) (v : V × V) := pair (block P s t v) v

def ray (s t : ℝ) : V →ₗ[ℝ] V × V :=
  (t • LinearMap.id).prod ((t-s) • LinearMap.id)

theorem ray_injective (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Function.Injective (ray (V := V) s t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : t • x = 0 := congrArg Prod.fst hx
  exact (smul_eq_zero.mp he).resolve_left ht.ne'

theorem axis_value (P : V →L[ℝ] V) (s t : ℝ) (v : V) :
    quad P s t (v,0) = (t⁻¹-s⁻¹) * ‖v‖^2 := by
  rw [quad,pair_apply,inner_zero_right,add_zero]
  change ⟪s⁻¹ • ((0:V)-v) - t⁻¹ • ((0:V)-v),v⟫ = _
  rw [zero_sub,smul_neg,smul_neg,inner_sub_left,inner_neg_left,inner_neg_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

theorem ray_value (P : V →L[ℝ] V) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (v : V) :
    quad P s t (ray s t v) = (t-s) * ⟪transition P s t v,v⟫ := by
  have h₁ : s⁻¹ • ((t-s) • v - t • v) = -v := by
    rw [sub_smul,sub_right_comm,sub_self,zero_sub,smul_neg,inv_smul_smul₀ hs.ne']
  have h₂ : t⁻¹ • ((0:V)-t • v) = -v := by
    rw [zero_sub,smul_neg,inv_smul_smul₀ ht.ne']
  change ⟪s⁻¹ • ((t-s) • v - t • v) - t⁻¹ • ((0:V)-t • v),t • v⟫ +
    ⟪P ((t-s) • v) - s⁻¹ • ((t-s) • v - t • v),(t-s) • v⟫ =
    (t-s) * ⟪v + (t-s) • P v,v⟫
  rw [h₁,h₂,sub_self,inner_zero_left,zero_add,map_smul,sub_neg_eq_add,add_comm
    ((t-s) • P v),real_inner_smul_right]

theorem planes (P : V →L[ℝ] V) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : ∀ v, 0 ≤ ⟪transition P s t v,v⟫) :
    ∃ B C : V →ₗ[ℝ] V × V, Function.Injective B ∧ Function.Injective C ∧
      (∀ x, 0 ≤ quad P s t (B x)) ∧ (∀ x, quad P s t (C x) ≤ 0) := by
  let L := LinearMap.inl ℝ V V
  have hi : Function.Injective L := fun x y h => congrArg Prod.fst h
  rcases le_total s t with h|h
  · refine ⟨ray s t,L,ray_injective s ht,hi,fun x => ?_,fun x => ?_⟩
    · rw [ray_value P hs ht]
      exact mul_nonneg (sub_nonneg.mpr h) (hp x)
    · change quad P s t (x,0) ≤ 0
      rw [axis_value]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((inv_le_inv₀ ht hs).mpr h)) (sq_nonneg _)
  · refine ⟨L,ray s t,hi,ray_injective s ht,fun x => ?_,fun x => ?_⟩
    · change 0 ≤ quad P s t (x,0)
      rw [axis_value]
      exact mul_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hs ht).mpr h)) (sq_nonneg _)
    · rw [ray_value P hs ht]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hp x)

end BerryTabor.Canonical.PhaseBridge
