module

public import BerryTabor.PhaseBridgeRatio
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section


/-! # Positivity of the projection transition along a regular shear segment -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def RegularPath (q p : V × V → V) (x : V × V) (s t : ℝ) : Prop :=
  ∀ c ∈ Icc (0:ℝ) 1, Function.Injective (jac q p (s + c * (t-s)) x)

variable {q p : V × V → V} {s t : ℝ} {a : V × V}
    {z : V × V → V × V}

theorem tangent_symmetric (h : InverseAt q p s z a) (x y : V) :
    ⟪tangent p z a x,y⟫ = ⟪x,tangent p z a y⟫ := by
  have he := h.closed (x,0) (y,0)
  rw [h.dual,h.dual,inner_zero_right,inner_zero_right,add_zero,add_zero] at he
  rw [real_inner_comm (tangent p z a y) x]
  exact he

theorem transition_symmetric (h : InverseAt q p s z a) (t : ℝ) :
    (transition (tangent p z a) s t).toLinearMap.IsSymmetric := by
  intro x y
  let P := tangent p z a
  change ⟪x + (t-s) • P x,y⟫ = ⟪x,y + (t-s) • P y⟫
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    tangent_symmetric h]

theorem transition_injective (h : InverseAt q p s z a)
    (ht : Function.Injective (jac q p t (z a))) :
    Function.Injective (transition (tangent p z a) s t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hm : fderiv ℝ z a (v,0) = 0 := by
    apply ht
    rw [change_projection h t,map_zero]
    exact Prod.ext hv rfl
  have he : jac q p s (z a) (fderiv ℝ z a (v,0)) = (v,0) := h.2.2.2 (v,0)
  rw [hm,map_zero] at he
  exact (congrArg Prod.fst he).symm

theorem transition_eigenvalue (h : InverseAt q p s z a)
    (hp : RegularPath q p (z a) s t) (v : V) (hv : v ≠ 0) (μ : ℝ)
    (he : transition (tangent p z a) s t v = μ • v) : 0 < μ := by
  by_contra! hle
  let c := (1-μ)⁻¹
  have hh : 0 < 1-μ := by linarith
  have hc : c ∈ Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr hh).le,(inv_le_one₀ hh).mpr (by linarith)⟩
  apply hv
  apply transition_injective h (hp c hc)
  let P := tangent p z a
  have hx : (t-s) • P v = μ • v - v := by
    change v + (t-s) • P v = μ • v at he
    rw [← he,add_sub_cancel_left]
  rw [map_zero]
  change v + (s + c * (t-s) - s) • P v = 0
  rw [add_sub_cancel_left,mul_smul,hx]
  have hw : μ • v - v = -((1-μ) • v) := by rw [sub_smul,one_smul,neg_sub]
  rw [hw,smul_neg,inv_smul_smul₀ hh.ne',add_neg_cancel]

theorem transition_nonnegative [FiniteDimensional ℝ V] (h : InverseAt q p s z a)
    (hp : RegularPath q p (z a) s t) (x : V) :
    0 ≤ ⟪transition (tangent p z a) s t x,x⟫ := by
  let T := (transition (tangent p z a) s t).toLinearMap
  have ht : T.IsSymmetric := transition_symmetric h t
  let b := ht.eigenvectorBasis rfl
  have he (i) : 0 < ht.eigenvalues rfl i :=
    transition_eigenvalue h hp (b i) (ht.hasEigenvector_eigenvectorBasis rfl i).2 _
      (ht.apply_eigenvectorBasis rfl i)
  change 0 ≤ ⟪T x,x⟫
  rw [← b.repr.inner_map_map (T x) x,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  apply Finset.sum_nonneg
  intro i _
  simp only [Pi.star_apply,star_trivial]
  rw [ht.eigenvectorBasis_apply_self_apply rfl x i]
  have hi := he i
  change 0 ≤ b.repr x i * (ht.eigenvalues rfl i * b.repr x i)
  nlinarith only [mul_nonneg hi.le (sq_nonneg (b.repr x i))]

end BerryTabor.Canonical.PhaseBridge
