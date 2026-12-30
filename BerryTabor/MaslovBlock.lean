module

public import BerryTabor.MaslovSylvester
public import BerryTabor.PhaseBridgeHessian

@[expose] public section


/-!
# Comparing the two-variable mixed Hessian with the one-shear Hessian

Eliminating the physical position by completing the square leaves a
scalar block (1/t−1/s)I and the stationary Hessian of the s-to-t
transition. Both s,t are positive and distinct. The inertia of the scalar
block exactly subtracts the free-shear signature.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix
open scoped Matrix RealInnerProductSpace
variable {s t : ℝ}

theorem complete_square {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : V →L[ℝ] V) (hs : 0 < s) (ht : 0 < t) (hne : t-s ≠ 0) (x w : V) :
    pair (PhaseBridge.block P s t (x,w)) (x,w) =
      (t⁻¹-s⁻¹) * ⟪x + (t/(s-t)) • w, x + (t/(s-t)) • w⟫ +
      ⟪P w + (t-s)⁻¹ • w, w⟫ := by
  change ⟪s⁻¹ • (w-x) - t⁻¹ • ((0:V)-x),x⟫ + ⟪P w - s⁻¹ • (w-x),w⟫ = _
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_zero_left, real_inner_comm w x]
  have hns : s-t ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hne).symm
  field_simp
  ring

theorem scalar_inertia (hs : 0 < s) (ht : 0 < t) (hne : t-s ≠ 0) :
    inertia (t⁻¹-s⁻¹) = -inertia (t-s) := by
  rcases hne.lt_or_gt with hp | hp
  · have hh := one_div_lt_one_div_of_lt ht (show t < s by linarith)
    rw [one_div, one_div] at hh
    rw [inertia, ite_eq_left (sub_pos.mpr hh), inertia, ite_eq_right hp.not_gt, neg_neg]
  · have hh := one_div_lt_one_div_of_lt hs (show s < t by linarith)
    rw [one_div, one_div] at hh
    rw [inertia, ite_eq_right (sub_neg.mpr hh).not_gt, inertia, ite_eq_left hp]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H A B : Matrix ι ι ℝ}
local notation "V" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.equiv ι ℝ

def pivot (c : ℝ) (h : H.IsHermitian) : (V × V) →ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun y := Sum.elim (e (y.1 + c • y.2)) (eigenRows h *ᵥ e y.2)
  map_add' y z := by
    funext j
    cases j <;> simp [smul_add, mulVec_add, add_assoc, add_left_comm]
  map_smul' a y := by
    funext j
    cases j <;> simp [mulVec_smul]
    ring

theorem pivot_injective (c : ℝ) (h : H.IsHermitian) : Function.Injective (pivot c h) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,w⟩ hw
  have he : eigenRows h *ᵥ e w = 0 := funext fun i => congrFun hw (Sum.inr i)
  have he' : e w = 0 := eigenRows_injective h (he.trans (mulVec_zero _).symm)
  have hx : e (x + c • w) = 0 := funext fun i => congrFun hw (Sum.inl i)
  rw [map_eq_zero_iff _ (e).injective] at he' hx
  subst w
  simp at hx
  exact Prod.ext hx rfl

def signs (s t : ℝ) (h : H.IsHermitian) : ι ⊕ ι → ℝ :=
  Sum.elim (fun _ => t⁻¹-s⁻¹) h.eigenvalues

theorem signs_sum (hs : 0 < s) (ht : 0 < t) (hne : t-s ≠ 0)
    (h : H.IsHermitian) :
    ∑ i, inertia (signs s t h i) = signature H - Fintype.card ι * inertia (t-s) := by
  rw [Fintype.sum_sum_type, spectral_signature h]
  simp only [signs, Sum.elim_inl, Sum.elim_inr, scalar_inertia hs ht hne,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  ring

theorem pivot_sum (s t : ℝ) (h : H.IsHermitian) (x w : V) :
    ∑ i, signs s t h i * (pivot (t/(s-t)) h (x,w) i)^2 =
      (t⁻¹-s⁻¹) * ⟪x + (t/(s-t)) • w, x + (t/(s-t)) • w⟫ + (H *ᵥ e w) ⬝ᵥ e w := by
  rw [Fintype.sum_sum_type, eigenRows_sum h]
  simp only [signs, Sum.elim_inl, Sum.elim_inr, pivot, LinearMap.coe_mk, AddHom.coe_mk,
    ← Finset.mul_sum, PiLp.inner_apply, Real.inner_apply, sq]
  rfl

variable {q p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

theorem mixed_pivot (hi : InverseAt q p s z y) (hs : 0 < s) (ht : 0 < t) (hne : t-s ≠ 0)
    (h : (shearHessian (angularJac q (z y)) (angularJac p (z y)) s t).IsHermitian)
    (x w : V) :
    pair (PhaseBridge.block (PhaseBridge.tangent p z y) s t (x,w)) (x,w) =
      ∑ i, signs s t h i * (pivot (t/(s-t)) h (x,w) i)^2 := by
  rw [complete_square _ hs ht hne, pivot_sum, shearHessian, add_mulVec, smul_mulVec,
    one_mulVec, graph_velocity hi, ← map_smul, ← map_add]
  simp only [PiLp.inner_apply, Real.inner_apply]
  rfl

end BerryTabor.Canonical.Maslov
