module

public import BerryTabor.TransverseCenter
public import BerryTabor.PhaseBridgeRatio
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section


/-!
# Two orthogonal subspaces of the nonlinear comparison Hessian

The first is the graph of the derivative of the physical configuration
along the invariant leaf, with second component the right mixed variable.
The second is purely vertical. Their dimensions remain fixed across
caustics. Their intersection is allowed to be nonzero.
-/

noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def angle (a : V × V) (x : V) := a + (x,0)

omit [InnerProductSpace ℝ V] in
theorem angle_zero (a : V × V) : angle a 0 = a := by simp [angle]

theorem angle_diff (a : V × V) :
    HasFDerivAt (angle a) (ContinuousLinearMap.inl ℝ V V) 0 :=
  ((ContinuousLinearMap.inl ℝ V V).hasFDerivAt).const_add a

def axis (q : V × V → V) (a : V × V) :=
  (fderiv ℝ q a).comp (ContinuousLinearMap.inl ℝ V V)

def axisAt (q p : V × V → V) (t : ℝ) (a : V × V) :=
  axis q a + t • axis p a

def foot (q p : V × V → V) (t : ℝ) (a : V × V) (x : V) :=
  (project q p t (angle a x)).1

def contact (q p : V × V → V) (t : ℝ) (a : V × V) : QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ
    (fun x y : V => t⁻¹ * ⟪axisAt q p t a x,axis q a y⟫)
    (by intros; rw [map_add,inner_add_left,mul_add])
    (by intros; rw [map_smul,real_inner_smul_left,smul_eq_mul,mul_left_comm])
    (by intros; rw [map_add,inner_add_right,mul_add])
    (by intros; rw [map_smul,real_inner_smul_right,smul_eq_mul,mul_left_comm]))

def graph (q Q P : V × V → V) (s : ℝ) (a : V × V) :=
  ((axis q a).prod (axisAt Q P s a)).toLinearMap

def upright (Q P : V × V → V) (s : ℝ) (a : V × V) :=
  ((0 : V →L[ℝ] V).prod (axisAt Q P s a)).toLinearMap

variable {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {F : V → V}

theorem axis_diff (hq : ContDiffAt ℝ ∞ q a) :
    HasFDerivAt (q ∘ angle a) (axis q a) 0 := by
  have ha := (hq.differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt q (fderiv ℝ q a) (angle a 0) := by rwa [angle_zero]
  exact hb.comp 0 (angle_diff a)

theorem foot_diff (h : CanonicalAt q p a) (t : ℝ) :
    HasFDerivAt (foot q p t a) (axisAt q p t a) 0 :=
  (axis_diff h.1).add ((axis_diff h.2.1).const_smul t)

theorem canonical (G : Generator q p a t) : CanonicalAt q p a := by
  have h := G.target.self_of_nhds.1.2.1
  rwa [G.source.self_of_nhds] at h

theorem axis_injective [FiniteDimensional ℝ V] (G : Generator q p a t) :
    Function.Injective (axisAt q p t a) := by
  have h := PhaseBridge.mixed_injective G.target.self_of_nhds.1
  rw [G.source.self_of_nhds] at h
  intro u v he
  have hh : PhaseBridge.jac q p t a (u,0) = PhaseBridge.jac q p t a (v,0) := Prod.ext he rfl
  exact congrArg Prod.fst (h hh)

theorem along {Φ : V × V → ℝ} {γ : V → V × V} {ξ : V → V}
    {L : V →L[ℝ] V × V} {M : V →L[ℝ] V} {c : ℝ} {x : V × V}
    (hΦ : ContDiff ℝ ∞ Φ) (hγ : HasFDerivAt γ L 0) (hx : γ 0 = x)
    (hξ : HasFDerivAt ξ M 0) (v : V × V) (u : V)
    (he : ∀ᶠ r in 𝓝 0, fderiv ℝ Φ (γ r) v = c * ⟪ξ r,u⟫) (b : V) :
    fderiv ℝ (fderiv ℝ Φ) x (L b) v = c * ⟪M b,u⟫ := by
  have hd := ((hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (γ 0)).hasFDerivAt
  have hf := (hd.comp 0 hγ).clm_apply (hasFDerivAt_const (𝕜 := ℝ) v 0)
  have hg := (hξ.inner ℝ (hasFDerivAt_const (𝕜 := ℝ) u 0)).const_mul c
  have hh := DFunLike.congr_fun (hf.unique (hg.congr_of_eventuallyEq he)) b
  change fderiv ℝ Φ (γ 0) 0 + fderiv ℝ (fderiv ℝ Φ) (γ 0) (L b) v =
    c * (⟪ξ 0,0⟫ + ⟪M b,u⟫) at hh
  rwa [hx,map_zero,zero_add,inner_zero_right,zero_add] at hh

end BerryTabor.Canonical.Transport.Inertia
