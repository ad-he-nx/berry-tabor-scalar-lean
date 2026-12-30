module

public import BerryTabor.MaslovCanonical
public import BerryTabor.MaslovTransport
public import BerryTabor.CanonicalPhase

@[expose] public section


/-!
# Hessian in a change of shear

Sending the t projection to the s projection adds the free quadratic
phase |η-X|²/(2(s-t)) to the generating function, with η the t coordinate
and X the s coordinate. At the critical point the Hessian in η has
matrix B(A+tB)⁻¹ + (s-t)⁻¹ I. This identifies the matrix whose signature
occurs in the shear transition formula.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Filter Topology
open scoped Matrix RealInnerProductSpace ContDiff

section Derivative

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p : V × V → V} {t s : ℝ} {S : V × V → ℝ}
    {z : V × V → V × V} {y : V × V}

def transition (S : V × V → ℝ) (t s : ℝ) (X : V) (y : V × V) : ℝ :=
  S y + (s-t)⁻¹ / 2 * ⟪y.1-X,y.1-X⟫

def correction (t s : ℝ) (X : V) (y : V × V) :=
  pair ((s-t)⁻¹ • (y.1-X), (0:V))

theorem transition_differential (h : GeneratedAt q p t z S y) (X : V) (s : ℝ) :
    fderiv ℝ (transition S t s X) y = form p z y + correction t s X y := by
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub_const X
  have hd := h.2.2.add ((ha.inner ℝ ha).const_mul ((s-t)⁻¹/2))
  rw [show fderiv ℝ (transition S t s X) y = _ from hd.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change form p z y u + (s-t)⁻¹/2 * (⟪y.1-X,u.1⟫ + ⟪u.1,y.1-X⟫) =
    form p z y u + (⟪(s-t)⁻¹ • (y.1-X),u.1⟫ + ⟪(0:V),u.2⟫)
  rw [real_inner_smul_left, real_inner_comm u.1, inner_zero_left]
  ring

theorem transition_critical (h : GeneratedAt q p t z S y) (hne : s-t ≠ 0) (v : V) :
    fderiv ℝ (transition S t s (project q p s (z y)).1) y (v,0) = 0 := by
  have he : (project q p s (z y)).1 = y.1 + (s-t) • p (z y) := by
    have hu : q (z y) + t • p (z y) = y.1 := congrArg Prod.fst h.1.2.2.1
    rw [← hu, project, sub_smul]
    simp [add_assoc]
  rw [transition_differential h, he, _root_.add_apply, correction,
    form, pair_apply, pair_apply]
  simp only [inner_zero_right, add_zero, sub_add_cancel_left, smul_neg,
    inv_smul_smul₀ hne, inner_neg_left, add_neg_cancel]

theorem transition_second (h : ∀ᶠ w in 𝓝 y, GeneratedAt q p t z S w)
    (X : V) (s : ℝ) (v w : V) :
    fderiv ℝ (fderiv ℝ (transition S t s X)) y (v,0) (w,0) =
      ⟪fderiv ℝ p (z y) (fderiv ℝ z y (v,0)) + (s-t)⁻¹ • v, w⟫ := by
  have hi := h.self_of_nhds.1
  have he : fderiv ℝ (transition S t s X) =ᶠ[𝓝 y]
      fun r => form p z r + correction t s X r :=
    h.mono (fun _ hw => transition_differential hw X s)
  have hc := (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub_const X).const_smul
    ((s-t)⁻¹)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0:V) y)
  have hl : HasFDerivAt (fun w : V × V => pair w) pair ((s-t)⁻¹ • (y.1-X), (0:V)) :=
    ContinuousLinearMap.hasFDerivAt _
  have hd := ((hi.smooth.differentiableAt (by simp)).hasFDerivAt).add (hl.comp y hc)
  rw [he.fderiv_eq, show fderiv ℝ (fun r => form p z r + correction t s X r) y = _ from hd.fderiv]
  change fderiv ℝ (form p z) y (v,0) (w,0) + pair ((s-t)⁻¹ • v, (0:V)) (w,0) = _
  rw [hi.dual, pair_apply, inner_add_left]
  simp

end Derivative

section Matrices
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.equiv ι ℝ
variable {q p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {t s : ℝ}
    {S : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}

def angularJac (q : V × V → V) (x : V × V) := angular (fderiv ℝ q x)

theorem projection_inverse (h : InverseAt q p t z y) (v : V) :
    (angularJac q (z y) + t • angularJac p (z y)) *ᵥ e (fderiv ℝ z y (v,0)).1 = e v := by
  have he := h.2.2.2 (v,0)
  rw [mixed_apply] at he
  have hz : ((fderiv ℝ z y (v,0)).1, (0:V)) = fderiv ℝ z y (v,0) :=
    Prod.ext rfl (congrArg Prod.snd he).symm
  rw [add_mulVec, smul_mulVec, angularJac, angularJac, angular_apply, angular_apply,
    ContinuousLinearEquiv.symm_apply_apply, hz, ← map_smul, ← map_add]
  exact congrArg e (congrArg Prod.fst he)

theorem projection_regular (h : InverseAt q p t z y) :
    (angularJac q (z y) + t • angularJac p (z y)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  intro v
  exact ⟨_, (projection_inverse h ((e).symm v)).trans ((e).apply_symm_apply v)⟩

theorem graph_velocity (h : InverseAt q p t z y) (v : V) :
    slope (angularJac q (z y)) (angularJac p (z y)) t *ᵥ e v =
      e (fderiv ℝ p (z y) (fderiv ℝ z y (v,0))) := by
  have he := h.2.2.2 (v,0)
  rw [mixed_apply] at he
  have hz : ((fderiv ℝ z y (v,0)).1, (0:V)) = fderiv ℝ z y (v,0) :=
    Prod.ext rfl (congrArg Prod.snd he).symm
  rw [← projection_inverse h v, mulVec_mulVec, slope, Matrix.nonsing_inv_mul_cancel_right _ _
    (isUnit_iff_ne_zero.mpr (projection_regular h)), angularJac, angular_apply,
    ContinuousLinearEquiv.symm_apply_apply, hz]

def shearHessian (A B : Matrix ι ι ℝ) (t s : ℝ) :=
  slope A B t + (s-t)⁻¹ • (1 : Matrix ι ι ℝ)

theorem hessian_matrix (h : ∀ᶠ w in 𝓝 y, GeneratedAt q p t z S w)
    (X : V) (s : ℝ) (v w : V) :
    fderiv ℝ (fderiv ℝ (transition S t s X)) y (v,0) (w,0) =
    (shearHessian (angularJac q (z y)) (angularJac p (z y)) t s *ᵥ e v) ⬝ᵥ e w := by
  rw [transition_second h, shearHessian, add_mulVec, smul_mulVec, one_mulVec,
    graph_velocity h.self_of_nhds.1, ← map_smul, ← map_add]
  simp only [PiLp.inner_apply, Real.inner_apply]
  rfl

end Matrices
end BerryTabor.Canonical.Maslov
