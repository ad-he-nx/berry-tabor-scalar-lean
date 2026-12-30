module

public import BerryTabor.TransportCoordinates
public import BerryTabor.PhaseBridgeHessian

@[expose] public section


/-!
# A change of shear and of nonlinear configuration coordinates

The second generating function uses the position f(x) and a different
mixed coordinate w. The first mixed position y is held fixed. This
works at a caustic of either configuration projection.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def jointPhase (f : V → V) (S : V × V → ℝ) (s t : ℝ) (y I : V) (b : V × V) :=
  phase S s (f b.1,b.2,I) + (2*t)⁻¹ * ⟪y-b.1,y-b.1⟫

variable {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {f : V → V}
    {z : V × V → V × V} {S : V × V → ℝ} {y I x w : V}

theorem joint_smooth (hf : ContDiff ℝ ∞ f) (hS : ContDiff ℝ ∞ S)
    (s t : ℝ) (y I : V) : ContDiff ℝ ∞ (jointPhase f S s t y I) := by
  apply ContDiff.add
  · exact (moved_smooth hf hS s).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  · exact contDiff_const.mul ((contDiff_const.sub contDiff_fst).inner ℝ
      (contDiff_const.sub contDiff_fst))

theorem joint_diff (hf : ContDiff ℝ ∞ f) (hg : GeneratedAt Q P s z S (w,I))
    (t : ℝ) (x y u v : V) :
    fderiv ℝ (jointPhase f S s t y I) (x,w) (u,v) =
      ⟪momentum s (f x,w,I),fderiv ℝ f x u⟫ +
      ⟪auxiliary P s z (f x,w,I),v⟫ - t⁻¹ * ⟪y-x,u⟫ := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := (x,w))
  have hw := hasFDerivAt_snd (𝕜 := ℝ) (p := (x,w))
  have hi := ((hf.differentiable (by simp) x).hasFDerivAt.comp (x,w) hx).prodMk
    (hw.prodMk (hasFDerivAt_const I (x,w)))
  have hd := HasFDerivAt.comp (f := fun b : V × V => (f b.1,b.2,I)) (x,w)
    ((hg.smooth (f x)).differentiableAt (by simp)).hasFDerivAt hi
  have he := (hasFDerivAt_const y (x,w) (𝕜 := ℝ)).sub hx
  have hh := hd.add ((he.inner ℝ he).const_mul ((2*t)⁻¹))
  rw [show fderiv ℝ (jointPhase f S s t y I) (x,w) = _ from hh.fderiv]
  change fderiv ℝ (phase S s) (f x,w,I) (fderiv ℝ f x u,v,0) +
    (2*t)⁻¹ * (⟪y-x,(0:V)-u⟫ + ⟪(0:V)-u,y-x⟫) = _
  rw [hg.differential,real_inner_comm (y-x) ((0:V)-u)]
  simp only [inner_zero_right,zero_sub,inner_neg_right,mul_inv_rev]
  ring

/-- Cotangent lift, in a form that does not choose an inverse transpose. -/
def Related (q p Q P : V × V → V) (f : V → V) (r : V × V) : Prop :=
  f (q r) = Q r ∧ ∀ u, ⟪P r,fderiv ℝ f (q r) u⟫ = ⟪p r,u⟫

theorem vertical (hf : ContDiff ℝ ∞ f) (hg : GeneratedAt Q P s z S (w,I)) (hs : s ≠ 0)
    (hr : Related q p Q P f (z (w,I))) (t : ℝ) (x y v : V) :
    fderiv ℝ (jointPhase f S s t y I) (x,w) (0,v) =
      s⁻¹ * ⟪f x - f (q (z (w,I))),v⟫ := by
  rw [joint_diff hf hg,hg.auxiliary_eq hs,hr.1]
  simp [real_inner_smul_left]

theorem horizontal (hf : ContDiff ℝ ∞ f) (hg : GeneratedAt Q P s z S (w,I))
    (hs : s ≠ 0) (ht : t ≠ 0) (hr : Related q p Q P f (z (w,I))) (y u : V) :
    fderiv ℝ (jointPhase f S s t y I) (q (z (w,I)),w) (u,0) =
      t⁻¹ * ⟪(project q p t (z (w,I))).1 - y,u⟫ := by
  have he : momentum s (f (q (z (w,I))),w,I) = P (z (w,I)) := by
    have hz := hg.auxiliary_eq hs (f (q (z (w,I))))
    rw [hr.1,sub_self,smul_zero] at hz
    rw [hr.1]
    exact (sub_eq_zero.mp hz).symm
  rw [joint_diff hf hg,he,hr.2]
  simp only [inner_zero_right,project,inner_sub_left,inner_add_left,real_inner_smul_left]
  field_simp
  ring

end BerryTabor.Canonical.Transport
