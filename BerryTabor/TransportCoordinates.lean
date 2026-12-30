module

public import BerryTabor.CanonicalCritical
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section


/-! # Transport of a generating phase through a nonlinear configuration map

No invertibility of the projection of the Lagrangian to the base is needed.
The map f goes from the measuring chart to the chart of the original column.
Smooth extensions need only agree where the local cutoff is nonzero.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def change (f : V → V) (w : V × V × V) := (f w.1,w.2)

def moved (f : V → V) (S : V × V → ℝ) (t : ℝ) := phase S t ∘ change f

def covector [CompleteSpace V] (f : V → V) (x ξ : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    (((InnerProductSpace.toDual ℝ V) ξ).comp (fderiv ℝ f x))

theorem covector_apply [CompleteSpace V] (f : V → V) (x ξ u : V) :
    ⟪covector f x ξ,u⟫ = ⟪ξ,fderiv ℝ f x u⟫ := by
  change (InnerProductSpace.toDual ℝ V (covector f x ξ)) u = _
  rw [covector,LinearIsometryEquiv.apply_symm_apply]
  rfl

variable {f : V → V} {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}
  {S : V × V → ℝ}

theorem moved_smooth (hf : ContDiff ℝ ∞ f) (hS : ContDiff ℝ ∞ S) (t : ℝ) :
    ContDiff ℝ ∞ (moved f S t) := by
  unfold moved change phase
  apply ContDiff.comp _ ((hf.comp contDiff_fst).prodMk contDiff_snd)
  apply (hS.comp contDiff_snd).sub
  exact contDiff_const.mul ((contDiff_snd.fst.sub contDiff_fst).inner ℝ
    (contDiff_snd.fst.sub contDiff_fst))

theorem moved_differential (hf : ContDiff ℝ ∞ f) (hg : GeneratedAt q p t z S y)
    (x : V) (v : V × V × V) :
    fderiv ℝ (moved f S t) (x,y) v =
    fderiv ℝ (phase S t) (f x,y) (fderiv ℝ f x v.1,v.2) := by
  have hd := (hf.differentiable (by simp) x).hasFDerivAt
  have h1 := (HasFDerivAt.comp (f := Prod.fst) (x,y) hd (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,y)))).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
  have h2 := ((hg.smooth (f x)).differentiableAt (by simp)).hasFDerivAt
  have h3 := HasFDerivAt.comp (f := change f) (x,y) h2 h1
  rw [moved,h3.fderiv]
  rfl

theorem moved_critical [CompleteSpace V] (hf : ContDiff ℝ ∞ f)
    (hg : GeneratedAt q p t z S y) (ht : t ≠ 0) (x : V)
    (h : ∀ v, fderiv ℝ (moved f S t) (x,y) (0,v,0) = 0) :
    f x = q (z y) ∧ ∀ w, fderiv ℝ (moved f S t) (x,y) (w,0,0) =
      ⟪covector f x (p (z y)),w⟫ := by
  have hx : f x = q (z y) := (hg.stationary ht (f x)).mp (by
    intro v
    simpa only [moved_differential hf hg,map_zero] using h v)
  refine ⟨hx,fun w => ?_⟩
  rw [moved_differential hf hg,hx,hg.graph ht,covector_apply]
  simp

/-- A compact base cutoff keeps the pullback compact even for a nonproper
    extension of a local change of coordinates. -/
def movedAmplitude (f : V → V) (c : V → ℂ) (a : ℝ × V × V × V → ℂ)
    (w : ℝ × V × V × V) := c w.2.1 * a (w.1,change f w.2)

variable {c : V → ℂ} {a : ℝ × V × V × V → ℂ}

omit [InnerProductSpace ℝ V] in
theorem amplitude_support (hf : Continuous f) {w : ℝ × V × V × V}
    (hw : w ∈ tsupport (movedAmplitude f c a)) :
    w.2.1 ∈ tsupport c ∧ (w.1,change f w.2) ∈ tsupport a := by
  let U := fun w : ℝ × V × V × V => (w.1,change f w.2)
  have hc : IsClosed ((fun w : ℝ × V × V × V => w.2.1) ⁻¹' tsupport c ∩ U ⁻¹' tsupport a) :=
    ((isClosed_tsupport _).preimage (by fun_prop)).inter
      ((isClosed_tsupport _).preimage (by unfold U change; fun_prop))
  refine closure_minimal ?_ hc hw
  intro u hu
  change c u.2.1 * a (U u) ≠ 0 at hu
  exact ⟨subset_closure (left_ne_zero_of_mul hu),subset_closure (right_ne_zero_of_mul hu)⟩

omit [InnerProductSpace ℝ V] in
theorem amplitude_compact (hf : Continuous f)
    (hc : HasCompactSupport c) (ha : HasCompactSupport a) :
    HasCompactSupport (movedAmplitude f c a) := by
  let g (w : V × (ℝ × V × V × V)) := (w.2.1,w.1,w.2.2.2)
  refine HasCompactSupport.of_support_subset_isCompact
    ((hc.prod ha).image (show Continuous g by unfold g; fun_prop)) ?_
  intro w hw
  exact ⟨(w.2.1,w.1,change f w.2),amplitude_support hf (subset_closure hw),rfl⟩

end BerryTabor.Canonical.Transport
