module

public import BerryTabor.CanonicalCrossKernel

@[expose] public section


/-!
Localized columns in arbitrary configuration coordinates.  Nothing requires
the two phases in a scalar product to be written in the same shear, or even
to be of sheared form. Only the image of the auxiliary critical set matters.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open Toroidal.FourierLocal

variable {d : ℕ} {X : Type} {L R : Set (E d)} {S T : Set X}
  {physical : E d × E d → X}

/-- The target covector is specified by its pairing with every tangent vector.
    Off the support of the amplitude, the phase is unconstrained. -/
structure Packet (physical : E d × E d → X) (L : Set (E d)) (S : Set X) where
  φ : Triple d → ℝ
  a : Input d → ℂ
  t : ℝ
  pos : 0 < t
  smooth : ContDiff ℝ ∞ φ
  regular : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  image : ∀ h x y I, (h,x,y,I) ∈ tsupport a → I ∈ L →
    (∀ v, fderiv ℝ φ (x,y,I) (0,v,0) = 0) →
    ∃ ξ, physical (x,ξ) ∈ S ∧ ∀ w, fderiv ℝ φ (x,y,I) (w,0,0) = ⟪ξ,w⟫

namespace Packet
variable (A : Packet physical L S) (B : Packet physical R T)

def emit (h : ℝ) (J x : E d) := ∫ y : E d, Left.wave A.φ A.a h (y,J) x

theorem emit_eq (h : ℝ) (J x : E d) :
    A.emit h J x = Left.packet (volume.prod (Measure.dirac J)) A.φ A.a h x := by
  let f (z : E d × E d) := Left.wave A.φ A.a h z x
  have hc : Continuous f := by
    have hc := A.regular.continuous
    have hd := A.smooth.continuous
    unfold f Left.wave Bilinear.oscillation
    fun_prop
  change _ = ∫ z, f z ∂volume.prod (Measure.dirac J)
  rw [Measure.prod_dirac,integral_map (by fun_prop) hc.aestronglyMeasurable]
  rfl

theorem mem (h : ℝ) (J : E d) : MemLp (A.emit h J) 2 volume := by
  rw [funext (A.emit_eq h J)]
  apply (smooth_packet _ A.smooth A.regular A.compact h).continuous.memLp_of_hasCompactSupport
  exact (A.compact.image (continuous_fst.comp continuous_snd)).of_isClosed_subset
    (isClosed_tsupport _) (support_packet _ _ A.compact h)

def col (h : ℝ) (J : E d) : PhysicalSpace d :=
  columnScale d A.t h • (A.mem h J).toLp _

def leftPhase (e : Split d) (u : Params L R) (v : E (d+(d+d))) : ℝ :=
  (2 * Real.pi) * A.φ ((e v).1,(e v).2.1,u.2.1.val)

def rightPhase (e : Split d) (u : Params L R) (v : E (d+(d+d))) : ℝ :=
  (2 * Real.pi) * B.φ ((e v).1,(e v).2.2,u.2.2.val)

theorem left_family (e : Split d) :
    Cube.Family (A.leftPhase (R := R) e) := by
  have hs : ContDiff ℝ ∞ (fun w : Triple d => (2 * Real.pi) * A.φ w) :=
    contDiff_const.mul A.smooth
  apply (Cube.Family.constant hs).comp
  exact (Cube.Family.constant e.contDiff.fst).prodMk
    ((Cube.Family.constant e.contDiff.snd.fst).prodMk
      (Cube.Family.param (u := fun u : Params L R => u.2.1.val) (by fun_prop)))

theorem right_family (e : Split d) :
    Cube.Family (B.rightPhase (L := L) e) := by
  have hs : ContDiff ℝ ∞ (fun w : Triple d => (2 * Real.pi) * B.φ w) :=
    contDiff_const.mul B.smooth
  apply (Cube.Family.constant hs).comp
  exact (Cube.Family.constant e.contDiff.fst).prodMk
    ((Cube.Family.constant e.contDiff.snd.snd).prodMk
      (Cube.Family.param (u := fun u : Params L R => u.2.2.val) (by fun_prop)))

theorem left_deriv (e : Split d) (u : Params L R) (v w : E (d+(d+d))) :
    fderiv ℝ (A.leftPhase e u) v w = (2 * Real.pi) *
      fderiv ℝ A.φ ((e v).1,(e v).2.1,u.2.1.val) ((e w).1,(e w).2.1,0) := by
  let f (z : E (d+(d+d))) := ((e z).1,(e z).2.1,u.2.1.val)
  have he : HasFDerivAt e e.toContinuousLinearMap v := e.toContinuousLinearMap.hasFDerivAt
  have hf := he.fst.prodMk (he.snd.fst.prodMk (hasFDerivAt_const u.2.1.val v))
  have hg := (A.smooth.differentiable (by simp) (f v)).hasFDerivAt
  have hh := (HasFDerivAt.comp (f := f) v hg hf).const_mul (2 * Real.pi)
  rw [show fderiv ℝ (A.leftPhase e u) v = _ from hh.fderiv]
  rfl

theorem right_deriv (e : Split d) (u : Params L R) (v w : E (d+(d+d))) :
    fderiv ℝ (B.rightPhase e u) v w = (2 * Real.pi) *
      fderiv ℝ B.φ ((e v).1,(e v).2.2,u.2.2.val) ((e w).1,(e w).2.2,0) := by
  let f (z : E (d+(d+d))) := ((e z).1,(e z).2.2,u.2.2.val)
  have he : HasFDerivAt e e.toContinuousLinearMap v := e.toContinuousLinearMap.hasFDerivAt
  have hf := he.fst.prodMk (he.snd.snd.prodMk (hasFDerivAt_const u.2.2.val v))
  have hg := (B.smooth.differentiable (by simp) (f v)).hasFDerivAt
  have hh := (HasFDerivAt.comp (f := f) v hg hf).const_mul (2 * Real.pi)
  rw [show fderiv ℝ (B.rightPhase e u) v = _ from hh.fderiv]
  rfl

def interaction (e : Split d) (hL : IsCompact L) (hR : IsCompact R) :
    Nonstationary.Interaction S T where
  m := d+(d+d)
  Z := Params L R
  topology := inferInstance
  left := A.leftPhase e
  right := B.rightPhase e
  amplitude := amp e A.a B.a
  smooth_left := A.left_family e
  smooth_right := B.right_family e
  smooth_amplitude := amp_family e A.regular B.regular
  compact := amp_compact e hL hR A.compact B.compact
  leftAux := auxL e
  rightAux := auxR e
  physical v ℓ := physical (readout e v ℓ)
  left_inactive u v w hw := by
    obtain ⟨y,rfl⟩ := hw
    rw [A.left_deriv,ContinuousLinearEquiv.apply_symm_apply]
    exact (congrArg ((2 * Real.pi) * ·) (map_zero _)).trans (mul_zero _)
  right_inactive u v w hw := by
    obtain ⟨y,rfl⟩ := hw
    rw [B.right_deriv,ContinuousLinearEquiv.apply_symm_apply]
    exact (congrArg ((2 * Real.pi) * ·) (map_zero _)).trans (mul_zero _)
  left_graph u v hv hd := by
    obtain ⟨ξ,hξ,he⟩ := A.image _ _ _ _ (amp_tsupport e hv).1 u.2.1.property (by
      intro y
      have hy := hd (e.symm (0,y,0)) ⟨y,rfl⟩
      rw [A.left_deriv,ContinuousLinearEquiv.apply_symm_apply] at hy
      exact (mul_eq_zero.mp hy).resolve_left (by positivity))
    rw [readout_eq e v _ (x := (e v).1) (ξ := ξ) rfl (by
      intro w
      rw [A.left_deriv,ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg ((2 * Real.pi) * ·) (he w))]
    exact hξ
  right_graph u v hv hd := by
    obtain ⟨ξ,hξ,he⟩ := B.image _ _ _ _ (amp_tsupport e hv).2 u.2.2.property (by
      intro y
      have hy := hd (e.symm (0,0,y)) ⟨y,rfl⟩
      rw [B.right_deriv,ContinuousLinearEquiv.apply_symm_apply] at hy
      exact (mul_eq_zero.mp hy).resolve_left (by positivity))
    rw [readout_eq e v _ (x := (e v).1) (ξ := ξ) rfl (by
      intro w
      rw [B.right_deriv,ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg ((2 * Real.pi) * ·) (he w))]
    exact hξ

end Packet
end BerryTabor.Canonical.Transport
