module

public import BerryTabor.TransverseRegular
public import BerryTabor.PhaseBridgeRatio

@[expose] public section


/-! # The angular transition determinant between two mixed projections -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (jac det_triangular det_comp right_inverse)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q p Q P : V × V → V} {s t : ℝ}
    {z g : V × V → V × V} {I w y : V}

theorem readMixed_det (h : InverseAt Q P s z (w,I))
    (k : InverseAt q p t g (y,I)) (he : z (w,I) = g (y,I)) :
    (fderiv ℝ (readMixed q p t z I) w).det * (jac Q P s (z (w,I))).det =
      (jac q p t (z (w,I))).det := by
  let M := (jac q p t (z (w,I))).comp (fderiv ℝ z (w,I))
  let A := fderiv ℝ (readMixed q p t z I) w
  let B := (ContinuousLinearMap.fst ℝ V V).comp (M.comp (ContinuousLinearMap.inr ℝ V V))
  let D := ContinuousLinearMap.id ℝ V
  have ha := k.2.1.derivative t
  rw [← he] at ha
  have hi := (hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_const I w)
  have hz := (h.1.differentiableAt (by simp)).hasFDerivAt.comp w hi
  have hd := (ha.comp w hz).fst
  have hl (x : V) : M (x,0) = (A x,0) := by
    have h₂ := congrArg Prod.snd (h.2.2.2 (x,0))
    refine Prod.ext ?_ h₂
    unfold A
    rw [show fderiv ℝ (readMixed q p t z I) w = _ from hd.fderiv]
    rfl
  have hr (v : V) : M (0,v) = (B v,D v) := by
    have h₂ := congrArg Prod.snd (h.2.2.2 (0,v))
    exact Prod.ext rfl h₂
  have hid : D.det = 1 := LinearMap.det_id
  have hb := det_triangular M A B D hl hr
  unfold M at hb
  rw [hid,mul_one,det_comp] at hb
  have hf := congrArg (fun M : (V × V) →L[ℝ] (V × V) => M.det) (right_inverse h)
  rw [det_comp] at hf
  have hh : (ContinuousLinearMap.id ℝ (V × V)).det = 1 := LinearMap.det_id
  rw [hh] at hf
  change A.det * _ = _
  rw [← hb,mul_assoc,mul_comm (fderiv ℝ z (w,I)).det,hf,mul_one]

end BerryTabor.Canonical.Transport
