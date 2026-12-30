module

public import BerryTabor.PhaseBridgeDet

@[expose] public section


/-! # The transverse Hessian and the ratio of the two projection densities -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p : V × V → V} {s : ℝ} {a : V × V}
    {z : V × V → V × V}

def jac (q p : V × V → V) (s : ℝ) (x : V × V) :=
  mixed (fderiv ℝ q x) (fderiv ℝ p x) s

theorem right_inverse (h : InverseAt q p s z a) :
    (jac q p s (z a)).comp (fderiv ℝ z a) = ContinuousLinearMap.id ℝ (V × V) := by
  apply ContinuousLinearMap.ext
  intro v
  exact h.2.2.2 v

theorem change_projection (h : InverseAt q p s z a) (t : ℝ) (v : V × V) :
    jac q p t (z a) (fderiv ℝ z a v) =
      (v.1 + (t-s) • fderiv ℝ p (z a) (fderiv ℝ z a v),v.2) := by
  let w := fderiv ℝ z a v
  let Q := fderiv ℝ q (z a)
  let P := fderiv ℝ p (z a)
  have he : (Q w + s • P w,w.2) = v := h.2.2.2 v
  change (Q w + t • P w,w.2) = (v.1 + (t-s) • P w,v.2)
  rw [← congrArg Prod.fst he,← congrArg Prod.snd he,sub_smul]
  dsimp only
  congr 1
  abel

variable [FiniteDimensional ℝ V]

theorem det_transition (h : InverseAt q p s z a) (t : ℝ) :
    (transition (tangent p z a) s t).det * (jac q p s (z a)).det =
      (jac q p t (z a)).det := by
  let M := (jac q p t (z a)).comp (fderiv ℝ z a)
  let A := transition (tangent p z a) s t
  let B := (t-s) • ((fderiv ℝ p (z a)).comp ((fderiv ℝ z a).comp
    (ContinuousLinearMap.inr ℝ V V)))
  let I := ContinuousLinearMap.id ℝ V
  have hl (x : V) : M (x,0) = (A x,0) := change_projection h t (x,0)
  have hr (y : V) : M (0,y) = (B y,I y) := by
    change jac q p t (z a) (fderiv ℝ z a (0,y)) = _
    rw [change_projection h t]
    exact Prod.ext (zero_add _) rfl
  have hi : I.det = 1 := LinearMap.det_id
  have he := det_triangular M A B I hl hr
  unfold M at he
  rw [hi,mul_one,det_comp] at he
  have hf := congrArg (fun M : (V × V) →L[ℝ] (V × V) => M.det) (right_inverse h)
  rw [det_comp] at hf
  have hh : (ContinuousLinearMap.id ℝ (V × V)).det = 1 := LinearMap.det_id
  rw [hh] at hf
  change A.det * _ = _
  rw [← he,mul_assoc,mul_comm (fderiv ℝ z a).det,hf,mul_one]

theorem hessian_density (h : InverseAt q p s z a) {t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s*t)^Module.finrank ℝ V * |(block (tangent p z a) s t).det| *
      |(jac q p s (z a)).det| = |(jac q p t (z a)).det| := by
  rw [det_block _ hs ht,← abs_mul,det_transition h]

end BerryTabor.Canonical.PhaseBridge
