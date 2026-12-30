module

public import BerryTabor.ChangeDensityTest

@[expose] public section


/-!
# Determinant by straightening the critical graph

After a determinant-one shear and a block swap the Hessian is triangular.
Its diagonal blocks are the angular transition and the configuration
coordinate change, scaled by the reciprocal shear parameters.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (det_triangular det_comp swap_abs)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

def straighten (R : V →L[ℝ] V) : V × V →L[ℝ] V × V :=
  let X := ContinuousLinearMap.fst ℝ V V
  let Z := ContinuousLinearMap.snd ℝ V V
  (X + R.comp Z).prod Z

theorem det_straighten (R : V →L[ℝ] V) : (straighten R).det = 1 := by
  let I := ContinuousLinearMap.id ℝ V
  have hl (x : V) : straighten R (x,0) = (I x,0) := by
    change (x + R 0,(0:V)) = (x,0)
    rw [map_zero,add_zero]
  have hr (y : V) : straighten R (0,y) = (R y,I y) := by
    change ((0:V) + R y,y) = (R y,y)
    rw [zero_add]
  have hi : I.det = 1 := LinearMap.det_id
  rw [det_triangular _ _ _ _ hl hr,hi,one_mul]

theorem graph_det (A : V × V →L[ℝ] V × V) (R F Y : V →L[ℝ] V)
    (low : ∀ a b, (A (a,b)).2 = F (a - R b))
    (top : ∀ b, (A (R b,b)).1 = Y b) :
    |A.det| = |Y.det| * |F.det| := by
  let M := A.comp ((straighten R).comp PhaseBridge.swap)
  let B := (ContinuousLinearMap.fst ℝ V V).comp (A.comp (ContinuousLinearMap.inl ℝ V V))
  have hl (x : V) : M (x,0) = (Y x,0) := by
    change A ((0:V) + R x,x) = _
    rw [zero_add]
    refine Prod.ext (top x) ?_
    rw [low,sub_self,map_zero]
  have hr (y : V) : M (0,y) = (B y,F y) := by
    change A (y + R 0,0) = _
    rw [map_zero,add_zero]
    refine Prod.ext rfl ?_
    rw [low,map_zero,sub_zero]
  have he := congrArg abs (det_triangular M Y B F hl hr)
  unfold M at he
  rw [det_comp,det_comp,det_straighten,one_mul,abs_mul,swap_abs,mul_one,abs_mul] at he
  exact he

omit [FiniteDimensional ℝ V] in
theorem det_scaled (A : V →L[ℝ] V) (s : ℝ) :
    (s • A).det = s ^ Module.finrank ℝ V * A.det :=
  LinearMap.det_smul s A.toLinearMap

theorem hessian_det {Φ : V × V → ℝ} {Q Y f : V → V} {w y : V} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (Q w,w))
    (hf : DifferentiableAt ℝ f (Q w)) (hQ : DifferentiableAt ℝ Q w)
    (hY : DifferentiableAt ℝ Y w)
    (v : ∀ᶠ b : V × V in 𝓝 (Q w,w), ∀ r,
      fderiv ℝ Φ b (0,r) = s⁻¹ * ⟪f b.1 - f (Q b.2),r⟫)
    (u : ∀ᶠ b in 𝓝 w, ∀ r,
      fderiv ℝ Φ (Q b,b) (r,0) = t⁻¹ * ⟪Y b - y,r⟫)
    (A : V × V →L[ℝ] V × V)
    (hA : fderiv ℝ (fderiv ℝ Φ) (Q w,w) = pair.comp A) :
    (s*t)^Module.finrank ℝ V * |A.det| =
      |(fderiv ℝ f (Q w)).det| * |(fderiv ℝ Y w).det| := by
  have hl (a b : V) : (A (a,b)).2 =
      (s⁻¹ • fderiv ℝ f (Q w)) (a - fderiv ℝ Q w b) := by
    rw [lower_row hΦ hQ hA hf v,map_sub]
    rw [smul_sub]
    rfl
  have hu := graph_row hΦ hQ hA hY u
  rw [graph_det A _ _ (t⁻¹ • fderiv ℝ Y w) hl hu,det_scaled,det_scaled,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < t⁻¹ ^ Module.finrank ℝ V),
    abs_of_pos (by positivity : 0 < s⁻¹ ^ Module.finrank ℝ V),inv_pow,inv_pow,mul_pow]
  field_simp

end BerryTabor.Canonical.Transport
