module

public import BerryTabor.PhaseBridgeHessian

@[expose] public section


/-! # Exact determinant of the transverse Hessian in physical coordinates -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable [FiniteDimensional ℝ V]

theorem det_triangular (M : V × V →L[ℝ] V × V) (A B D : V →L[ℝ] V)
    (hl : ∀ x, M (x,0) = (A x,0)) (hr : ∀ y, M (0,y) = (B y,D y)) :
    M.det = A.det * D.det := by
  classical
  let b := Module.finBasis ℝ V
  have he : LinearMap.toMatrix (b.prod b) (b.prod b) M.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b A.toLinearMap)
        (LinearMap.toMatrix b b B.toLinearMap) 0 (LinearMap.toMatrix b b D.toLinearMap) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix,hl,hr]
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix (b.prod b),he,
    Matrix.det_fromBlocks_zero₂₁,LinearMap.det_toMatrix,LinearMap.det_toMatrix]

omit [FiniteDimensional ℝ V] in
theorem det_comp (M N : V × V →L[ℝ] V × V) :
    (M.comp N).det = M.det * N.det :=
  LinearMap.det_comp M.toLinearMap N.toLinearMap

def swap : V × V →L[ℝ] V × V :=
  (ContinuousLinearMap.snd ℝ V V).prod (ContinuousLinearMap.fst ℝ V V)

omit [FiniteDimensional ℝ V] in
theorem swap_abs : |(swap (V := V)).det| = 1 := by
  have h : (swap (V := V)).comp swap = ContinuousLinearMap.id ℝ (V × V) := by rfl
  have he := congrArg (fun M : (V × V) →L[ℝ] (V × V) => M.det) h
  rw [det_comp] at he
  change _ = LinearMap.det (LinearMap.id : (V × V) →ₗ[ℝ] V × V) at he
  rw [LinearMap.det_id] at he
  rw [← Real.sqrt_sq_eq_abs,sq,he,Real.sqrt_one]

def row (s t : ℝ) : V × V →L[ℝ] V × V :=
  let X := ContinuousLinearMap.fst ℝ V V
  let Z := ContinuousLinearMap.snd ℝ V V
  (t • X + (t-s) • Z).prod (s • Z)

theorem det_row (s t : ℝ) : (row (V := V) s t).det = (s*t) ^ Module.finrank ℝ V := by
  let I := ContinuousLinearMap.id ℝ V
  have hl (x : V) : row s t (x,0) = ((t • I) x,0) := by
    change (t • x + (t-s) • (0:V),s • (0:V)) = (t • x,0)
    simp
  have hr (y : V) : row s t (0,y) = (((t-s) • I) y,(s • I) y) := by
    change (t • (0:V) + (t-s) • y,s • y) = ((t-s) • y,s • y)
    simp
  rw [det_triangular _ _ _ _ hl hr]
  change LinearMap.det (t • (LinearMap.id : V →ₗ[ℝ] V)) *
    LinearMap.det (s • (LinearMap.id : V →ₗ[ℝ] V)) = _
  rw [LinearMap.det_smul,LinearMap.det_smul,LinearMap.det_id,mul_one,mul_one,mul_comm,mul_pow]

def transition (P : V →L[ℝ] V) (s t : ℝ) :=
  ContinuousLinearMap.id ℝ V + (t-s) • P

omit [FiniteDimensional ℝ V] in
theorem eliminate (P : V →L[ℝ] V) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (x w : V) : swap (row s t (block P s t (x,w))) =
      (x + (s • P w - w), transition P s t w) := by
  let d := s⁻¹ • (w-x)
  let c := t⁻¹ • ((0 : V)-x)
  have he : s • d = w-x := smul_inv_smul₀ hs _
  have hf : t • c = (0 : V)-x := smul_inv_smul₀ ht _
  change (s • (P w - d), t • (d - c) + (t - s) • (P w - d)) =
    (x + (s • P w - w),w + (t-s) • P w)
  rw [smul_sub,he,smul_sub,hf,smul_sub,sub_smul t s d,he]
  congr 1 <;> abel

theorem det_block (P : V →L[ℝ] V) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s*t)^Module.finrank ℝ V * |(block P s t).det| = |(transition P s t).det| := by
  let M := (swap (V := V)).comp ((row s t).comp (block P s t))
  let I := ContinuousLinearMap.id ℝ V
  have hl (x : V) : M (x,0) = (I x,0) := by
    change swap (row s t (block P s t (x,0))) = (x,0)
    rw [eliminate P hs.ne' ht.ne']
    simp
  have hr (w : V) : M (0,w) = ((s • P-I) w,transition P s t w) := by
    change swap (row s t (block P s t (0,w))) = (s • P w - w,_)
    rw [eliminate P hs.ne' ht.ne',zero_add]
  have hi : I.det = 1 := LinearMap.det_id
  have he := congrArg abs (det_triangular _ _ _ _ hl hr)
  unfold M at he
  rw [det_comp,det_comp,abs_mul,swap_abs,one_mul,abs_mul,det_row,abs_of_pos (by positivity),
    hi,one_mul] at he
  exact he

end
end BerryTabor.Canonical.PhaseBridge
