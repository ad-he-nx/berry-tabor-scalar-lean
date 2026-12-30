module

public import BerryTabor.MorseJacobian
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section


/-! # Determinant of a signed Morse congruence -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

def diagonal (σ : Fin m → ℝ) : E m →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i => σ i * x i)
    map_add' := by
      intro x y
      ext i
      simp [mul_add]
    map_smul' := by
      intro c x
      ext i
      simp [mul_left_comm] }

theorem diag_apply (σ : Fin m → ℝ) (x : E m) (i : Fin m) :
    diagonal σ x i = σ i * x i := rfl

theorem form_inner (σ : Fin m → ℝ) (x : E m) :
    form σ x = ⟪diagonal σ x,x⟫ := by
  simp only [form,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    Pi.star_apply,star_trivial,diag_apply,sq]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diag_symm (σ : Fin m → ℝ) (x y : E m) :
    ⟪diagonal σ x,y⟫ = ⟪x,diagonal σ y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    star_trivial,diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diag_abs (σ : Fin m → ℝ) (hs : ∀ i, σ i = -1 ∨ σ i = 1) :
    |(diagonal σ).det| = 1 := by
  have he : (diagonal σ).toLinearMap.comp (diagonal σ).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    ext i
    change diagonal σ (diagonal σ x) i = x i
    rw [diag_apply,diag_apply]
    rcases hs i with h|h <;> simp [h]
  have hd := congrArg (fun M : E m →ₗ[ℝ] E m => M.det) he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  rw [ContinuousLinearMap.det,← Real.sqrt_sq_eq_abs,sq,hd,Real.sqrt_one]

theorem det_adjoint (A : E m →L[ℝ] E m) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  rw [ContinuousLinearMap.det,← ContinuousLinearMap.adjoint_toLinearMap,
    ← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,star_trivial,LinearMap.det_toMatrix]

theorem congruence_abs (σ : Fin m → ℝ) (hs : ∀ i, σ i = -1 ∨ σ i = 1)
    (A T : E m →L[ℝ] E m)
    (h : ∀ x y, ⟪A (T x),T y⟫ = ⟪diagonal σ x,y⟫) :
    |T.det|^2 * |A.det| = 1 := by
  have he : (ContinuousLinearMap.adjoint T).comp (A.comp T) = diagonal σ := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact h x y
  have hd := diag_abs σ hs
  rw [← he] at hd
  have hd' : |(ContinuousLinearMap.adjoint T).det * (A.det * T.det)| = 1 := by
    have hc (X Y : E m →L[ℝ] E m) : (X.comp Y).det = X.det * Y.det :=
      LinearMap.det_comp X.toLinearMap Y.toLinearMap
    rw [hc,hc] at hd
    exact hd
  rw [det_adjoint,abs_mul,abs_mul] at hd'
  rw [← hd']
  ring

end BerryTabor.Canonical.PhaseBridge
