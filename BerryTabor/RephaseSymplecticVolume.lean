module

public import BerryTabor.PhaseBridgeDensity

@[expose] public section


/-! # The absolute real determinant of a symplectic frame -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Stationary
open scoped RealInnerProductSpace
variable {d : ℕ}

theorem symplectic_det_inner {A T : E d →L[ℝ] E d}
    (hi : Function.Injective A) (he : ∀ x y, ⟪A (T x),T y⟫ = ⟪A x,y⟫) :
    |T.det| = 1 := by
  have hh : (ContinuousLinearMap.adjoint T).comp (A.comp T) = A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact he x y
  have hA : A.det ≠ 0 := by
    have hu := (Module.End.isUnit_iff A.toLinearMap).mpr
      ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    exact ((LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mp hu).ne_zero
  have hc (X Y : E d →L[ℝ] E d) : (X.comp Y).det = X.det * Y.det :=
    LinearMap.det_comp X.toLinearMap Y.toLinearMap
  have hd := congrArg (fun M : E d →L[ℝ] E d => M.det) hh
  rw [hc,hc,PhaseBridge.det_adjoint] at hd
  have hsq : T.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hA
    rw [one_mul]
    exact Eq.trans (by ring) hd
  rw [← Real.sqrt_sq_eq_abs,hsq,Real.sqrt_one]

theorem Symplectic.volume {q p : E d × E d →L[ℝ] E d} (h : Symplectic q p) :
    |(q.prod p).det| = 1 := by
  let e := Bilinear.split d
  let K := (-(ContinuousLinearMap.snd ℝ (E d) (E d))).prod
    (ContinuousLinearMap.fst ℝ (E d) (E d))
  let J := e.symm.toContinuousLinearMap.comp (K.comp e.toContinuousLinearMap)
  let T := e.symm.toContinuousLinearMap.comp ((q.prod p).comp e.toContinuousLinearMap)
  have he (x : E (d+d)) : e (J x) = (-(e x).2,(e x).1) := e.apply_symm_apply _
  have ht (x : E (d+d)) : e (T x) = (q (e x),p (e x)) := e.apply_symm_apply _
  have hj : Function.Injective J := by
    intro x y heq
    have hh := congrArg e heq
    rw [he,he] at hh
    exact e.injective (Prod.ext (congrArg Prod.snd hh) (neg_injective (congrArg Prod.fst hh)))
  have hp (x y : E (d+d)) :
      ⟪J x,y⟫ = ⟪(e x).1,(e y).2⟫ - ⟪(e x).2,(e y).1⟫ := by
    rw [← PhaseBridge.split_inner]
    change pair (e (J x)) (e y) = _
    rw [he,pair_apply,inner_neg_left]
    ring
  have hd : T.det = (q.prod p).det := LinearMap.det_conj (q.prod p).toLinearMap e.symm.toLinearEquiv
  rw [← hd]
  refine symplectic_det_inner hj ?_
  intro x y
  rw [hp,hp,ht,ht]
  exact h _ _

end BerryTabor.Canonical
