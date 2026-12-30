module

public import BerryTabor.MaslovWinding
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


/-!
# A circle determinant for real Lagrangian frames

A column frame (A,B) is real, jointly injective and isotropic. Its
configuration projection A may drop rank. The complex determinant of A+iB
still never vanishes. The quotient by its conjugate is the usual squared
phase, unchanged by *any* real invertible change of column frame.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix
open scoped Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Lagrangian (A B : Matrix ι ι ℝ) : Prop where
  jointly : ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0 → v = 0
  isotropic : ∀ v w, (A *ᵥ v) ⬝ᵥ (B *ᵥ w) = (B *ᵥ v) ⬝ᵥ (A *ᵥ w)

def complexFrame (A B : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (A i j : ℂ) + (B i j : ℂ) * Complex.I

variable {A B : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem Lagrangian.kernel (h : Lagrangian A B) (v : ι → ℂ)
    (hv : complexFrame A B *ᵥ v = 0) : v = 0 := by
  let x := fun i => (v i).re
  let y := fun i => (v i).im
  have hr : A *ᵥ x = B *ᵥ y := by
    funext i
    have hu := congrArg Complex.re (congrFun hv i)
    simp only [complexFrame, mulVec, dotProduct, Matrix.of_apply, Complex.re_sum,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero, Pi.zero_apply, Complex.zero_re, Finset.sum_sub_distrib] at hu
    exact sub_eq_zero.mp hu
  have hi : A *ᵥ y = -(B *ᵥ x) := by
    funext i
    have hu := congrArg Complex.im (congrFun hv i)
    simp only [complexFrame, mulVec, dotProduct, Matrix.of_apply, Complex.im_sum,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero, Pi.zero_apply, Complex.zero_im, Finset.sum_add_distrib] at hu
    exact eq_neg_of_add_eq_zero_left hu
  have hp (z : ι → ℝ) : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hs := h.isotropic x y
  rw [hr, hi, dotProduct_neg] at hs
  have hy : B *ᵥ y = 0 := dotProduct_self_eq_zero.mp
    (by linarith only [hs, hp (B *ᵥ y), hp (B *ᵥ x)])
  have hx : B *ᵥ x = 0 := dotProduct_self_eq_zero.mp
    (by linarith only [hs, hp (B *ᵥ y), hp (B *ᵥ x)])
  have h₁ := h.jointly x (hr.trans hy) hx
  have h₂ := h.jointly y (by rw [hi, hx, neg_zero]) hy
  exact funext fun i => Complex.ext (congrFun h₁ i) (congrFun h₂ i)

theorem Lagrangian.det_ne (h : Lagrangian A B) : (complexFrame A B).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  exact sub_eq_zero.mp (h.kernel (u-v) (by rw [mulVec_sub, huv, sub_self]))

def phase (h : Lagrangian A B) : Circle :=
  ⟨(complexFrame A B).det / conj (complexFrame A B).det, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h.det_ne)]⟩

theorem complexFrame_change (A B R : Matrix ι ι ℝ) :
    complexFrame (A*R) (B*R) = complexFrame A B * Complex.ofRealHom.mapMatrix R := by
  ext i j : 2
  simp only [complexFrame, Matrix.of_apply, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change _ = _ * (R k j : ℂ)
  ring

theorem phase_change (h : Lagrangian A B) (R : Matrix ι ι ℝ) (hr : R.det ≠ 0)
    (h' : Lagrangian (A * R) (B * R)) : phase h' = phase h := by
  apply Circle.ext
  change (complexFrame (A * R) (B * R)).det / conj (complexFrame (A * R) (B * R)).det =
    (complexFrame A B).det / conj (complexFrame A B).det
  rw [complexFrame_change, Matrix.det_mul, ← RingHom.map_det, map_mul]
  change ((complexFrame A B).det * (R.det : ℂ)) /
    (conj (complexFrame A B).det * conj (R.det : ℂ)) = _
  rw [Complex.conj_ofReal, mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hr)]

variable {X Λ : Type*} [TopologicalSpace X] [AddCommGroup Λ]
    {a b : X → Matrix ι ι ℝ}

theorem continuous_phase (h : ∀ x, Lagrangian (a x) (b x))
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => phase (h x)) := by
  have hc : Continuous (fun x => complexFrame (a x) (b x)) := by
    apply continuous_matrix
    intro i j
    simp only [complexFrame, Matrix.of_apply]
    have h₁ : Continuous (fun x => a x i j) := by
      exact (continuous_apply j).comp ((continuous_apply i).comp ha)
    have h₂ : Continuous (fun x => b x i j) := by
      exact (continuous_apply j).comp ((continuous_apply i).comp hb)
    exact (Complex.continuous_ofReal.comp h₁).add ((Complex.continuous_ofReal.comp h₂).mul continuous_const)
  have hn (x : X) : conj (complexFrame (a x) (b x)).det ≠ 0 :=
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (h x).det_ne
  exact (hc.matrix_det.div hc.matrix_det.star hn).subtype_mk _

/-- Translated frames may be expressed in a different tangent basis,
including one with reversed orientation. -/
theorem geometric_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (T : Translations Λ X) (h : ∀ x, Lagrangian (a x) (b x))
    (ha : Continuous a) (hb : Continuous b)
    (frames : ∀ k x, ∃ R : Matrix ι ι ℝ, R.det ≠ 0 ∧
      a (T.shift k x) = a x * R ∧ b (T.shift k x) = b x * R) :
    Nonempty (Lift T fun x => phase (h x)) := by
  apply has_lift T (continuous_phase h ha hb)
  intro k x
  obtain ⟨R,hr,h₁,h₂⟩ := frames k x
  have he {A' B' : Matrix ι ι ℝ} (h' : Lagrangian A' B')
      (e₁ : A' = a x * R) (e₂ : B' = b x * R) : phase h' = phase (h x) := by
    subst A' B'
    exact phase_change _ R hr _
  exact he _ h₁ h₂

end BerryTabor.Canonical.Maslov
