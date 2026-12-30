module

public import BerryTabor.MaslovAtlas
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section


/-!
# Changing a cotangent metric and a horizontal splitting

For a metric G and symmetric correction R the relevant complex frame
is G A + i (B + R A). It need not itself have isotropic real and
imaginary parts for the standard dot product. Positivity of G still
prevents singularity. This applies throughout the deformation from the
identity metric to Lᵀ L, and requires no rank condition on A.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix
open scoped Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B L R : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem Lagrangian.horizontal (h : Lagrangian A B) (hr : R.IsHermitian) :
    Lagrangian A (B + R*A) := by
  constructor
  · intro x hx hy
    apply h.jointly _ hx
    simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero] using hy
  · intro x y
    have hu := hr.star_dotProduct_mulVec_comm (A *ᵥ x) (A *ᵥ y)
    simp only [star_trivial] at hu
    rw [dotProduct_comm (A *ᵥ y)] at hu
    rw [add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_add, add_dotProduct, h.isotropic, hu]

/-- Positivity is formulated on vectors to avoid choosing a square root of G. -/
def Positive (G : Matrix ι ι ℝ) : Prop := ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v)

/-- Positive for all real a. Its endpoints are I and Lᵀ L. -/
def metricPath (a : ℝ) (L : Matrix ι ι ℝ) :=
  ((1-a)^2) • (1 : Matrix ι ι ℝ) + (a^2) • (Lᵀ*L)

theorem metric_positive (hl : L.det ≠ 0) (a : ℝ) : Positive (metricPath a L) := by
  intro v hv
  have hp (w : ι → ℝ) (hn : w ≠ 0) : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  have ho : L *ᵥ v ≠ 0 := by
    intro he
    exact hv (Matrix.mulVec_injective_of_det_ne_zero hl (he.trans (mulVec_zero L).symm))
  rw [metricPath, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_mulVec v Lᵀ, vecMul_transpose,
    smul_eq_mul, smul_eq_mul]
  by_cases ha : a = 0
  · simpa [ha] using hp v hv
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hp v hv).le)
      (mul_pos (sq_pos_of_ne_zero ha) (hp _ ho))

omit [DecidableEq ι] in
private theorem kernel_parts {M N : Matrix ι ι ℝ} {v : ι → ℂ}
    (hv : complexFrame M N *ᵥ v = 0) :
    M *ᵥ (Complex.re ∘ v) = N *ᵥ (Complex.im ∘ v) ∧
    M *ᵥ (Complex.im ∘ v) = -(N *ᵥ (Complex.re ∘ v)) := by
  constructor
  · funext i
    have hu := congrArg Complex.re (congrFun hv i)
    simp only [complexFrame, mulVec, dotProduct, Matrix.of_apply, Complex.re_sum,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero, Pi.zero_apply, Complex.zero_re, Finset.sum_sub_distrib] at hu
    exact sub_eq_zero.mp hu
  · funext i
    have hu := congrArg Complex.im (congrFun hv i)
    simp only [complexFrame, mulVec, dotProduct, Matrix.of_apply, Complex.im_sum,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero, Pi.zero_apply, Complex.zero_im, Finset.sum_add_distrib] at hu
    exact eq_neg_of_add_eq_zero_left hu

omit [DecidableEq ι] in
theorem Lagrangian.metric_kernel (h : Lagrangian A B) {G : Matrix ι ι ℝ} (hg : Positive G)
    {v : ι → ℂ} (hv : complexFrame (G*A) B *ᵥ v = 0) : v = 0 := by
  let x := Complex.re ∘ v
  let y := Complex.im ∘ v
  have hh : G *ᵥ A *ᵥ x = B *ᵥ y ∧ G *ᵥ A *ᵥ y = -(B *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_mulVec]
    exact kernel_parts hv
  have hy : B *ᵥ x = -(G *ᵥ A *ᵥ y) := by rw [hh.2, neg_neg]
  have hi := h.isotropic x y
  rw [← hh.1, hy, neg_dotProduct, dotProduct_comm _ (A *ᵥ y)] at hi
  have nn (w : ι → ℝ) : 0 ≤ w ⬝ᵥ G *ᵥ w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hg _ hw).le
  have ha : A *ᵥ x = 0 := by
    by_contra hn
    linarith only [hi, hg _ hn, nn (A *ᵥ y)]
  have hb : A *ᵥ y = 0 := by
    by_contra hn
    linarith only [hi, hg _ hn, nn (A *ᵥ x)]
  have h₁ := h.jointly x ha (by rw [hy, hb, mulVec_zero, neg_zero])
  have h₂ := h.jointly y hb (by rw [← hh.1, ha, mulVec_zero])
  exact funext fun i => Complex.ext (congrFun h₁ i) (congrFun h₂ i)

theorem Lagrangian.metric_det (h : Lagrangian A B) {G : Matrix ι ι ℝ} (hg : Positive G) :
    (complexFrame (G*A) B).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  exact sub_eq_zero.mp (h.metric_kernel hg (v := u-v) (by rw [mulVec_sub, huv, sub_self]))

end BerryTabor.Canonical.Maslov
