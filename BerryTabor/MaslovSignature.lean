module

public import BerryTabor.MaslovWinding
public import Mathlib.Tactic.FieldSimp

public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Shear transition and the relative Hessian signature

In the spectral representation of the graph p=K(q+t p), write u for
an eigenvalue of K. Passing to q+s p divides u by 1+(s-t)u. Its
contribution to det(A+iB) relative to the t projection is 1-tu+i u.
The principal arguments give an exact real identity, before exponentiation.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Real

def factor (t u : ℝ) : ℂ := 1 - (t : ℂ) * u + (u : ℂ) * Complex.I

theorem factor_im (t u : ℝ) : (factor t u).im = u := by simp [factor]

theorem factor_ne (t u : ℝ) : factor t u ≠ 0 := by
  intro h
  have hu : u = 0 := (factor_im t u).symm.trans (congrArg Complex.im h)
  simp [factor, hu] at h

def shifted (t s u : ℝ) : ℝ := u / (1 + (s-t)*u)

theorem factor_shift (t s u : ℝ) (hd : 1 + (s-t)*u ≠ 0) :
    factor t u = ((1 + (s-t)*u : ℝ) : ℂ) * factor s (shifted t s u) := by
  have hn := Complex.ofReal_ne_zero.mpr hd
  simp only [factor, shifted]
  push_cast at hn ⊢
  have he := mul_div_cancel₀ (u : ℂ) hn
  linear_combination ((s : ℂ) - Complex.I) * he

/-- Sign of a nonsingular scalar quadratic form. -/
def inertia (a : ℝ) : ℝ := if 0 < a then 1 else -1

/-- The scalar Hessian is u+1/(s-t). Subtracting the signature of
the free shear is essential even when the graph slopes vanish. -/
theorem argument_jump (t s u : ℝ) (h : s-t ≠ 0) (hd : 1+(s-t)*u ≠ 0) :
    (factor t u).arg - (factor s (shifted t s u)).arg =
      π / 2 * (inertia (u+(s-t)⁻¹) - inertia (s-t)) := by
  have he : u+(s-t)⁻¹ = (1+(s-t)*u)/(s-t) := by field_simp; ring
  have hf := factor_shift t s u hd
  rcases hd.lt_or_gt with hn | hp
  · have hg : (-factor t u).arg = (factor s (shifted t s u)).arg := by
      conv_lhs => rw [hf, ← neg_mul, ← Complex.ofReal_neg, Complex.arg_real_mul _ (neg_pos.mpr hn)]
    rw [← hg, he]
    rcases h.lt_or_gt with hs | hs
    · have hu : 0 < u := by
        by_contra! hbad
        linarith only [hn, mul_nonneg_of_nonpos_of_nonpos hs.le hbad]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rwa [factor_im]),
        inertia, ite_eq_left (div_pos_of_neg_of_neg hn hs), inertia, ite_eq_right hs.not_gt]
      ring
    · have hu : u < 0 := by
        by_contra! hbad
        linarith only [hn, mul_nonneg hs.le hbad]
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rwa [factor_im]),
        inertia, ite_eq_right (div_neg_of_neg_of_pos hn hs).not_gt, inertia, ite_eq_left hs]
      ring
  · have hg : (factor t u).arg = (factor s (shifted t s u)).arg := by
      rw [hf, Complex.arg_real_mul _ hp]
    rw [hg, sub_self, he]
    rcases h.lt_or_gt with hs | hs
    · rw [inertia, ite_eq_right (div_neg_of_pos_of_neg hp hs).not_gt, inertia,
        ite_eq_right hs.not_gt, sub_self, mul_zero]
    · rw [inertia, ite_eq_left (div_pos hp hs), inertia, ite_eq_left hs, sub_self, mul_zero]

variable {ι : Type*} [Fintype ι]

def graphArg (t : ℝ) (u : ι → ℝ) : ℝ := ∑ i, (factor t (u i)).arg

def relativeSignature (t s : ℝ) (u : ι → ℝ) : ℝ :=
  (∑ i, inertia (u i + (s-t)⁻¹)) - Fintype.card ι * inertia (s-t)

theorem graph_jump (t s : ℝ) (u : ι → ℝ) (h : s-t ≠ 0)
    (hd : ∀ i, 1 + (s-t)*u i ≠ 0) :
    graphArg t u - graphArg s (shifted t s ∘ u) = π / 2 * relativeSignature t s u := by
  simp only [graphArg, ← Finset.sum_sub_distrib, Function.comp_apply,
    fun i => argument_jump t s (u i) h (hd i)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Local unit phase in the t projection. F is the argument of the squared
Gauss determinant on the cover. The positive branch is dual to 'quarter'. -/
def coefficient (F t : ℝ) (u : ι → ℝ) := Circle.exp ((F - 2*graphArg t u)/4)

theorem coefficient_jump (F t s : ℝ) (u : ι → ℝ) (h : s-t ≠ 0)
    (hd : ∀ i, 1 + (s-t)*u i ≠ 0) :
    coefficient F s (shifted t s ∘ u) =
      coefficient F t u * Circle.exp (π / 4 * relativeSignature t s u) := by
  rw [coefficient, coefficient, ← Circle.exp_add]
  congr 1
  linarith only [graph_jump t s u h hd]

theorem coefficient_deck {Λ X : Type*} [AddCommGroup Λ] [TopologicalSpace X]
    {T : Translations Λ X} {g : X → Circle} (f : Lift T g)
    (k : Λ) (x : X) (t : ℝ) (u : ι → ℝ) :
    coefficient (f.arg (T.shift k x)) t u =
      coefficient (f.arg x) t u * (quarter f.index k)⁻¹ := by
  change Circle.exp _ = Circle.exp _ * (Circle.exp (-(f.index k : ℝ) * (2 * π) / 4))⁻¹
  rw [← Circle.exp_neg, ← Circle.exp_add, f.increment]
  congr 1
  ring

end BerryTabor.Canonical.Maslov
