module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section


/-!
# Weighted permutations on the Fourier Hilbert space

Construct the bounded operator by its coefficients. The bound is
independent of the index permutation and therefore of the mode.
-/

noncomputable section

namespace BerryTabor.Toroidal

open scoped lp ComplexConjugate

abbrev F (J Λ : Type) := ℓ²(J × Λ, ℂ)

def basis (J Λ : Type) : HilbertBasis (J × Λ) ℂ (F J Λ) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

variable {J Λ : Type}

def e (j : J) (n : Λ) := basis J Λ (j,n)

theorem e_apply [DecidableEq J] [DecidableEq Λ] (j : J) (n : Λ) (i : J) (m : Λ) :
    e j n (i,m) = if (i,m) = (j,n) then 1 else 0 := by
  change (basis J Λ).repr (basis J Λ (j,n)) (i,m) = _
  rw [HilbertBasis.repr_self,lp.single_apply,Pi.single_apply]

@[simp] theorem e_norm (j : J) (n : Λ) : ‖e j n‖ = 1 :=
  (basis J Λ).orthonormal.norm_eq_one _

theorem inner_e (j : J) (n : Λ) (x : F J Λ) :
    inner ℂ (e j n) x = x (j,n) :=
  ((basis J Λ).repr_apply_apply x _).symm

theorem ext_basis {T U : F J Λ →L[ℂ] F J Λ} (h : ∀ j n, T (e j n) = U (e j n)) :
    T = U := by
  apply ContinuousLinearMap.ext
  intro x
  have ht := ((basis J Λ).hasSum_repr x).map T T.continuous
  have hu := ((basis J Λ).hasSum_repr x).map U U.continuous
  rw [← ht.tsum_eq,← hu.tsum_eq]
  refine tsum_congr fun ⟨j,n⟩ => ?_
  simp only [Function.comp_apply,map_smul]
  exact congrArg (_ • ·) (h j n)

namespace Weighted

variable {ι : Type} (p : ι ≃ ι)

def permute (x : ℓ²(ι, ℂ)) : ℓ²(ι, ℂ) :=
  ⟨fun i => x (p i), memℓp_gen
    (p.summable_iff.mpr ((lp.memℓp x).summable (by simp)))⟩

theorem norm_permute (x : ℓ²(ι, ℂ)) : ‖permute p x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp)]
  exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
    (p.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal))

variable {a : ι → ℂ} {B : ℝ}

theorem point_bound (ha : ∀ i, ‖a i‖ ≤ B) (x : ℓ²(ι, ℂ)) (i : ι) :
    ‖a (p i) * x (p i)‖ ≤ ‖((B:ℂ) • permute p x) i‖ := by
  change _ ≤ ‖(B:ℂ) * x (p i)‖
  rw [norm_mul,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right ((ha _).trans (Real.le_norm_self _)) (norm_nonneg _)

def act (ha : ∀ i, ‖a i‖ ≤ B) (x : ℓ²(ι, ℂ)) : ℓ²(ι, ℂ) :=
  ⟨fun i => a (p i) * x (p i), (lp.memℓp ((B:ℂ) • permute p x)).mono'
    (point_bound p ha x)⟩

theorem act_bound (hB : 0 ≤ B) (ha : ∀ i, ‖a i‖ ≤ B) (x : ℓ²(ι, ℂ)) :
    ‖act p ha x‖ ≤ B * ‖x‖ := by
  refine (lp.norm_mono (by simp : (2 : ENNReal) ≠ 0)
    (x := act p ha x) (y := (B:ℂ) • permute p x) (point_bound p ha x)).trans ?_
  rw [norm_smul,Complex.norm_of_nonneg hB,norm_permute]

def op (hB : 0 ≤ B) (ha : ∀ i, ‖a i‖ ≤ B) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  LinearMap.mkContinuous
    { toFun := act p ha
      map_add' := fun x y => lp.ext (funext fun i => mul_add (a (p i)) (x (p i)) (y (p i)))
      map_smul' := fun c x => lp.ext (funext fun i => mul_left_comm (a (p i)) c (x (p i))) }
    B (act_bound p hB ha)

end Weighted
end BerryTabor.Toroidal
