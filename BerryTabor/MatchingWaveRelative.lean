module

public import BerryTabor.MatchingWaveDiscrete

@[expose] public section


/-!
# Relatively bounded perturbations of a diagonal operator

The perturbation acts as B applied to the shifted diagonal, where B
is bounded. A weighted matrix symmetry condition is equivalent to the
required formal symmetry on the principal domain.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis κ ℂ H) (q : κ → ℝ) (c : ℝ) (B : H →L[ℂ] H)

def weighted : (multiplier b q).domain →ₗ[ℂ] H :=
  (multiplier b q).toFun + (c : ℂ) • (multiplier b q).domain.subtype

theorem weighted_apply (x : (multiplier b q).domain) :
    weighted b q c x = multiplier b q x + (c : ℂ) • (x : H) := rfl

theorem weighted_coeff (x : (multiplier b q).domain) (i : κ) :
    inner ℂ (b i) (weighted b q c x) = ((q i+c : ℝ) : ℂ) * inner ℂ (b i) (x : H) := by
  rw [weighted_apply,inner_add_right,multiplier_coeff,inner_smul_right,
    Complex.ofReal_add,add_mul]

theorem weighted_coeff_left (x : (multiplier b q).domain) (i : κ) :
    inner ℂ (weighted b q c x) (b i) = ((q i+c : ℝ) : ℂ) * inner ℂ (x : H) (b i) := by
  rw [← inner_conj_symm,weighted_coeff,map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem weighted_basis (i : κ) :
    weighted b q c ⟨b i,multiplier_dom b q i⟩ = ((q i+c : ℝ) : ℂ) • b i := by
  rw [weighted_apply,multiplier_eigen,Complex.ofReal_add,add_smul]

def relativeSum : H →ₗ.[ℂ] H where
  domain := (multiplier b q).domain
  toFun := (multiplier b q).toFun + B.toLinearMap.comp (weighted b q c)

theorem relative_apply (x : (relativeSum b q c B).domain) :
    relativeSum b q c B x = multiplier b q x + B (weighted b q c x) := rfl

theorem relative_shift (x : (relativeSum b q c B).domain) :
    relativeSum b q c B x + (c : ℂ) • (x : H) = weighted b q c x + B (weighted b q c x) := by
  erw [relative_apply,weighted_apply]
  abel

theorem relative_basis (i : κ) :
    relativeSum b q c B ⟨b i,multiplier_dom b q i⟩ =
      (q i : ℂ) • b i + ((q i+c : ℝ) : ℂ) • B (b i) := by
  erw [relative_apply,multiplier_eigen,weighted_basis,map_smul]

def Balanced : Prop :=
  ∀ i j, ((q j+c : ℝ) : ℂ) * inner ℂ (b i) (B (b j)) =
    ((q i+c : ℝ) : ℂ) * inner ℂ (B (b i)) (b j)

variable [CompleteSpace H] {b q c B}

theorem Balanced.row (hb : Balanced b q c B) (x : (multiplier b q).domain) (i : κ) :
    inner ℂ (b i) (B (weighted b q c x)) =
      ((q i+c : ℝ) : ℂ) * inner ℂ (B (b i)) (x : H) := by
  rw [← ContinuousLinearMap.adjoint_inner_left,← b.tsum_inner_mul_inner,
    ← b.tsum_inner_mul_inner (B (b i)),← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,weighted_coeff,← mul_assoc,
    mul_comm _ ((q j+c : ℝ) : ℂ),hb,mul_assoc]

theorem Balanced.formal (hb : Balanced b q c B) :
    (relativeSum b q c B).IsFormalAdjoint (relativeSum b q c B) := by
  intro x y
  rw [relative_apply,relative_apply,inner_add_left,inner_add_right]
  apply congrArg₂ (· + ·) (multiplier_symmetric b q x y)
  rw [← ContinuousLinearMap.adjoint_inner_right,← b.tsum_inner_mul_inner,
    ← b.tsum_inner_mul_inner (x : H)]
  refine tsum_congr fun i => ?_
  erw [ContinuousLinearMap.adjoint_inner_right,weighted_coeff_left,hb.row]
  ring

end BerryTabor.Toroidal
