module

public import BerryTabor.RareWaveProduct

@[expose] public section


/-!
# The first commutator with an action Hamiltonian

The two midpoint displacements contribute the same half of the signed
frequency divisor. A diagonal Hamiltonian does not differentiate the
angular-mode coefficient of the other factor.
-/

open Set Topology
open scoped ContDiff Classical

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {a : Modes J E L} {s t : Finset L}
    {H : J → E → ℝ} {freq : J → E → E}

private lemma principal_deriv (L : Submodule ℤ E) (hf : ∀ j, ContDiff ℝ ∞ (H j))
    (j : J) (x v : E) :
    fderiv ℝ (mode (principal H L) 0 j) x v = (fderiv ℝ (H j) x v : ℂ) := by
  have he : mode (principal H L) 0 j = Complex.ofRealCLM ∘ H j := by
    funext y
    simp [mode,principal]
  rw [he,(Complex.ofRealCLM.hasFDerivAt.comp x
    ((hf j).differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

private lemma first_pair (a : Modes J E L) (hf : ∀ j, ContDiff ℝ ∞ (H j))
    (he : ∀ j x k, inner ℝ k (freq j x) = fderiv ℝ (H j) x k)
    (j : J) (x : E) (k u v : L) :
    spike (u+v) (term (mode a u) (mode (principal H L) v) (u:E) (v:E) 1) j x k -
    spike (v+u) (term (mode (principal H L) v) (mode a u) (v:E) (u:E) 1) j x k =
    if v = 0 then if k = u then -(divisor freq j x k : ℂ) * a j x k else 0 else 0 := by
  by_cases hv : v = 0
  · subst v
    by_cases hk : k = u
    · subst k
      simp only [spike,add_zero,zero_add,term_one,principal_deriv L hf,
        Submodule.coe_zero,map_zero,zero_mul,mul_zero,divisor,he]
      simp [mode]
      ring
    · simp [spike,hk]
  · have hn : (v:E) ≠ 0 := fun h => hv (Subtype.ext h)
    have hz : mode (principal H L) v = 0 := by
      funext i y
      simp [mode,principal,hn]
    simp [spike,hv,hz,term_one,fderiv_zero]

theorem productTerm_comm_principal (hs : Supported a s) (ht : 0 ∈ t)
    (hf : ∀ j, ContDiff ℝ ∞ (H j))
    (he : ∀ j x k, inner ℝ k (freq j x) = fderiv ℝ (H j) x k) :
    productTerm s t a (principal H L) 1 - productTerm t s (principal H L) a 1 =
      fun j x (k : L) => -(divisor freq j x k : ℂ) * a j x k := by
  funext j x k
  simp only [productTerm,Pi.sub_apply,Finset.sum_apply]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib,first_pair a hf he,Finset.sum_ite_eq',ht,
    ite_eq_left,Finset.sum_ite_eq]
  by_cases hk : k ∈ s
  · simp [hk]
  · have hz : a j x k = 0 := congrFun (congrFun (hs k hk) j) x
    simp [hk,hz]

end BerryTabor.Toroidal
