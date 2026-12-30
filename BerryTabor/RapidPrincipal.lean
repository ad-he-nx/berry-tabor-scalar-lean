module

public import BerryTabor.RareRapidProduct
public import BerryTabor.RareWaveSupport
public import BerryTabor.RareWavePrincipal

@[expose] public section


/-! # The angular series against a diagonal symbol collapses to a single term -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Symbol Topology Set
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Modes J E L}

theorem productTerm_zero_left (b : Modes J E L) (i : ℕ) :
    productTerm 0 b i = 0 := by
  funext j x q
  simp [productTerm,mode_zero,term_zero_left]

theorem productTerm_zero_right (b : Modes J E L) (i : ℕ) :
    productTerm b 0 i = 0 := by
  funext j x q
  simp [productTerm,mode_zero,term_zero_right]

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Submodule ℤ V} {H : J → V → ℝ} {freq : J → V → V}

omit [InnerProductSpace ℝ V] in
private lemma diagonal_empty {k : M} (hk : k ≠ 0) : mode (principal H M) k = 0 := by
  have hn : (k : V) ≠ 0 := fun h => hk (Subtype.ext h)
  funext i y
  simp [mode,principal,hn]


theorem productTerm_one_principal (u : Modes J V M) (hf : ∀ j, ContDiff ℝ ∞ (H j))
    (he : ∀ j x k, inner ℝ k (freq j x) = fderiv ℝ (H j) x k) :
    productTerm u (principal H M) 1 - productTerm (principal H M) u 1 =
      fun j x (k : M) => -(divisor freq j x k : ℂ) * u j x k := by
  funext j x k
  simp only [productTerm,Pi.sub_apply]
  rw [tsum_eq_single k (fun l hl => by
    rw [diagonal_empty (sub_ne_zero.mpr (Ne.symm hl)),term_zero_right]; rfl),
    tsum_eq_single 0 (fun l hl => by rw [diagonal_empty hl,term_zero_left]; rfl),
    sub_self,sub_zero]
  have h0 : mode (principal H M) 0 j = Complex.ofRealCLM ∘ H j := by
    funext y
    simp [mode,principal]
  rw [term_one,term_one,h0,(Complex.ofRealCLM.hasFDerivAt.comp x
    ((hf j).differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [mode,divisor,he]
  ring

end
end BerryTabor.Toroidal.RapidModes
