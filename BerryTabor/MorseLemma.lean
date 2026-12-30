module

public import BerryTabor.MorseMove
public import BerryTabor.MorseSecond
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section


/-! # The smooth Morse lemma, with derivative of the chart equal to identity -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


variable [FiniteDimensional ℝ V]

/-- At a nondegenerate critical point at zero, the phase is *exactly*
its quadratic Taylor polynomial in suitable smooth coordinates. -/
theorem normal_form {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hc : fderiv ℝ f 0 = 0)
    (H : Hess V) (hh : H.toContinuousLinearMap = (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) 0) :
    ∃ e : OpenPartialHomeomorph V V, (0 : V) ∈ e.source ∧ e 0 = 0 ∧
      HasFDerivAt e (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 ∧
      (∀ᶠ y in 𝓝 (0 : V), ContDiffAt ℝ ∞ e.symm y) ∧
      ∀ᶠ x in 𝓝 (0 : V), ContDiffAt ℝ ∞ e x ∧ f x = f 0 + H (e x) (e x) := by
  let A : V → Bil V := fun x => step (step f) x - H.toContinuousLinearMap
  have ha : ContDiff ℝ ∞ A := (smooth_step (smooth_step hf)).sub contDiff_const
  have hz : A 0 = 0 := by
    dsimp only [A]
    rw [step_zero,step_deriv hf,hh,sub_self]
  have hs : ∀ x y, H x y = H y x := by
    intro x y
    have he := (hf.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) x y
    change H.toContinuousLinearMap x y = H.toContinuousLinearMap y x
    simp only [hh,smul_apply,he]
  obtain ⟨e,he,hz',hd,hi,h⟩ := reduce H hs ha hz
  refine ⟨e,he,hz',hd,hi,?_⟩
  filter_upwards [h] with x hx
  refine ⟨hx.1,?_⟩
  rw [hx.2]
  have hu : A x x x = f x - f 0 - H x x := by
    change (step (step f) x) x x - H x x = _
    rw [step_apply (smooth_step hf),step_zero,hc,sub_zero,step_apply hf]
  rw [hu]
  ring

end BerryTabor.Morse
