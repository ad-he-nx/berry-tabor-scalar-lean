module

public import BerryTabor.MorseLemma

@[expose] public section


/-! # Smoothness of divided differences with parameters -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ P]


section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def slice (f : P × V → F) (p : P) (x : V) := f (p,x)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [CompleteSpace F] in
theorem smooth_slice {f : P × V → F} (hf : ContDiff ℝ ∞ f) (p : P) :
    ContDiff ℝ ∞ (slice f p) := hf.comp (contDiff_const.prodMk contDiff_id)

def along (f : P × V → F) (z : P × V) := step (slice f z.1) z.2

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [CompleteSpace F] in
theorem partial_deriv {f : P × V → F} (hf : ContDiff ℝ ∞ f) (p : P) (x : V) :
    fderiv ℝ (slice f p) x = (fderiv ℝ f (p,x)).comp (ContinuousLinearMap.inr ℝ P V) := by
  have he : HasFDerivAt (fun z : V => (p,z)) (ContinuousLinearMap.inr ℝ P V) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (((hf.differentiable (by simp) _).hasFDerivAt).comp x he).fderiv

theorem smooth_along {f : P × V → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along f) := by
  let g (z : (P × V) × ℝ) :=
    (fderiv ℝ f (z.1.1,z.2 • z.1.2)).comp (ContinuousLinearMap.inr ℝ P V)

  have hg : ContDiff ℝ ∞ g :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))).clm_comp contDiff_const
  have he : along f = average g := by
    funext z
    simp only [along,step,average,radial,g,partial_deriv hf]
  rw [he]
  exact smooth_average hg

end

variable {f : P × V → ℝ}

omit [FiniteDimensional ℝ P] in
theorem parameter_taylor (hf : ContDiff ℝ ∞ f) (p : P) (x : V)
    (hp : fderiv ℝ (slice f p) 0 = 0) :
    f (p,x) = f (p,0) + along (along f) (p,x) x x := by
  have hs := smooth_slice hf p
  change slice f p x = slice f p 0 + (step (step (slice f p)) x) x x
  rw [step_apply (smooth_step hs),step_zero,hp,sub_zero,step_apply hs]
  ring

end BerryTabor.Morse
