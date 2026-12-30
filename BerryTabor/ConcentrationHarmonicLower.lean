module

public import BerryTabor.ConcentrationHarmonicIntegral

@[expose] public section


/-!
# Rapid Hermitian symbols from smooth real angular data

The coefficients below are the ordinary normalized torus Fourier
coefficients. The caller supplies real-valued functions smooth in action
and angle and compactly supported in the action variables.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {f : Space d → Angle d → ℝ}

def complex (f : Space d → Angle d → ℝ) (x : Space d) (t : Angle d) : ℂ := f x t

theorem Regular.complex (hf : Regular f) : Regular (Angular.complex f) where
  smooth := Complex.ofRealCLM.contDiff.comp hf.smooth
  compact := by
    obtain ⟨K,hK,hv⟩ := hf.compact
    exact ⟨K,hK,fun x hx t => by simp [Angular.complex,hv x hx]⟩

def modes (f : Space d → Angle d → ℝ) : Modes Unit (Space d) (lattice d) :=
  fun _ x k => coeff (complex f) k x

theorem modes_apply (f : Space d → Angle d → ℝ) (x : Space d) (k : lattice d) :
    modes f () x k = mFourierCoeff (fun t => (f x t : ℂ)) (label k) := by
  rfl

theorem hermitian (f : Space d → Angle d → ℝ) : Toroidal.adj (modes f) = modes f := by
  funext j x k
  simp only [Toroidal.adj,modes,coeff,avg,label_neg,neg_neg,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [mFourier_neg,complex]

theorem Regular.uniform (hf : Regular f) : RapidModes.Uniform (modes f) := by
  intro j
  obtain ⟨K,hK,hv⟩ := hf.complex.compact
  refine ⟨K,hK,fun k x hx => ?_⟩
  simp only [modes,coeff,avg,hv x hx,smul_zero,integral_zero]

theorem Regular.rapid (hf : Regular f) : RapidModes (modes f) where
  good k := by
    refine ⟨fun _ => hf.complex.coeff_smooth k,fun j => ?_⟩
    obtain ⟨K,hK,hv⟩ := hf.uniform j
    exact HasCompactSupport.of_support_subset_isCompact hK
      fun x hx => by_contra fun hn => hx (hv k x hn)
  decay n N := by
    obtain ⟨C,hC,hb⟩ := hf.complex.decay n N
    exact ⟨C,hC,fun _ => hb⟩

def lower (f : ℕ → Space d → Angle d → ℝ) (hf : ∀ i, Regular (f i)) :
    RapidModes.Lower d where
  a i := modes (f i)
  nice i := (hf i).rapid
  uniform i := (hf i).uniform
  hermitian i := hermitian (f i)

theorem lower_apply (f : ℕ → Space d → Angle d → ℝ) (hf : ∀ i, Regular (f i))
    (i : ℕ) (x : Space d) (k : lattice d) :
    (lower f hf).a i () x k = mFourierCoeff (fun t => (f i x t : ℂ)) (label k) :=
  modes_apply _ _ _

end BerryTabor.Toroidal.Angular
