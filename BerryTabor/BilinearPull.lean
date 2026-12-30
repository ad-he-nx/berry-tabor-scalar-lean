module

public import BerryTabor.BilinearChange
public import BerryTabor.BilinearFactor
public import BerryTabor.MorseJets

@[expose] public section


/-! # Uniform reduction of an oscillatory integral with a free dual variable -/
noncomputable section
namespace BerryTabor.Bilinear
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × E m → ℝ} {a : P × E m × E m → ℂ}

def pull (f : P × E m → ℝ) (a : P × E m × E m → ℂ) (u : P × E (m+m)) :=
  a (u.1,transform f u.1 u.2)

variable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport a) (ha : ContDiff ℝ ∞ a)

theorem compact (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport a) :
    HasCompactSupport (pull f a) := by
  let g (x : P × E m × E m) := (x.1,inverse f x.1 x.2)
  have hg : Continuous g := continuous_fst.prodMk (smooth_inv hf).continuous
  apply HasCompactSupport.of_support_subset_isCompact (hc.image hg)
  rintro ⟨p,u⟩ hu
  exact ⟨(p,transform f p u),subset_closure hu,by simp [g,left]⟩

theorem regular (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (pull f a) :=
  ha.comp (contDiff_fst.prodMk (smooth hf))

def amplitude (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport a) (ha : ContDiff ℝ ∞ a) :=
  Morse.bundled (compact hf hc) (regular hf ha)

open Real
open Complex hiding exp continuous_exp


def oscillation (h : ℝ) (s : ℝ) := cexp (I * π * (2*s) / h)

def integral (f : P × E m → ℝ) (a : P × E m × E m → ℂ) (p : P) (h : ℝ) :=
  (∫ x : E m × E m, a (p,x) *
    oscillation h (f (p,x.1) - f (p,0) - ⟪x.2,x.1⟫)) / (h:ℂ)^m

include hf hc ha

theorem change (p : P) {h : ℝ} (hh : 0 < h) :
    integral f a p h = Stationary.integral (signs m) (amplitude hf hc ha p) h := by
  have he : MeasurableEmbedding (transform f p) := (homeo hf p).measurableEmbedding
  unfold integral Stationary.integral
  rw [← (volume_transform hf p).integral_comp he,factor _ hh]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  have eq := congrArg Complex.ofReal (normal hf p u)
  push_cast at eq
  unfold oscillation
  push_cast
  rw [eq]
  rfl

theorem uniform (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : P, ∀ h : ℝ, 0 < h →
      ‖integral f a p h - series (signs m) (amplitude hf hc ha p) k h‖ ≤ B * h^k := by
  obtain ⟨S,hS,hb⟩ := Morse.compact_range (compact hf hc) (regular hf ha)
  obtain ⟨B,hB,hu⟩ := Stationary.uniform (signs m) signs_ne k hS
  refine ⟨B,hB,fun p h hh => ?_⟩
  rw [change hf hc ha p hh]
  exact hu _ (hb p) _ hh


theorem coefficient (j : ℕ) :
    ContDiff ℝ ∞ (fun p => jet (signs m) (amplitude hf hc ha p) j) :=
  Morse.smooth_jet (a := amplitude hf hc ha) (regular hf ha) _ _

theorem leading (p : P) :
    jet (signs m) (amplitude hf hc ha p) 0 = a (p,0,mean f (p,0)) := by
  rw [jet_zero]
  change a (p,transform f p 0) = _
  simp [transform,rotate,shear]

end BerryTabor.Bilinear
