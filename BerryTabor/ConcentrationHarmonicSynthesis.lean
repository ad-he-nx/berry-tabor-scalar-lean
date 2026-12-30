module

public import BerryTabor.ConcentrationHarmonicLower

@[expose] public section


/-!
# Fourier reconstruction and Weyl matrix entries

The harmonic labels are exactly the integer frequencies. The angular
series reconstructs the original angular function at every point.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol
open Rare.Box (Point Label)

variable {d : ℕ} {f : Space d → Angle d → ℝ}

def frequencies (d : ℕ) : lattice d ≃ Label d where
  toFun := label
  invFun := Weyl.toLattice
  left_inv k := by
    refine Subtype.ext ((coord d).injective ?_)
    rw [Weyl.coord_lattice]
    exact funext fun i => (label_coord k i).symm
  right_inv n := by
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [← label_coord,Weyl.coord_lattice]

theorem Regular.synthesis (hf : Regular f) (x : Space d) (t : Angle d) :
    HasSum (fun k : lattice d => modes f () x k * mFourier (label k) t) (f x t : ℂ) := by
  let g : C(Angle d,ℂ) := ⟨Angular.complex f x,hf.complex.angular x⟩
  have he : (mFourierCoeff g ∘ frequencies d) = modes f () x :=
    funext fun k => (modes_apply _ _ _).symm
  have ha : Summable (mFourierCoeff g) := by
    refine (frequencies d).summable_iff.mp ?_
    rw [he]
    obtain ⟨B,hB,_,hb⟩ := hf.rapid.controlled
    exact Summable.of_norm_bounded hB fun k => hb k () x
  have hs := (frequencies d).hasSum_iff.mpr (hasSum_mFourier_series_apply_of_summable ha t)
  have he' : (fun i => (mFourierCoeff g i) • mFourier i t) ∘ frequencies d =
      fun k : lattice d => modes f () x k * mFourier (label k) t := by
    funext k
    exact congrArg (· * mFourier (label k) t) (congrFun he k)
  rw [he'] at hs
  exact hs

theorem Regular.quant_entry (hf : Regular f) (θ : Offset d) (h : ℝ) (n k : lattice d) :
    inner ℂ (e () (n+k)) ((quant θ h (modes f)) (e () n)) =
      mFourierCoeff (fun t => (f (mid θ h k () n) t : ℂ)) (label k) :=
  (hf.rapid.quant_entry θ h () n k).trans (modes_apply _ _ _)

end BerryTabor.Toroidal.Angular
