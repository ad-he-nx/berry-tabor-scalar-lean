module

public import BerryTabor.RarePolarRange
public import BerryTabor.RareRapidTorus

@[expose] public section


/-!
# Scalar input to the graph compression estimates

A single summable angular majorant controls all incoming Fourier
frequencies. The convention for actions is the Weyl midpoint in the
flat twist, and the Fourier coefficient is taken with normalized Haar
measure. The graph quantizer is still unnormalized.
-/

open Filter Topology MeasureTheory

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

abbrev Amplitudes (d : ℕ) := ℕ → Space d → Angle d → ℝ

def entry (K : ℕ) (θ : Offset d) (s : Amplitudes d) (h : ℝ) (z w : Label d) : ℂ :=
  ∑ i ∈ Finset.range K, (h:ℂ)^i * mFourierCoeff
    (fun t => (s i (mid θ h (integerAction d w) () (integerAction d z)) t : ℂ)) w

def Matrices (K : ℕ) (θ : Offset d) (T : Family (Operators (Angular.Physical d)))
    (s : Amplitudes d) : Prop :=
  ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      ‖inner ℂ (mFourierLp 2 (z+w)) (T h (mFourierLp 2 z)) - entry K θ s h z w‖ ≤ B w * h^K

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem matrices_pair {K : ℕ} {θ : Offset d} {A L : Map (Angular.Physical d) Y} {s : Amplitudes d} :
    Matrices K θ (pair A L) s ↔
      ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
          ‖inner ℂ (A h (mFourierLp 2 (z+w))) (L h (mFourierLp 2 z)) -
            entry K θ s h z w‖ ≤ B w * h^K := by
  simp only [Matrices,pair,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

end BerryTabor.Polar
