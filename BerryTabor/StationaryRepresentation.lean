module

public import BerryTabor.StationarySum
public import BerryTabor.StationaryMatrices

@[expose] public section


/-! # Preliminary graph compression from local phase representations

The hypotheses refer only to unexpanded oscillatory integrals, a negligible
error and finite jet identities at the critical points. No asymptotic
expansion of the integrals or operator norm estimate is assumed.
-/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d K : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]


structure Representation (K : ℕ) (θ : Offset d) (A L : Polar.Map (Angular.Physical d) Y)
    (s : Polar.Amplitudes d) where
  N : ℕ
  term : Fin N → Term (Space d) (Label d)
  jets : ∀ i < K, ∀ x w, (∑ j, (term j).symbol i x w) =
    mFourierCoeff (fun t => (s i x t : ℂ)) w
  residual : ∃ C : Label d → ℝ, Summable C ∧ (∀ w, 0 ≤ C w) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      ‖inner ℂ (A h (mFourierLp 2 (z+w))) (L h (mFourierLp 2 z)) -
        ∑ j, (term j).eval h (midpoint θ h z w) w‖ ≤ C w * h^K

variable {θ : Offset d} {A L : Polar.Map (Angular.Physical d) Y} {s : Polar.Amplitudes d}

theorem Representation.matrices (R : Representation K θ A L s) :
    Polar.Matrices K θ (Polar.pair A L) s :=
  Compression.matrices ⟨assemble R.term,R.jets,R.residual⟩

end BerryTabor.Stationary
