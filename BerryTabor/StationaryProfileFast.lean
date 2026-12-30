module

public import BerryTabor.StationaryProfileMode
public import BerryTabor.MatchingLocalFourierDerivBundle
public import BerryTabor.ConcentrationStationaryBounds

@[expose] public section


/-! # Rapid decay uniformly in every parameter derivative -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]

open IntegralActions Toroidal PhaseShift
open Rare.Box (Label)

namespace Profile
variable (A : Profile P m)

variable (d : Label m → P)

theorem mode_smooth (k : lattice m) : ContDiff ℝ ∞ (A.mode d k) :=
  (A.fourier_smooth (k : E m)).comp (contDiff_id.prodMk contDiff_const)

theorem derivative_mode (k : lattice m) (x v : P) :
    fderiv ℝ (A.mode d k) x v = (A.partialAlong v).mode d k x := by
  let c := d ((integerAction m).symm k)
  have he := ((A.fourier_smooth (k : E m)).differentiable (by simp) (x,c)).hasFDerivAt
  have hh := HasFDerivAt.comp (f := fun z : P => (z,c)) x he ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const c x))
  rw [show fderiv ℝ (A.mode d k) x = _ from hh.fderiv]
  exact A.fourier_partial (k : E m) (x,c) (v,0)

theorem fast {R : ℝ} (hd : ∀ w, ‖d w‖ ≤ R) : Fast (A.mode d) := by
  refine ⟨A.mode_smooth d,?_⟩
  intro n N
  induction n generalizing A with
  | zero =>
    obtain ⟨B,hB,hb⟩ := A.zeroth d hd N
    exact ⟨B,hB,fun k x => by simpa using hb k x⟩
  | succ n ih =>
    apply successor_bound (A.mode_smooth d) n N
    intro v
    simp_rw [A.derivative_mode]
    exact ih (A.partialAlong v)

end Profile
end BerryTabor.Stationary
