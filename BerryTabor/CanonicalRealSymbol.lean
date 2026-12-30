module

public import BerryTabor.CanonicalHermitian
public import BerryTabor.RareFourierRecover
public import BerryTabor.ConcentrationStationarySum
public import BerryTabor.MatchingLocalFourierHermitian

@[expose] public section


/-! # Real angular amplitudes derived from the exact patch operators -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} {W : Window F}

open Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

namespace Window.Column
variable (C D : W.Column)

namespace Product
variable {C D}


local instance realProductCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance realProductProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem real_symbol (R : Product C D) (hh : R.Hermitian) :
    ∃ s : Polar.Amplitudes m,
      (∀ j x, Continuous (s j x)) ∧
      (∀ j x w, R.series.coeff j x w = mFourierCoeff (fun v => (s j x v : ℂ)) w) ∧
      ∀ θ k, Polar.Matrices k θ (Polar.pair (C.A θ) (D.A θ)) s := by
  have he (j : ℕ) (x : E m) : ∃ f : Angular.Angle m → ℝ, Continuous f ∧
      ∀ w, R.series.coeff j x w = mFourierCoeff (fun v => (f v : ℂ)) w := by
    obtain ⟨B,hB,_,hb⟩ := R.series.summable j
    exact Polar.recover _ (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb x) hB)
      (R.series.hermitian hh j x)
  choose s hs h using he
  exact ⟨s,hs,h,fun θ k => R.matrices θ k s (fun j _ => h j)⟩

end Product
end Window.Column
end BerryTabor.Canonical