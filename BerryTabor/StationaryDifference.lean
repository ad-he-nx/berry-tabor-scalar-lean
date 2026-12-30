module

public import BerryTabor.StationarySlopes

@[expose] public section


/-! # Exact first differences of the stationary flow -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff

variable {m : ℕ} (q : Fin m → ℝ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Family
open Morse
variable (A : Family P m) [FiniteDimensional ℝ P]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ P) (τ : P →L[ℝ] ℝ)

def coordinate (i : ι) := (b.coord i).toContinuousLinearMap

theorem difference (r p : P) :
    A.bundle r - A.bundle p = ∑ i, coordinate b i (r-p) • (A.diff p (b i)).bundle r := by
  ext x
  rw [sub_apply,sum_apply]
  simp only [smul_apply]
  let L : P →L[ℝ] ℂ := Hadamard.quotient (A.shift p) (x,r-p)
  have he : L (r-p) = A.a (r,x) - A.a (p,x) := by
    unfold L
    rw [Hadamard.quotient_eq (A.shift_smooth p)]
    simp [shift]
  change A.a (r,x) - A.a (p,x) = ∑ i, b.repr (r-p) i • L (b i)
  rw [← he]
  conv_lhs => rw [← b.sum_repr (r-p)]
  simp only [map_sum,map_smul]

def value (p : P) := evolve q (A.bundle p) (τ p)

omit [FiniteDimensional ℝ P] in
theorem value_continuous : Continuous (A.value q τ) :=
  continuous_flow q A.continuous τ.continuous


def delta (p r : P) : P →L[ℝ] ℂ :=
  ∑ i, (coordinate b i).smulRight ((A.diff p (b i)).value q τ r)

theorem delta_continuous (p : P) : Continuous (A.delta q b τ p) := by
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ P ℂ (coordinate b i)).continuous.comp
      ((A.diff p (b i)).value_continuous q τ)

theorem delta_apply (p r : P) :
    A.value q τ r - evolve q (A.bundle p) (τ r) = A.delta q b τ p r (r-p) := by
  change functional q (τ r) (A.bundle r) - functional q (τ r) (A.bundle p) = _
  rw [← map_sub,A.difference b]
  simp only [map_sum,map_smul,delta,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

end Family
end BerryTabor.Stationary

