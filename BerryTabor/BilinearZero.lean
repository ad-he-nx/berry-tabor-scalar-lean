module

public import BerryTabor.RareHadamard
public import BerryTabor.StationaryEvolution

@[expose] public section


/-! # The translation on the zero section -/
noncomputable section
namespace BerryTabor.Bilinear
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × E m → ℝ} {a : P × E m × E m → ℂ}

omit [FiniteDimensional ℝ P] in
theorem quotient_zero (f : P × E m → ℝ) (p : P) (v : E m) :
    Hadamard.quotient f (p,0) v = fderiv ℝ f (p,0) (0,v) := by
  simp only [Hadamard.quotient,Hadamard.average,Hadamard.fiber,smul_zero,
    setIntegral_const,Measure.real,Real.volume_Ioc]
  simp

end BerryTabor.Bilinear

