module

public import BerryTabor.StationarySlopes

@[expose] public section


/-! # Exact first derivative along a line for parameterized Fourier integrals -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]


namespace Family

theorem along (A : Family P m) (p d : P) (t : ℝ) :
    A.bundle (p+t • d) - A.bundle p = t • (A.diff p d).bundle (p+t • d) := by
  ext x
  let L : P →L[ℝ] ℂ := Hadamard.quotient (A.shift p) (x,p+t • d-p)
  change A.a (p+t • d,x) - A.a (p,x) = t • L d
  rw [← map_smul]
  unfold L
  rw [add_sub_cancel_left,Hadamard.quotient_eq (A.shift_smooth p)]
  simp [shift]

theorem fourier_deriv (A : Family P m) (w : E m) (p d : P) (h : ℝ) :
    HasDerivAt (fun t : ℝ => 𝓕 (A.bundle (p+t • d)) w)
      (𝓕 ((A.variation d).bundle (p+h • d)) w) h := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  let B := A.diff (p+h • d) d
  have hc : Continuous (fun t : ℝ => 𝓕 (B.bundle (p+h • d + t • d)) w) := by
    have hu : Continuous (fun a : Amp m => 𝓕 a) := FourierTransform.continuous_fourier
    have hv := (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (E m) ℂ).continuous
    have hg : Continuous (fun t : ℝ => p+h • d+t • d) := by fun_prop
    have hg' := hv.comp (hu.comp (B.continuous.comp hg))
    exact hg'.eval_const w
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  simp only [zero_smul,add_zero,B,A.self] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [add_smul,← add_assoc,sub_eq_iff_eq_add.mp (A.along _ _ _),
    FourierTransform.fourier_add,FourierTransform.fourier_smul,add_apply,
    add_sub_cancel_right,smul_apply,inv_smul_smul₀ ht]

end Family
end BerryTabor.Stationary
