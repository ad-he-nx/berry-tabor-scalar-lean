module

public import BerryTabor.StationaryProfileMode

@[expose] public section


/-! # Polynomial factors from the normalized direction -/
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


omit [FiniteDimensional ℝ P] in
theorem fast_power {f : lattice m → P → ℂ} (hf : Fast f) (j : ℕ) :
    Fast (fun k x => ((1+‖k‖ : ℝ) : ℂ)^j * (f k x / j.factorial)) := by
  let c (k : lattice m) := ((1+‖k‖ : ℝ) : ℂ)^j * (j.factorial : ℂ)⁻¹
  have he : (fun k x => ((1+‖k‖ : ℝ) : ℂ)^j * (f k x / j.factorial)) =
      (fun k x => c k • f k x) := by
    funext k x
    rw [smul_eq_mul,div_eq_mul_inv]
    unfold c
    ring
  rw [he]
  refine ⟨fun k => (contDiff_const (c := c k)).smul (hf.smooth k),?_⟩
  intro n N
  obtain ⟨B,hB,hb⟩ := hf.bound n (j+N)
  refine ⟨_,hB.mul_left ‖(j.factorial : ℂ)⁻¹‖,fun k x => ?_⟩
  change ‖iteratedFDeriv ℝ n (c k • f k) x‖ * _ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hf.smooth k).of_le (by simp)).contDiffAt,norm_smul]
  unfold c
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb k x) (norm_nonneg _))
  rw [pow_add]
  exact le_of_eq (by ring)

end Profile
end BerryTabor.Stationary
