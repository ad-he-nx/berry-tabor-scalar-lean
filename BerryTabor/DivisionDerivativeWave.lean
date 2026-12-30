module

public import BerryTabor.DivisionDerivativeSlice

@[expose] public section


/-! # Uniform polynomial bounds on a translated plane wave -/
noncomputable section
namespace BerryTabor.Canonical.Division.Sample
open Stationary MeasureTheory Set Topology Filter Function
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box renaming Point → VecP
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n k : ℕ} {r h : ℝ} {a : ℝ → E d × E d → ℂ}

def phase (t : E d) (y : VecP d) :=
  Bilinear.oscillation 1 ⟪(coord d).symm y,t⟫

theorem phase_growth :
    HasTemperateGrowth (fun w : VecP d × E d => phase w.2 w.1) :=
  Temp.osc ((coord d).symm.toContinuousLinearMap.hasTemperateGrowth.comp
    (ContinuousLinearMap.fst ℝ (VecP d) (E d)).hasTemperateGrowth)
    (ContinuousLinearMap.snd ℝ (VecP d) (E d)).hasTemperateGrowth

theorem phase_smooth (t : E d) : ContDiff ℝ ∞ (phase t) :=
  (Temp.osc (coord d).symm.toContinuousLinearMap.hasTemperateGrowth (.const t)).1

theorem phase_uniform (t : E d) (y : VecP d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (phase t) y‖ = ‖iteratedFDeriv ℝ n (phase t) 0‖ := by
  have he : (fun z => phase t (y+z)) = (phase t y) • phase t := by
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,phase]
    rw [Temp.osc_formula,Temp.osc_formula,Temp.osc_formula,← Complex.exp_add,map_add,inner_add_left]
    congr 1
    push_cast
    ring
  have hs : ContDiffAt ℝ n (phase t) 0 := ((phase_smooth t).of_le (by simp)).contDiffAt

  have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := phase t) n y 0
  rw [he,add_zero,iteratedFDeriv_const_smul_apply hs] at ht
  rw [← ht,norm_smul,phase,norm_osc,one_mul]

theorem wave_bound (d n : ℕ) :
    ∃ (l : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ i ≤ n, ∀ t : E d, ∀ y,
      ‖iteratedFDeriv ℝ i (phase t) y‖ ≤ D * (1 + ‖t‖)^l := by
  obtain ⟨l,D,hD,hh⟩ := Temp.sliced_estimate (phase_growth (d := d)) n
  exact ⟨l,D,hD,fun i hi t y => (phase_uniform t y i).trans_le (hh i hi t)⟩

end BerryTabor.Canonical.Division.Sample
