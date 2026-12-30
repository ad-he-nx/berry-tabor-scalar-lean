module

public import BerryTabor.MatchingLocalFourierPull

@[expose] public section


/-! # Multiplication by a chart cutoff on complex L² -/
noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal

variable {T : Type} [MeasurableSpace T] {ν : Measure T}

structure SquareCut (T : Type) [MeasurableSpace T] where
  val : T → ℝ
  measurable : Measurable val
  bound : ∀ t, |val t| ≤ 1

namespace SquareCut

variable (f : SquareCut T)

theorem sq_bound (t : T) : (f.val t)^2 ≤ 1 :=
  by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (f.bound t) 2

def raw (u : Lp ℂ 2 ν) (t : T) := (f.val t:ℂ) * u t

theorem pointwise (u : Lp ℂ 2 ν) (t : T) : ‖f.raw u t‖ ≤ ‖u t‖ := by
  rw [raw,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (f.bound _)

theorem raw_mem (u : Lp ℂ 2 ν) : MemLp (f.raw u) 2 ν := by
  have hm : Measurable (f.raw u) := (Complex.continuous_ofReal.measurable.comp f.measurable).mul
    (Lp.stronglyMeasurable u).measurable
  exact (Lp.memLp u).mono hm.aestronglyMeasurable (.of_forall (f.pointwise u))

def lift (u : Lp ℂ 2 ν) := (f.raw_mem u).toLp (f.raw u)

theorem ae_lift (u : Lp ℂ 2 ν) : ∀ᵐ t ∂ν, f.lift u t = (f.val t:ℂ) * u t :=
  (f.raw_mem u).coeFn_toLp

def linear (ν : Measure T) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν where
  toFun := f.lift
  map_add' u v := by
    apply Lp.ext
    filter_upwards [f.ae_lift (u+v),Lp.coeFn_add (f.lift u) (f.lift v),f.ae_lift u,
      f.ae_lift v,Lp.coeFn_add u v] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.add_apply,h₃,h₄,h₅,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [f.ae_lift (c•u),Lp.coeFn_smul c (f.lift u),f.ae_lift u,
      Lp.coeFn_smul c u] with t h₁ h₂ h₃ h₄
    rw [h₁,RingHom.id_apply,h₂,Pi.smul_apply,h₃,h₄,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_left_comm]

def op (ν : Measure T) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (f.linear ν).mkContinuous 1 fun u => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [f.ae_lift u] with t ht
    change ‖f.lift u t‖ ≤ ‖u t‖
    rw [ht]
    exact f.pointwise u t

theorem op_apply (u : Lp ℂ 2 ν) : ∀ᵐ t ∂ν, f.op ν u t = (f.val t:ℂ) * u t := f.ae_lift u

theorem selfAdjoint (ν : Measure T) : (f.op ν).adjoint = f.op ν := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.op_apply u,f.op_apply v] with t hu hv
  rw [hu,hv,← smul_eq_mul,inner_smul_right,← smul_eq_mul (f.val t:ℂ) (u t),
    inner_smul_left,Complex.conj_ofReal]

theorem norm_sq (u : Lp ℂ 2 ν) (hu : ∀ᵐ t ∂ν, ‖u t‖ = 1) :
    ‖f.op ν u‖^2 = ∫ t, (f.val t)^2 ∂ν := by
  rw [l2_sq]
  apply integral_congr_ae
  filter_upwards [f.op_apply u,hu] with t he ht
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,ht,mul_one,sq_abs]

theorem integrable [IsFiniteMeasure ν] : Integrable (fun t => (f.val t)^2) ν := by
  refine (integrable_const (1:ℝ)).mono' (f.measurable.pow_const 2).aestronglyMeasurable ?_
  exact .of_forall fun t => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (f.sq_bound t)

end SquareCut
end BerryTabor.Toroidal
