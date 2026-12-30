module

public import BerryTabor.MorseJets
public import BerryTabor.RareHadamard

@[expose] public section


/-! # Dependence of the normalized quadratic oscillatory integral on both inputs -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff

variable {m : ℕ} (q : Fin m → ℝ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def functional (h : ℝ) : Amp m →ₗ[ℝ] ℂ where
  toFun a := evolve q a h
  map_add' a b := by
    have H := integral_add (integrand_int q a h) (integrand_int q b h)
    simp only [evolve,FourierTransform.fourierInv_add,add_apply,add_mul]
    exact H
  map_smul' t a := by
    have H := integral_smul (μ := volume) t (integrand q a h)
    simp only [evolve, FourierTransform.fourierInv_smul,smul_apply,smul_mul_assoc,RingHom.id_apply]
    exact H

omit [NormedSpace ℝ P] in
theorem continuous_flow {a : P → Amp m} (ha : Continuous a) {τ : P → ℝ}
    (ht : Continuous τ) : Continuous (fun p => evolve q (a p) (τ p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : Continuous (fun x => mass (a x - a p)) :=
    continuous_mass.comp (ha.sub continuous_const)
  have he : ContinuousAt (fun x => evolve q (a p) (τ x)) p :=
    (flow_deriv q _ _).continuousAt.comp ht.continuousAt
  have hz : Tendsto (fun x => mass (a x - a p)) (𝓝 p) (𝓝 0) := by
    simpa [mass] using hc.tendsto p

  have hd : Tendsto (fun x => evolve q (a x) (τ x) - evolve q (a p) (τ x)) (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards with x
    change ‖functional q (τ x) (a x) - functional q (τ x) (a p)‖ ≤ _
    rw [← map_sub]
    exact flow_bound _ _ _
  simpa only [ContinuousAt,zero_add,sub_add_cancel] using hd.add he.tendsto

theorem slope {A : P → P →L[ℝ] ℂ} {b : P → ℂ} {p : P}
    (hc : Continuous A) (he : ∀ x, b x - b p = A x (x-p)) :
    HasFDerivAt b (A p) p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hc.continuousAt.eventually (Metric.ball_mem_nhds (A p) hε)] with x hx
  rw [he,← sub_apply]
  exact ((A x - A p).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (by simpa only [dist_eq_norm] using le_of_lt (Metric.mem_ball.mp hx))
    (norm_nonneg _))

end BerryTabor.Stationary

