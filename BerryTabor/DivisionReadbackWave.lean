module

public import BerryTabor.DivisionReadbackLaw

@[expose] public section


/-! # The complete symbol as a Schwartz convolution of a full left symbol -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a : ℝ → E d × E d → ℂ} {H : X → ℝ} {σ : Plane.Spatial d} {N : ℕ}
    {W : ChartWindow P}

open Plane Plane.Tail
open scoped FourierTransform
open Division.Temp

namespace ChartWindow

def convolved (W : ChartWindow P) (a : ℝ → E d × E d → ℂ) (h : ℝ) (ξ x : E d) :=
  ∫ t : E d, (𝓕 W.ρ.schwartz) t *
    (a h (x,ξ + h • t) * Bilinear.oscillation 1 ⟪x,t⟫)

omit [BorelSpace M] in
theorem convolved_zero (x ξ : E d) :
    W.convolved a 0 ξ x = a 0 (x,ξ) * W.ρ.val x := by
  have hh : (𝓕⁻ (𝓕 W.ρ.schwartz)) x = (W.ρ.val x : ℂ) := by
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at hh
  rw [convolved,← hh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [zero_smul,add_zero,osc_formula,real_inner_comm t x,smul_eq_mul]
  ring


omit [BorelSpace M] in
theorem convolved_wave (h : ℝ) (s x : E d) :
    Tail.action (a h) h (W.ρ.wave s) x =
      W.convolved a h (h • s) x * Bilinear.oscillation 1 ⟪x,s⟫ := by
  rw [Tail.action,← integral_add_right_eq_self _ s,convolved,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  have he : Bilinear.oscillation 1 ⟪x,t+s⟫ =
      Bilinear.oscillation 1 ⟪x,t⟫ * Bilinear.oscillation 1 ⟪x,s⟫ := by
    rw [osc_formula,osc_formula,osc_formula,← Complex.exp_add,inner_add_right]
    congr 1
    push_cast
    ring
  simp only [Tail.term,Cut.fourier_wave,add_sub_cancel_right,he,smul_add]
  rw [add_comm (h • t)]
  ring

theorem Exact.euclidean (e : W.Exact Q H N σ a)
    {V : Set (E d)} (hi : V ⊆ tsupport W.ρ.val) :
    Coordinate.Euclidean (P.raw W.i) (P.chart W.i).forward.pull W.ρ V Q (W.convolved a) := by
  filter_upwards [e.read] with h hh
  intro s
  obtain ⟨v,hv,he⟩ := hh _ (W.ρ.wave_support s)
  refine ⟨v,hv,?_⟩
  filter_upwards [he] with x hx
  intro h
  rw [hx (hi h),convolved_wave]

end ChartWindow
end BerryTabor.Canonical.Unity
