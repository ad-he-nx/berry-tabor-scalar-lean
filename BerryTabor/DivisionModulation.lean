module

public import BerryTabor.DivisionLocalization

@[expose] public section


/-! # The standard local left formula on modulations of a spatial cutoff -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

namespace Cut
variable (ρ : Cut (E d))

def wave (s : E d) : Amp d :=
  let hc : HasCompactSupport (fun x => profile (bump ρ).val 0 (s,x)) :=
    HasCompactSupport.of_support_subset_isCompact ρ.compact
      (fun _ hx => subset_closure (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)))
  hc.toSchwartzMap ((smooth_profile (bump ρ).smooth 0).comp
    (contDiff_const.prodMk contDiff_id))

theorem wave_eq (s x : E d) :
    ρ.wave s x = ρ.schwartz x * Bilinear.oscillation 1 ⟪x,s⟫ := rfl

theorem wave_support (s : E d) : tsupport (ρ.wave s : E d → ℂ) ⊆ tsupport ρ.val :=
  closure_minimal (fun _ hx => subset_closure
    (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx))) (isClosed_tsupport _)

theorem wave_continuous : Continuous ρ.wave :=
  schwartz_continuous ρ.wave (Morse.slice_family (smooth_profile (bump ρ).smooth 0)).joint
    ρ.compact ρ.wave_support

theorem wave_norm (s : E d) : ‖(ρ.wave s).toLp 2‖ = ‖ρ.schwartz.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp,SchwartzMap.norm_toLp]
  congr 1
  apply eLpNorm_congr_norm_ae (ρ.wave s).continuous.aestronglyMeasurable
    ρ.schwartz.continuous.aestronglyMeasurable
  filter_upwards with x
  simp only [wave_eq,norm_mul,norm_osc,mul_one]

theorem wave_packet (h : ℝ) (s : E d) :
    (ρ.wave s).toLp 2 = (bump ρ).packet h s := by
  apply Lp.ext
  filter_upwards [(ρ.wave s).coeFn_toLp (p := 2) (by norm_num),((bump ρ).mem h s).coeFn_toLp] with x hx hy
  rw [hx,Spatial.packet,hy]
  rfl

theorem fourier_wave (s t : E d) : (𝓕 (ρ.wave s)) t = (𝓕 ρ.schwartz) (t-s) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq',Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_eq,Temp.osc_formula,smul_eq_mul,smul_eq_mul,mul_left_comm,
    ← Complex.exp_add,mul_comm (ρ.schwartz x),inner_sub_right]
  congr 2
  push_cast
  ring

end Cut

def Spatial.left (σ : Spatial d) (h : ℝ) (u : Amp d) (x : E d) :=
  ∫ t, (𝓕 u) t * profile σ.val h (t,x)

theorem Spatial.left_wave (ρ : Cut (E d)) (hσ : HasTemperateGrowth σ.val) (h : ℝ)
    (s x : E d) :
    σ.left h (ρ.wave s) x = (σ.localized ρ hσ).modulated h s x := by
  rw [left,← integral_add_right_eq_self _ s,modulated,profile]
  simp only [localized,Temp.avg,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  have he : Bilinear.oscillation 1 ⟪x,t+s⟫ =
      Bilinear.oscillation 1 ⟪x,t⟫ * Bilinear.oscillation 1 ⟪x,s⟫ := by
    rw [Temp.osc_formula,Temp.osc_formula,Temp.osc_formula,← Complex.exp_add,inner_add_right]
    congr 1
    push_cast
    ring
  simp only [Cut.fourier_wave,add_sub_cancel_right,profile,he,Temp.raw,Temp.translate,smul_add,
    smul_eq_mul]
  rw [add_comm (h • t)]
  ring

end BerryTabor.Canonical.Transport.Plane
