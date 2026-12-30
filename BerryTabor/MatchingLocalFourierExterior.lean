module

public import BerryTabor.LeftIntegral
public import BerryTabor.RareNonstationaryUniform
public import BerryTabor.MatchingLocalFourierConvolution

@[expose] public section


/-!
# Rapid Fourier decay outside the compact momentum range

Rescaling by the length of the momentum leaves a compact family of
directions and a uniformly nonstationary phase on the original support.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular Stationary
open Rare.Box (Point Label)
open scoped ContDiff RealInnerProductSpace FourierTransform

variable {d : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ}

open Cube

def exterior (φ : E d × Z → ℝ) (z : Z) (t : ℝ) (w₀ x : E d) :=
  t * φ (x,z) - ⟪w₀,x⟫

theorem exterior_regular (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x z h, (h,x,z) ∈ tsupport a →
      ∀ t : ℝ, 0 ≤ t → t ≤ R⁻¹ → ∀ w₀ : E d, ‖w₀‖ = 1 →
        fderiv ℝ (exterior φ z t w₀) x ≠ 0 := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (((hφ.continuous_fderiv (by simp)).comp
      (continuous_snd : Continuous (Prod.snd (α := ℝ) (β := E d × Z)))).continuousOn)
  let R := |B|+2
  have hr : 1 ≤ R := by unfold R; linarith [abs_nonneg B]
  refine ⟨R,hr,?_⟩
  intro x z h hx t ht ht' w₀ hw he
  have hf := ((hφ.differentiable (by simp)) (x,z)).hasFDerivAt.comp (f := fun y => (y,z)) x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const z x))
  have hg := (hf.const_mul t).sub ((innerSL ℝ w₀).hasFDerivAt (x := x))
  have heq : fderiv ℝ (exterior φ z t w₀) x = _ := hg.fderiv
  have hv := DFunLike.congr_fun (he.symm.trans heq) w₀
  simp only [zero_apply,sub_apply,
    smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,innerSL_apply_apply,
    real_inner_self_eq_norm_sq,hw,one_pow] at hv
  have hb : ‖fderiv ℝ φ (x,z)‖ ≤ B := hB (h,x,z) hx
  have hy : fderiv ℝ φ (x,z) (w₀,0) ≤ |B| := by
    refine (le_abs_self _).trans (((fderiv ℝ φ (x,z)).le_opNorm _).trans ?_)
    rw [Prod.norm_def,hw,norm_zero,max_eq_left zero_le_one,mul_one]
    exact hb.trans (le_abs_self _)
  have hz : t*|B| < 1 := by
    refine (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans_lt ?_
    rw [inv_mul_lt_iff₀ (lt_of_lt_of_le zero_lt_one hr)]
    unfold R
    linarith
  linarith only [hv,hz,mul_le_mul_of_nonneg_left hy ht]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
def oscillatoryCoeff (φ : E d × Z → ℝ) (a : Left.Params d Z → ℂ)
    (h : ℝ) (z : Z) (ξ : E d) :=
  ∫ x, a (h,x,z) * Bilinear.oscillation h (φ (x,z) - ⟪ξ,x⟫)

theorem exterior_decay (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ h : ℝ, 0 < h → ∀ z ξ, R ≤ ‖ξ‖ →
        ‖oscillatoryCoeff φ a h z ξ‖ ≤ C * (h / ‖ξ‖)^N := by
  obtain ⟨R,hr,hf⟩ := exterior_regular hφ hc
  let K := (Icc 0 R⁻¹) ×ˢ Metric.sphere (0:E d) 1
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  let F (z : (↥K × ℝ × Z)) := exterior φ z.2.2 z.1.val.1 z.1.val.2
  let G (z : (↥K × ℝ × Z)) (x : E d) := a (z.2.1,x,z.2.2)
  have hF : Family F := by
    have hu : Family (fun z : (↥K × ℝ × Z) => fun x : E d => φ (x,z.2.2)) :=
      (Family.constant hφ).comp ((Family.constant contDiff_id).prodMk
        (Family.param (by fun_prop)))
    have hv : Family (fun z : (↥K × ℝ × Z) => fun x : E d => ⟪z.1.val.2,x⟫) :=
      (Family.param (show Continuous (fun z : (↥K × ℝ × Z) => innerSL ℝ z.1.val.2) by fun_prop)).clm_apply
        (Family.constant contDiff_id)
    exact ((Family.param (show Continuous (fun z : (↥K × ℝ × Z) => z.1.val.1) by fun_prop)).mul hu).sub hv
  have hG : Family G :=
    (Family.constant ha).comp ((Family.param (show Continuous (fun z : (↥K × ℝ × Z) => z.2.1) by fun_prop)).prodMk
      ((Family.constant contDiff_id).prodMk
        (Family.param (show Continuous (fun z : (↥K × ℝ × Z) => z.2.2) by fun_prop))))
  have hg : HasCompactSupport (Function.uncurry G) := by
    let T (u : ↥K × Left.Params d Z) : (↥K × ℝ × Z) × E d := ((u.1,u.2.1,u.2.2.2),u.2.2.1)
    have : CompactSpace (↥K) := isCompact_iff_compactSpace.mp hk
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_univ.prod hc).image (show Continuous T by unfold T; fun_prop)) ?_
    rintro ⟨⟨w,h,z⟩,x⟩ hz
    exact ⟨(w,h,x,z),⟨mem_univ _,subset_closure hz⟩,rfl⟩
  have hn (p : (↥K × ℝ × Z) × E d) (hp : p ∈ tsupport (Function.uncurry G)) :
      fderiv ℝ (F p.1) p.2 ≠ 0 := by
    have hu : (p.1.2.1,p.2,p.1.2.2) ∈ tsupport a := by
      exact closure_minimal (t := (fun q : (↥K × ℝ × Z) × E d => (q.1.2.1,q.2,q.1.2.2)) ⁻¹' tsupport a)
        (fun _ hx => subset_closure hx) ((isClosed_tsupport _).preimage (by fun_prop)) hp
    exact hf _ _ _ hu _ p.1.1.property.1.1 p.1.1.property.1.2 _
      (by simpa only [Metric.mem_sphere,dist_zero_right] using p.1.1.property.2)
  refine ⟨R,hr,fun N => ?_⟩
  obtain ⟨B,hB,hb⟩ := Nonstationary.decay volume hF hG hg hn N
  refine ⟨B * ((2*Real.pi)⁻¹)^N,by positivity,?_⟩
  intro h hh z ξ hξ
  have hp := zero_lt_one.trans_le (hr.trans hξ)
  let w : ↥K := ⟨(‖ξ‖⁻¹,‖ξ‖⁻¹ • ξ),⟨⟨by positivity,inv_anti₀
    (zero_lt_one.trans_le hr) hξ⟩,by
      simp only [Metric.mem_sphere,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']⟩⟩
  let t := (2*Real.pi)⁻¹ * (h/‖ξ‖)
  have ht : 0 < t := by unfold t; positivity
  have he : oscillatoryCoeff φ a h z ξ = Nonstationary.osc volume (F (w,h,z)) (G (w,h,z)) t := by
    apply integral_congr_ae
    filter_upwards with x
    unfold F G Nonstationary.wave Bilinear.oscillation exterior
    simp only [w,t,real_inner_smul_left]
    congr 2
    push_cast
    have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
    have hξ' := Complex.ofReal_ne_zero.mpr hp.ne'
    have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [he]
  exact (hb _ _ ht).trans_eq (by unfold t; rw [mul_pow,mul_assoc])

end BerryTabor.Toroidal.FourierLocal
