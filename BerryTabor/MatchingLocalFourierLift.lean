module

public import BerryTabor.MatchingLocalFourierExterior

@[expose] public section


/-! # Fourier coefficients of a compact Euclidean packet in one chart -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular Stationary
open Rare.Box (Point Label)
open scoped ContDiff RealInnerProductSpace FourierTransform

variable {d : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ}

open IntegralActions (coord)

def cell (o : Point d) := {x : E d | ∀ i, x i ∈ Ioc (o i) (o i + 1)}

def Lift (v : C(Angle d,ℂ)) (u : E d → ℂ) (o : Point d) :=
  ∀ x, u x = (cell o).indicator (v ∘ torus) x

theorem negative_character {h : ℝ} (hh : 0 < h) (k : Label d) (x : E d) :
    mFourier (-k) (torus x) = Bilinear.oscillation h (-⟪momentum h k,x⟫) := by
  have he : momentum h k = -h • momentum 1 (-k) := by
    ext i
    rw [momentum_apply,PiLp.smul_apply,momentum_apply,Pi.neg_apply,Int.cast_neg,smul_eq_mul]
    ring
  rw [character,he,real_inner_smul_left,real_inner_comm,Bilinear.oscillation]
  congr 1
  push_cast
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

theorem Lift.coefficient {v : C(Angle d,ℂ)} {u : E d → ℂ} {o : Point d}
    (hv : Lift v u o) (k : Label d) {h : ℝ} (hh : 0 < h) :
    mFourierCoeff v k = ∫ x, u x * Bilinear.oscillation h (-⟪momentum h k,x⟫) := by
  rw [mFourierCoeff_eq_integral v k o,← integral_indicator
      (MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)),
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x =>
        u x * Bilinear.oscillation h (-⟪momentum h k,x⟫))]
  apply integral_congr_ae
  filter_upwards with x
  let y := WithLp.toLp 2 x
  change _ = u y * Bilinear.oscillation h (-⟪momentum h k,y⟫)
  rw [hv,← negative_character hh]
  by_cases hx : y ∈ cell o
  · rw [indicator_of_mem (show x ∈ {f : Point d | ∀ i, f i ∈ Ioc (o i) (o i + 1)} from hx),indicator_of_mem hx,
      smul_eq_mul,mul_comm]
    rfl
  rw [indicator_of_notMem (show x ∉ {f : Point d | ∀ i, f i ∈ Ioc (o i) (o i + 1)} from hx),
    indicator_of_notMem hx,zero_mul]

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsLocallyFiniteMeasure ν]

theorem packet_coefficient (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {h : ℝ} (hh : 0 < h)
    {v : C(Angle d,ℂ)} {o : Point d} (hv : Lift v (Left.packet ν φ a h) o) (k : Label d) :
    mFourierCoeff v k = ∫ z, oscillatoryCoeff φ a h z (momentum h k) ∂ν := by
  let ξ := momentum h k
  let F (z : Z) (x : E d) := a (h,x,z) * Bilinear.oscillation h (φ (x,z) - ⟪ξ,x⟫)
  have he : Continuous (Function.uncurry F) := by
    have := hφ.continuous
    have := ha.continuous
    unfold F Function.uncurry Bilinear.oscillation
    fun_prop
  have hi : Integrable (Function.uncurry F) (ν.prod volume) := by
    apply he.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.image (show Continuous (fun p : Left.Params d Z => (p.2.2,p.2.1)) by fun_prop))
    rintro ⟨z,x⟩ hx
    exact ⟨(h,x,z),subset_closure (left_ne_zero_of_mul hx),rfl⟩
  rw [hv.coefficient k hh]
  change _ = ∫ z, ∫ x, F z x ∂volume ∂ν
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [Left.packet,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  simp only [F,Left.wave,sub_eq_add_neg,Left.character,ξ,mul_assoc]

theorem packet_decay (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ h : ℝ, 0 < h → ∀ v : C(Angle d,ℂ), ∀ o : Point d, Lift v (Left.packet ν φ a h) o →
      ∀ k, R ≤ ‖momentum h k‖ → ‖mFourierCoeff v k‖ ≤ C * (h / ‖momentum h k‖)^N := by
  obtain ⟨R,hr,he⟩ := exterior_decay hφ ha hc
  let K := (fun z : Left.Params d Z => z.2.2) '' tsupport a
  have hk : IsCompact K := hc.image (continuous_snd.comp continuous_snd)
  refine ⟨R,hr,fun N => ?_⟩
  obtain ⟨B,hB,hb⟩ := he N
  refine ⟨B*ν.real K,mul_nonneg hB measureReal_nonneg,?_⟩
  intro h hh v o hv k hξ
  let g (z : Z) := oscillatoryCoeff φ a h z (momentum h k)
  have hg (z) (hz : z ∉ K) : g z = 0 := by
    have h₀ (x) : a (h,x,z) = 0 := image_eq_zero_of_notMem_tsupport (fun hn => hz ⟨_,hn,rfl⟩)
    simp [g,oscillatoryCoeff,h₀]
  rw [packet_coefficient ν hφ ha hc hh hv k,← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  rw [mul_right_comm B]
  exact norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (fun z _ => hb h hh z _ hξ)

end BerryTabor.Toroidal.FourierLocal
