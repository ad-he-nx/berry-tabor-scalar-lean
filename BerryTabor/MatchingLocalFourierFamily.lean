module

public import BerryTabor.MatchingLocalFourierPlacement
public import BerryTabor.MatchingLocalFourierUnbounded

@[expose] public section


/-! # Uniform packets over a locally bounded family of parameter measures -/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

open IntegralActions (coord)
open Stationary (E Amp)

variable {d : ℕ}

open scoped RealInnerProductSpace
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] {ι : Type} {ν : ι → Measure Z}
    [∀ i, IsLocallyFiniteMeasure (ν i)]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ} {b : Left.Data d → ℂ}
    {K : Set (E d)}

def Family (ν : ι → Measure Z) :=
  ∀ ⦃K : Set Z⦄, IsCompact K → ∃ D : ℝ, 0 ≤ D ∧ ∀ i, (ν i).real K ≤ D

theorem Family.bound (S : Family ν) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (φ : E d × Z → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i h x, ‖Left.packet (ν i) φ a h x‖ ≤ B := by
  let K := (fun z : Left.Params d Z => z.2.2) '' tsupport a
  have hk : IsCompact K := hc.image (continuous_snd.comp continuous_snd)
  obtain ⟨D,hD,hd⟩ := S hk
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ha.continuous.continuousOn
  refine ⟨max C 0 * D,by positivity,fun i h x => ?_⟩
  have hg (z) (hz : z ∉ K) : Left.wave φ a h z x = 0 := by
    have h₀ : a (h,x,z) = 0 := image_eq_zero_of_notMem_tsupport (fun hn => hz ⟨_,hn,rfl⟩)
    simp [Left.wave,h₀]
  rw [Left.packet,← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd i) (le_max_right C 0))
  apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
  intro z _
  have hu : ‖Bilinear.oscillation h (φ (x,z))‖ = 1 := by
    simp [Bilinear.oscillation,Complex.norm_exp,Complex.div_re,mul_assoc]
  rw [Left.wave,norm_mul,hu,mul_one]
  by_cases hz : (h,x,z) ∈ tsupport a
  · exact (hC _ hz).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
  exact le_max_right _ _

theorem Family.decay (S : Family ν) (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ h : ℝ, 0 < h → ∀ v : C(Angle d,ℂ), ∀ o : Point d, Lift v (Left.packet (ν i) φ a h) o →
      ∀ k, R ≤ ‖momentum h k‖ → ‖mFourierCoeff v k‖ ≤ C * (h / ‖momentum h k‖)^N := by
  obtain ⟨R,hr,he⟩ := exterior_decay hφ ha hc
  let K := (fun z : Left.Params d Z => z.2.2) '' tsupport a
  have hk : IsCompact K := hc.image (continuous_snd.comp continuous_snd)
  obtain ⟨D,hD,he'⟩ := S hk
  refine ⟨R,hr,fun N => ?_⟩
  obtain ⟨B,hB,hb⟩ := he N
  refine ⟨B*D,mul_nonneg hB hD,?_⟩
  intro i h hh v o hv k hξ
  let g (z : Z) := oscillatoryCoeff φ a h z (momentum h k)
  have hg (z) (hz : z ∉ K) : g z = 0 := by
    have h₀ (x) : a (h,x,z) = 0 := image_eq_zero_of_notMem_tsupport (fun hn => hz ⟨_,hn,rfl⟩)
    simp [g,oscillatoryCoeff,h₀]
  rw [packet_coefficient (ν i) hφ ha hc hh hv k,← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  rw [mul_right_comm B]
  refine (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (fun z _ => hb h hh z _ hξ)).trans ?_
  exact mul_le_mul_of_nonneg_left (he' i) (by positivity)


def SliceSupported (a c : Left.Params d Z → ℂ) :=
  ∀ h : ℝ, 0 < h → ∀ z, (∀ x, a (h,x,z) = 0) → ∀ x, c (h,x,z) = 0

theorem Family.compose_torus (S : Family ν) (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ c : Left.Params d Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ SliceSupported a c ∧
      (∀ x z ξ, (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) →
        c (0,x,z) = b (0,x,ξ) * a (0,x,z)) ∧
      ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ i, ∀ h : ℝ, 0 < h → ∀ x : E d, ∀ q : Point d → Angle d → ℂ,
        (∀ ξ, q (coord d ξ) (torus x) = b (h,x,ξ)) →
        ∀ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) →
        (∀ y : E d, ‖y‖ < r → v (torus (x+y)) = Left.packet (ν i) φ a h (x+y)) →
        ‖pointValue q v h (torus x) - Left.packet (ν i) φ c h x‖ ≤ C*h^N*(‖v‖+1) := by
  obtain ⟨c,hc,hcc,he,hp⟩ := Left.compose_packet hφ ha hca hb hcb
  obtain ⟨D,hD,hd⟩ := S.bound hca ha φ
  refine ⟨c,hc,hcc,?_,hp,fun r hr N => ?_⟩
  · intro h hh z hz x
    have hu := he (Measure.dirac z) h hh x
    simpa [Left.packet,Left.wave,hz,Left.action,Bilinear.oscillation,Complex.exp_ne_zero] using hu.symm
  obtain ⟨C,hC,h⟩ := action_compare hb hcb hr N
  refine ⟨C*(D+1),by positivity,?_⟩
  intro i t ht x q hq v hv hloc
  obtain ⟨_,_,hd'⟩ := packet_control (ν i) hφ ha hca
  obtain ⟨hu,hk,_⟩ := hd' t
  rw [← he (ν i) t ht x]
  refine (h t ht x q hq v hv _ hu hk hloc D hD (hd i t)).trans ?_
  linarith only [mul_nonneg (show 0 ≤ C*t^N by positivity)
    (show 0 ≤ D*‖v‖+1 by positivity)]


end BerryTabor.Toroidal.FourierLocal
