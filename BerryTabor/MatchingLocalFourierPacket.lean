module

public import BerryTabor.MatchingLocalFourierLeftAction
public import BerryTabor.LeftPacket

@[expose] public section


/-!
# Lagrangian packets on a configuration torus

With compact momentum support, a single local Euclidean symbol produces
a smooth compact output amplitude. The pointwise toroidal error is rapid
at all orders on every set where the incoming lifts agree locally.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular Stationary
open Rare.Box (Point Label)
open scoped ContDiff RealInnerProductSpace FourierTransform

variable {d : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ}

open IntegralActions (coord)
variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsLocallyFiniteMeasure ν] {b : Left.Data d → ℂ}

theorem packet_control (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, Continuous (Left.packet ν φ a h) ∧
      HasCompactSupport (Left.packet ν φ a h) ∧ ∀ x, ‖Left.packet ν φ a h x‖ ≤ B := by
  let K := (fun z : Left.Params d Z => z.2.2) '' tsupport a
  have hk : IsCompact K := hc.image (continuous_snd.comp continuous_snd)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ha.continuous.continuousOn
  let D := max C 0
  have hd : 0 ≤ D := le_max_right _ _
  let g := K.indicator (fun _ => D)
  have hg : Integrable g ν := (integrable_indicator_iff hk.measurableSet).mpr
    (integrableOn_const hk.measure_lt_top.ne)
  refine ⟨∫ z, g z ∂ν,integral_nonneg (fun z => indicator_nonneg (fun _ _ => hd) z),?_⟩
  intro h
  have hw (x z) : ‖Left.wave φ a h z x‖ ≤ g z := by
    have hu : ‖Bilinear.oscillation h (φ (x,z))‖ = 1 := by
      simp [Bilinear.oscillation,Complex.norm_exp,Complex.div_re,mul_assoc]
    rw [Left.wave,norm_mul,hu,mul_one]
    by_cases hz : (h,x,z) ∈ tsupport a
    · have hzk : z ∈ K := ⟨_,hz,rfl⟩
      rw [show g z = D from indicator_of_mem hzk _]
      exact (hC _ hz).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
    exact indicator_nonneg (fun _ _ => hd) z
  have hs : Continuous (fun p : E d × Z => Left.wave φ a h p.2 p.1) := by
    have := ha.continuous
    have := hφ.continuous
    unfold Left.wave Bilinear.oscillation
    fun_prop
  refine ⟨continuous_of_dominated (fun x =>
    (hs.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => .of_forall (hw x)) hg
    (.of_forall fun z => hs.comp (continuous_id.prodMk continuous_const)),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (hc.image (continuous_fst.comp continuous_snd))
    intro x hx
    by_contra hn
    have he (z) : Left.wave φ a h z x = 0 := by
      have ht : (h,x,z) ∉ tsupport a := fun hmem => hn ⟨_,hmem,rfl⟩
      rw [Left.wave,image_eq_zero_of_notMem_tsupport ht,zero_mul]
    exact hx (by simp [Left.packet,he])
  · intro x
    exact norm_integral_le_of_norm_le hg (.of_forall (hw x))

theorem compose_torus (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ c : Left.Params d Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ x z ξ, (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) →
        c (0,x,z) = b (0,x,ξ) * a (0,x,z)) ∧
      ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ h : ℝ, 0 < h → ∀ x : E d, ∀ q : Point d → Angle d → ℂ,
        (∀ ξ, q (coord d ξ) (torus x) = b (h,x,ξ)) →
        ∀ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) →
        (∀ y : E d, ‖y‖ < r → v (torus (x+y)) = Left.packet ν φ a h (x+y)) →
        ‖pointValue q v h (torus x) - Left.packet ν φ c h x‖ ≤ C*h^N*(‖v‖+1) := by
  obtain ⟨c,hc,hcc,he,hp⟩ := Left.compose_packet hφ ha hca hb hcb
  obtain ⟨D,hD,hd⟩ := packet_control ν hφ ha hca
  refine ⟨c,hc,hcc,hp,fun r hr N => ?_⟩
  obtain ⟨C,hC,h⟩ := action_compare hb hcb hr N
  refine ⟨C*(D+1),by positivity,?_⟩
  intro t ht x q hq v hv hloc
  obtain ⟨hu,hk,hm⟩ := hd t
  rw [← he ν t ht x]
  refine (h t ht x q hq v hv _ hu hk hloc D hD hm).trans ?_
  linarith only [mul_nonneg (show 0 ≤ C*t^N by positivity)
    (show 0 ≤ D*‖v‖+1 by positivity)]

end BerryTabor.Toroidal.FourierLocal
