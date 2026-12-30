module

public import BerryTabor.MatchingLocalFourierPacket
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-!
# Smoothness and support of integrated packets

Differentiation on compact parameter sets works for every locally finite
measure, including parameter volumes and their restrictions.
-/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

open IntegralActions (coord)
open Stationary (E Amp)

variable {d : ℕ}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [IsLocallyFiniteMeasure ν]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ}

section
variable {V F : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : V × Z → F} {K : Set Z}

def packetAvg (K : Set Z) (u : V × Z → F) (x : V) := ∫ z in K, u (x,z) ∂ν

def dxPacket (u : V × Z → F) (p : V × Z) :=
  (fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ V Z)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem smooth_dxPacket (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dxPacket u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem packetAvg_derivative (hu : ContDiff ℝ ∞ u) (hk : IsCompact K) (x : V) :
    HasFDerivAt (packetAvg ν K u) (packetAvg ν K (dxPacket u) x) x := by
  have hc : IsCompact (Metric.closedBall x 1 ×ˢ K) := (isCompact_closedBall _ _).prod hk
  have hd := (smooth_dxPacket hu).continuous
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  have ht (x : V) : Continuous (fun t => u (x,t)) :=
    hu.continuous.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := ν.restrict K) (F := fun x t => u (x,t)) (F' := fun x t => dxPacket u (x,t))
    (bound := fun _ => B) (Metric.closedBall_mem_nhds x one_pos)
    (.of_forall fun y => (ht y).aestronglyMeasurable)
    ((ht x).continuousOn.integrableOn_compact hk)
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (continuous_const.continuousOn.integrableOn_compact hk) ?_
  · filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    exact fun y hy => hB (y,z) ⟨hy,hz⟩
  exact Eventually.of_forall fun z y _ => ((hu.differentiable (by simp)) (y,z)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const z y))

theorem smooth_packetAvg (hu : ContDiff ℝ ∞ u) (hk : IsCompact K) :
    ContDiff ℝ ∞ (packetAvg ν K u) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    have hd : Differentiable ℝ (packetAvg ν K u) :=
      fun x => (packetAvg_derivative ν hu hk x).differentiableAt
    simpa using hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (smooth_dxPacket hu),packetAvg_derivative ν hu hk⟩
end

theorem smooth_packet (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (h : ℝ) :
    ContDiff ℝ ∞ (Left.packet ν φ a h) := by
  let K := (fun z : Left.Params d Z => z.2.2) '' tsupport a
  have hk : IsCompact K := hc.image (continuous_snd.comp continuous_snd)
  let u := fun p : E d × Z => Left.wave φ a h p.2 p.1
  have hs : ContDiff ℝ ∞ u := by
    have h₀ : ContDiff ℝ ∞ (fun p => (φ p : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    unfold u Left.wave Bilinear.oscillation
    fun_prop
  suffices Left.packet ν φ a h = packetAvg ν K u by
    rw [this]
    exact smooth_packetAvg ν hs hk
  ext1 x
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hz' : (h,x,z) ∉ tsupport a := fun hn => hz ⟨_,hn,rfl⟩
  simp only [u,Left.wave,image_eq_zero_of_notMem_tsupport hz',zero_mul]

omit [FiniteDimensional ℝ Z] [NormedSpace ℝ Z] [BorelSpace Z] [IsLocallyFiniteMeasure ν] in
theorem support_packet (φ : E d × Z → ℝ) (hc : HasCompactSupport a) (h : ℝ) :
    tsupport (Left.packet ν φ a h) ⊆ (fun p : Left.Params d Z => p.2.1) '' tsupport a := by
  refine closure_minimal ?_ (hc.image (continuous_fst.comp continuous_snd)).isClosed
  intro x hx
  by_contra hn
  have he (z) : Left.wave φ a h z x = 0 := by
    have ht : (h,x,z) ∉ tsupport a := fun hmem => hn ⟨_,hmem,rfl⟩
    rw [Left.wave,image_eq_zero_of_notMem_tsupport ht,zero_mul]
  exact hx (by simp [Left.packet,he])

end BerryTabor.Toroidal.FourierLocal
