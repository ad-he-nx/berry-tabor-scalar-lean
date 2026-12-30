module

public import BerryTabor.LocalTraceLimit

@[expose] public section


/-!
# Norm convergence from equality of principal symbols on one leaf
-/
noncomputable section
namespace BerryTabor.Canonical.Window.Column
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {S : E d × E d → ℝ} {a c : Input d → ℂ}
    {q p : E d × E d → E d} {t : ℝ} {r : E d × E d}
    {G : Patch q p r t} {W : Window G}
    {I : ℝ → E d} {x : E d} {z : ℂ} {C D : W.Column}

theorem mixed_zero (A : W.Column) (hi : Tendsto I (𝓝[>] 0) (𝓝 x))
    (he : ∀ y, D.onGraph x y = z * C.onGraph x y) :
    Tendsto (fun h => inner ℂ (A.normalizedVector h (I h))
      (D.normalizedVector h (I h) - z • C.normalizedVector h (I h)))
      (𝓝[>] 0) (𝓝 0) := by
  have ht : A.pairingLimit D x = z * A.pairingLimit C x := by
    rw [pairingLimit,pairingLimit,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [he,mul_left_comm]
  have hl := (A.limit D hi).sub ((A.limit C hi).const_mul z)
  rw [ht,sub_self] at hl
  simp only [inner_sub_right,inner_smul_right]
  exact hl

theorem norm_zero_of_inner {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {u : ℝ → Y} (ht : Tendsto (fun h => inner ℂ (u h) (u h)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (𝓝[>] 0) (𝓝 0) := by
  have hu := Real.continuous_sqrt.continuousAt.tendsto.comp ht.norm
  simp only [Function.comp_def,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    Real.sqrt_sq (norm_nonneg _),abs_of_nonneg (norm_nonneg _),norm_zero,Real.sqrt_zero] at hu
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hu

theorem proportional (hi : Tendsto I (𝓝[>] 0) (𝓝 x))
    (he : ∀ y, D.onGraph x y = z * C.onGraph x y) :
    Tendsto (fun h => D.normalizedVector h (I h) - z • C.normalizedVector h (I h))
      (𝓝[>] 0) (𝓝 0) := by
  apply norm_zero_of_inner
  have hl := (mixed_zero D hi he).sub ((mixed_zero C hi he).const_mul (conj z))
  rw [mul_zero,sub_zero] at hl
  simp only [inner_sub_left,inner_smul_left]
  exact hl

theorem image_graph {b : Left.Data d → ℂ} (h : C.Image D b) (y : E d) :
    D.onGraph x y = b (0,q (G.z (y,x)),p (G.z (y,x))) * C.onGraph x y := by
  classical
  by_cases hy : (y,x) ∈ G.D
  · have hh := h.2 (G.z (y,x))
    unfold trace focus at hh
    rw [(G.good _ hy).1.2.2.1] at hh
    simpa [onGraph,hy] using hh
  simp [onGraph,hy]

end BerryTabor.Canonical.Window.Column
