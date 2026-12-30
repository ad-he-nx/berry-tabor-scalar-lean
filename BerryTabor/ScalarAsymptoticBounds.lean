module

public import BerryTabor.ScalarAsymptoticCut
public import BerryTabor.ScalarChartRule

@[expose] public section


/-! # The finite expansion implies the required operator and symbolic remainder orders -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {C : Coefficients P k N} {f : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

namespace Coefficients.ExpansionAt
variable (ha : C.ExpansionAt W.i f a b r)
include ha

theorem bounds : Bounds W (outputSymbol W.outerCut a) r := by
  obtain ⟨B,hB,he⟩ := ha.factor
  refine UniformSymbol.bounds ha.positive ?_ ?_ hB ?_
  · obtain ⟨A,c,hA,hc,hel⟩ := ha.elliptic _ W.ρ.compact (W.inner.trans W.outer)
    refine ⟨A,c,hA,hc,fun x hx ξ => ?_⟩
    rw [ha.initial]
    simpa [leading,W.equal_one hx] using hel x hx ξ
  · rw [ha.initial]
    exact ha.principal_order
  rw [ha.initial]
  exact he

theorem tail (hn : 9*d+9 ≤ N+1) :
    ∃ (j : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Plane.Tail.Estimate (outputSymbol W.outerCut a h - fun w => C.polynomial W f (h,w))
        (tsupport W.outerCut.val) j (D*h^accuracy d) := by
  obtain ⟨j,hj⟩ := JointBounds.poly d ha.positive
  obtain ⟨D,hD,he⟩ := ha.residual_order.estimate 0
  have hu : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  refine ⟨j,D,hD,?_⟩
  filter_upwards [he.filter_mono hu,ha.localized.filter_mono hu,
    ha.residual_order.smooth.filter_mono hu,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h hh hl hs (ht : 0 < h) (hh' : h < 1)
  have he' : (outputSymbol W.outerCut a h - fun w => C.polynomial W f (h,w)) =
      (h:ℂ)^(N+1) • outputSymbol W.outerCut b h := by
    funext w
    simp [hl w]
  rw [he']
  refine ⟨continuous_const.smul hs.1.continuous,fun x hx ξ => ?_,fun x ξ => ?_⟩
  · simp [outputSymbol,image_eq_zero_of_notMem_tsupport hx]
  have hv := ((hh 0 le_rfl (coord d x)).2 (coord d ξ)).1
  simp only [frequencyJet,norm_iteratedFDeriv_zero,coordinates,
    ContinuousLinearEquiv.symm_apply_apply] at hv
  rw [Pi.smul_apply,norm_smul,norm_pow,Complex.norm_of_nonneg ht.le,accuracy_eq]
  have hp := pow_le_pow_of_le_one ht.le hh'.le hn
  exact (mul_le_mul hp (hv.trans (mul_le_mul_of_nonneg_left (hj ξ) hD)) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

end Coefficients.ExpansionAt
end BerryTabor.Canonical.Unity
