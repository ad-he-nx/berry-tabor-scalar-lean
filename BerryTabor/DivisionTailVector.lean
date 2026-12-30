module

public import BerryTabor.DivisionTail

@[expose] public section


/-! # L² realization and continuity of the polynomial symbol error -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

namespace Tail
variable {k : ℕ} {K : Set (E d)} {C h : ℝ} {a : E d × E d → ℂ}

namespace Estimate
variable (ha : Estimate a K k C) (hh : ‖h‖ ≤ 1) (hk : IsCompact K)

def vector (u : Amp d) : PhysicalSpace d := (ha.action_mem hh u hk).toLp _

theorem vector_ae (u : Amp d) : ⇑(ha.vector hh hk u) =ᵐ[volume] action a h u :=
  (ha.action_mem hh u hk).coeFn_toLp

theorem vector_sub (u v : Amp d) :
    ha.vector hh hk (u-v) = ha.vector hh hk u - ha.vector hh hk v := by
  apply Lp.ext
  filter_upwards [ha.vector_ae hh hk (u-v),ha.vector_ae hh hk u,ha.vector_ae hh hk v,
    Lp.coeFn_sub (ha.vector hh hk u) (ha.vector hh hk v)] with x hw hu hv he
  rw [hw,he,Pi.sub_apply,hu,hv,ha.action_sub hh]

theorem vector_bound (hC : 0 ≤ C) (u : Amp d) {χ : Cut (E d)}
    (hone : ∀ x ∈ K, χ.val x = 1) :
    ‖ha.vector hh hk u‖ ≤ (C * moment k h u) * ‖χ.schwartz.toLp 2 volume‖ := by
  have hc : 0 ≤ C * moment k h u := mul_nonneg hC (moment_nonneg _ _ _)
  rw [← Real.norm_of_nonneg hc,← norm_smul (C * moment k h u) (χ.schwartz.toLp 2 volume)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ha.vector_ae hh hk u,χ.schwartz.coeFn_toLp (p := 2) (by norm_num),
    Lp.coeFn_smul (C * moment k h u) (χ.schwartz.toLp 2 volume)] with x hx hχ hs
  rw [hx,hs,Pi.smul_apply,hχ,norm_smul,Real.norm_of_nonneg hc]
  by_cases hx : x ∈ K
  · have he : χ.schwartz x = 1 := by
      change (χ.val x : ℂ) = _
      rw [hone x hx,Complex.ofReal_one]
    rw [he,norm_one,mul_one]
    exact ha.action_point hh u x
  · rw [ha.action_zero u h hx,norm_zero]
    exact mul_nonneg hc (norm_nonneg _)

theorem vector_continuous (hC : 0 ≤ C) : Continuous (ha.vector hh hk) := by
  obtain ⟨χ,-,he⟩ := cut_exists hk isOpen_univ (subset_univ _)
  have he' : ∀ x ∈ K, χ.val x = 1 := fun x hx => (he x hx).self_of_nhds
  apply continuous_iff_continuousAt.mpr
  intro u
  let D : ℝ := ‖χ.schwartz.toLp 2 volume‖
  have hc : Continuous (fun v => (C * cap k (v-u)) * D) :=
    (continuous_const.mul ((cap_continuous k).comp (continuous_id.sub continuous_const))).mul
      continuous_const
  have hz : Tendsto (fun v => (C * cap k (v-u)) * D) (𝓝 u) (𝓝 0) := by
    have ht := hc.tendsto u
    rw [sub_self,cap_zero,mul_zero,zero_mul] at ht
    exact ht
  have hd : Tendsto (fun v => ha.vector hh hk v - ha.vector hh hk u) (𝓝 u) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards with v
    rw [← ha.vector_sub]
    exact (ha.vector_bound hh hk hC _ he').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (moment_le k _ hh) hC) (norm_nonneg _))
  simpa only [ContinuousAt,zero_add,sub_add_cancel] using hd.add
    (tendsto_const_nhds (x := ha.vector hh hk u))

end Estimate
end Tail
end BerryTabor.Canonical.Transport.Plane
