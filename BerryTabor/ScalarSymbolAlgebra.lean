module

public import BerryTabor.ScalarSeminorm

@[expose] public section


/-! # Sums and bounded scalar multiples in the uniform symbol class -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}

namespace UniformSymbol

theorem add (ha : UniformSymbol r a) (hb : UniformSymbol r b) : UniformSymbol r (a+b) := by
  refine ⟨(ha.smooth.and hb.smooth).mono (fun _ hu => hu.1.add hu.2),fun n => ?_⟩
  obtain ⟨A,hA,h₁⟩ := ha.estimate n
  obtain ⟨B,hB,h₂⟩ := hb.estimate n
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha.smooth,hb.smooth,h₁,h₂] with h hh hk h₃ h₄
  intro i hi y
  obtain ⟨hd,hx⟩ := h₃ i hi y
  obtain ⟨he,hy⟩ := h₄ i hi y
  rw [jet_add hh hk]
  refine ⟨hd.add he,fun ξ => ?_⟩
  rw [Pi.add_apply,add_mul,add_mul,fderiv_add (hd ξ) (he ξ)]
  exact ⟨(norm_add_le _ _).trans (add_le_add (hx ξ).1 (hy ξ).1),
    (norm_add_le (fderiv ℝ (frequencyJet a h i y) ξ) (fderiv ℝ (frequencyJet b h i y) ξ)).trans (add_le_add (hx ξ).2 (hy ξ).2)⟩

theorem scale (ha : UniformSymbol r a) (c : ℝ → ℂ) (hc : ∀ᶠ h in 𝓝[≥] 0, ‖c h‖ ≤ 1) :
    UniformSymbol r (fun h => c h • a h) := by
  refine ⟨ha.smooth.mono (fun h hu => ?_),fun n => ?_⟩
  · exact (HasTemperateGrowth.const (c h)).smul hu
  obtain ⟨A,hA,h₁⟩ := ha.estimate n
  refine ⟨A,hA,?_⟩
  filter_upwards [ha.smooth,h₁,hc] with h hh hk hm
  intro i hi y
  obtain ⟨hd,hx⟩ := hk i hi y
  rw [jet_scale hh]
  refine ⟨hd.const_smul _,fun ξ => ?_⟩
  rw [Pi.smul_apply,norm_smul,fderiv_const_smul (hd ξ)]
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hm).trans (hx ξ).1,
    ?_⟩
  let L := fderiv ℝ (frequencyJet a h i y) ξ
  refine le_trans (b := ‖L‖) ?_ (hx ξ).2
  refine (c h • L).opNorm_le_bound (norm_nonneg L) ?_
  intro x
  change ‖c h • L x‖ ≤ _
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (L.le_opNorm _)

theorem power (ha : UniformSymbol r a) (n : ℕ) :
    UniformSymbol r (fun h : ℝ => (h:ℂ)^n • a h) := by
  apply ha.scale
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h (hp : 0 ≤ h) (hh : h < 1)
  rw [norm_pow,Complex.norm_of_nonneg hp]
  exact pow_le_one₀ hp hh.le

end UniformSymbol
end BerryTabor.Canonical.Unity
