module

public import BerryTabor.StationaryGerm

@[expose] public section


/-! # Continuity into Schwartz space from joint derivatives on a common compact set -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {m : ℕ} {Z : Type*} [TopologicalSpace Z] {K : Set (E m)}

theorem schwartz_continuous (a : Z → Amp m)
    (hc : ∀ n : ℕ, Continuous fun z : Z × E m => iteratedFDeriv ℝ n (a z.1) z.2)
    (hk : IsCompact K) (hs : ∀ z, tsupport (a z : E m → ℂ) ⊆ K) : Continuous a := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply ((schwartz_withSeminorms ℝ (E m) ℂ).tendsto_nhds a (a z)).mpr
  rintro ⟨k,n⟩ ε hε
  let G (y : Z) (x : E m) := ‖x‖^k * ‖iteratedFDeriv ℝ n (a y) x - iteratedFDeriv ℝ n (a z) x‖
  have hh : Continuous (fun t : Z × E m => G t.1 t.2) :=
    (continuous_snd.norm.pow k).mul ((hc n).sub ((hc n).comp
      (continuous_const.prodMk continuous_snd))).norm
  have hf : ∀ᶠ y in 𝓝 z, ∀ x ∈ K, G y x < ε / 2 := by
    refine hk.eventually_forall_of_forall_eventually (P := fun y x => G y x < ε / 2) ?_
    intro x _
    exact (hh.tendsto (z,x)).eventually (gt_mem_nhds (by simpa [G] using half_pos hε))
  filter_upwards [hf] with y hy

  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (a y - a z)
    (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  have he (v : Z) : ContDiffAt ℝ n (a v) x := ((a v).smooth n).contDiffAt
  change ‖x‖^k * ‖iteratedFDeriv ℝ n ((a y : E m → ℂ) - (a z : E m → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (he y) (he z)]
  by_cases hx : x ∈ K
  · exact (hy x hx).le
  have hz (v : Z) : iteratedFDeriv ℝ n (a v) x = 0 := by
    by_contra hn
    exact hx (hs v (support_iteratedFDeriv_subset n hn))
  simpa only [hz,sub_self,norm_zero,mul_zero] using (half_pos hε).le

end BerryTabor.Stationary
