module

public import BerryTabor.SamplingGrid

@[expose] public section


/-! # Exact order detected from all bounded shifts of one site -/
noncomputable section
namespace BerryTabor.Sampling
open Set Filter Topology IntegralActions Toroidal
open scoped ContDiff
variable {d n : ℕ} {x : Space d} {f g : ℝ × Space d → ℂ}

variable {r : ℝ → Space d}

theorem bounded_limit (hr : Bounded r) (hg : ContDiff ℝ ∞ g)
    (he : ∀ z, g (0,z) = g (0,0)) :
    Tendsto (fun h => g (h,r h)) (𝓝[>] (0:ℝ)) (𝓝 (g (0,0))) := by
  obtain ⟨K,hK,hs⟩ := hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ K, dist (g (h,z)) (g (0,0)) < ε := by
    refine hK.eventually_forall_of_forall_eventually (P := fun h z =>
      dist (g (h,z)) (g (0,0)) < ε) ?_
    intro z _
    exact (hg.continuous.tendsto (0,z)).eventually
      (show ∀ᶠ w in 𝓝 (g (0,z)), dist w (g (0,0)) < ε by
        rw [he z]
        exact Metric.ball_mem_nhds _ hε)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hs] with h hh' ht
  exact hh' _ ht

theorem Small.gain (hr : Bounded r) (hf : ContDiff ℝ ∞ f) (hs : Small r x n f) :
    ∃ g, ContDiff ℝ ∞ g ∧ Expanded x n f g := by
  induction n generalizing f with
  | zero =>
    exact ⟨fun z : ℝ × Space d => f (z.1,x+z.1 • z.2),
      by fun_prop,fun _ _ _ => by rw [pow_zero,one_mul]⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih hf hs.weaken
    have hp (k : lattice d) : ∀ z, g (0,z+(k:Space d)) = g (0,z) := by
      obtain ⟨b,hb,ht⟩ := difference hf (k:Space d)
      obtain ⟨c,hc,hu⟩ := ih hb (hs.delta k ht)
      exact expanded_difference he hg hc ht hu
    obtain ⟨B,hB⟩ := periodic_bounded hg hp
    have hv := bounded_profile hf hg he hB
    have hz : Tendsto (fun h => g (h,r h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      obtain ⟨C,hC,hc⟩ := hs 0
      have hh : Tendsto (fun h : ℝ => C*h) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using h0.const_mul C
      apply squeeze_zero_norm' _ hh
      filter_upwards [hc,self_mem_nhdsWithin] with h ht (hh : 0 < h)
      rw [Submodule.coe_zero,add_zero,he h hh,norm_mul,norm_pow,Complex.norm_of_nonneg hh.le] at ht
      apply le_of_mul_le_mul_left _ (pow_pos hh n)
      exact ht.trans_eq (by ring)
    have h0 := tendsto_nhds_unique (bounded_limit hr hg hv) hz
    obtain ⟨b,hb,hb'⟩ := divide hg (fun z => (hv z).trans h0)
    refine ⟨b,hb,fun h hh z => ?_⟩
    rw [he h hh,hb',pow_succ,mul_assoc]

end BerryTabor.Sampling
