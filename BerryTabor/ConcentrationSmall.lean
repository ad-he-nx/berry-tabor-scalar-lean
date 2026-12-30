module

public import BerryTabor.ConcentrationSites
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section


/-!
# Arbitrarily small transverse measures

Every neighborhood of zero in the compact-open smooth topology contains
the entire image of a single compact parameter space, by choosing the
derivative order sufficiently large and its tolerance sufficiently small.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Probe

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : Zero (Variation E) := ⟨⟨fun _ => 0,contDiff_const⟩⟩

namespace Atlas

variable (A : Atlas d E)

def probe (N : ℕ) : Draw d → Variation E := (A.series N (dyadic_pos N)).realization

theorem probe_continuous (N : ℕ) : Continuous (A.probe N) :=
  (A.series N (dyadic_pos N)).continuous_realization

theorem probe_tendsto (ξ : ℕ → Draw d) :
    Tendsto (fun n => A.probe n (ξ n)) atTop (𝓝 0) := by
  have he : IsInducing (Variation.jets (E := E)) := ⟨rfl⟩
  apply he.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun k => ?_
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K _ => ?_
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [dyadic_tendsto_zero.eventually (gt_mem_nhds hε),
    eventually_ge_atTop k] with n hn hk
  intro x _
  change dist (iteratedFDeriv ℝ k (fun _ : E => (0 : ℝ)) x)
    (iteratedFDeriv ℝ k (A.probe n (ξ n)).val x) < ε
  rw [iteratedFDeriv_fun_zero,dist_zero_left]
  exact (A.small n (dyadic_pos n) (ξ n) hk x).trans hn

theorem probe_small {U : Set (Variation E)} (hU : U ∈ 𝓝 0) :
    ∃ n, Set.range (A.probe n) ⊆ U := by
  by_contra! h
  have hn : ∀ n, ∃ ξ, A.probe n ξ ∉ U := by
    intro n
    obtain ⟨_,⟨ξ,rfl⟩,hx⟩ := Set.not_subset.mp (h n)
    exact ⟨ξ,hx⟩
  choose ξ hξ using hn
  obtain ⟨n,hmem⟩ := ((A.probe_tendsto ξ).eventually hU).exists
  exact hξ n hmem

end Atlas
end BerryTabor.Probe
