module

public import BerryTabor.MatchingWaveSingle
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section


/-!
# Sampling toroidal Weyl symbols

The fundamental parallelepiped gives an O(h) approximation uniformly
over the chart, phase, mode, action and all positive real mesh sizes.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Set Filter Topology ZSpan

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem mid_near (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ R : ℝ, ∀ {h : ℝ}, 0 < h → ∀ (θ : ℝ → J → E) (k : L) (j : J) (x : E),
      ∃ n : L, ‖mid θ h k j n - x‖ ≤ h * R := by
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  obtain ⟨R,hR⟩ := (fundamentalDomain_isBounded b).exists_norm_le
  refine ⟨R,fun {h} hh θ k j x => ?_⟩
  let u := θ h j + (1/2 : ℝ) • (k:E) - h⁻¹ • x
  have he := exist_unique_vadd_mem_fundamentalDomain
    ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ) u
  rw [Module.Basis.ofZLatticeBasis_span] at he
  obtain ⟨n,hn,_⟩ := he
  refine ⟨n,?_⟩
  have hp : mid θ h k j n - x = h • ((n:E) + u) := by
    unfold mid u
    rw [smul_add,smul_add,smul_sub,smul_inv_smul₀ hh.ne']
    module
  rw [hp,norm_smul,Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left (hR _ hn) hh.le

theorem mid_tendsto {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (θ : ℝ → J → E) (k : L) (j : J) (x : E) :
    ∃ n : ℝ → L, Tendsto (fun h => mid θ h k j (n h)) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  obtain ⟨R,hR⟩ := mid_near (J := J) L
  have he (h : ℝ) : ∃ n : L, 0 < h → ‖mid θ h k j n - x‖ ≤ h * R := by
    by_cases hh : 0 < h
    · obtain ⟨n,hn⟩ := hR hh θ k j x
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun h' => (hh h').elim⟩
  choose n hn using he
  refine ⟨n,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht : Tendsto (fun h => h * R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hh.mul_const R
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hn h hh

end BerryTabor.Toroidal
