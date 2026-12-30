module

public import BerryTabor.UnitySymbolMixed
public import BerryTabor.UnitySymbolVariation

@[expose] public section


/-!
# Physical symbol estimates imply all bounds for the Fourier calculation
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}


namespace ClassicalEstimates

private theorem finite_bound {α : ℕ → ℝ → Prop}
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ α i C) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∃ C ≤ B, α i C := by
  choose C hC hc using h
  refine ⟨∑ j ∈ Finset.range (n+1), C j,Finset.sum_nonneg fun _ _ => hC _,
    fun i hi => ⟨C i,?_,hc i⟩⟩
  exact Finset.single_le_sum (f := C) (fun j _ => hC j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[≥] 0, h ∈ Icc 0 δ := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd)] with h hp hs
  exact ⟨hp,le_of_lt hs⟩

omit [BorelSpace M] in
theorem bounds (he : ClassicalEstimates W a r) : Bounds W a r := by
  obtain ⟨δ,hd,ha,hm⟩ := he.uniform
  refine ⟨he.positive,he.elliptic,(small hd).mono (fun _ hh => ha.growth he.positive hh),
    fun n => ?_,fun n => ?_,fun n => ?_⟩
  · obtain ⟨B,hB,hb⟩ := finite_bound (fun i => ha.pure i) n
    refine ⟨B,hB,(small hd).mono fun h hh i hi ξ y => ?_⟩
    obtain ⟨C,hC,hc⟩ := hb i hi
    exact (hc h hh ξ y).trans (mul_le_mul_of_nonneg_right hC (symbolWeight_pos _ _).le)
  · obtain ⟨B,hB,hb⟩ := finite_bound (fun i => ha.mixed i (hm i)) n
    refine ⟨B,hB,(small hd).mono fun h hh i hi y => ?_⟩
    obtain ⟨C,hC,hc⟩ := hb i hi
    exact ⟨(hc h hh y).1,fun ξ => ((hc h hh y).2 ξ).trans
      (mul_le_mul_of_nonneg_right hC (symbolWeight_pos _ _).le)⟩
  · obtain ⟨B,hB,hb⟩ := finite_bound (fun i => ha.variation i) n
    refine ⟨B,hB,?_⟩
    filter_upwards [(small hd).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)]
      with h hh i hi ξ y
    obtain ⟨C,hC,hc⟩ := hb i hi
    exact (hc h hh ξ y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hC (symbolWeight_pos _ _).le) hh.1)

end ClassicalEstimates
end BerryTabor.Canonical.Unity
