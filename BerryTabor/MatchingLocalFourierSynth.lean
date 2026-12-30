module

public import BerryTabor.RarePhaseSynthesis
public import BerryTabor.RarePolarDifferences
public import BerryTabor.RarePhaseFrame

@[expose] public section


/-!
# Rapid column estimates imply rapid errors in the graph

An arbitrary shifted lattice meets a compact action patch in O(h⁻ᵈ)
points uniformly in the shift. The resulting finite column synthesis
therefore loses at most d powers in a direct norm estimate.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open Filter Topology MeasureTheory Set
open IntegralActions PhaseShift
open Rare.Box (Point Label)
open scoped _root_.Classical ContDiff

variable {d : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {θ : Offset d} {P : ℝ → Y →ₗ.[ℂ] Y} {u v : Columns Y d}

theorem point_count (θ : Offset d) {K : Set (Space d)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ s : Finset (lattice d),
      h^d * (s.card : ℝ) ≤ C ∧ ∀ n : lattice d, point θ h n ∈ K → n ∈ s := by
  obtain ⟨C,Λ,hC,hΛ⟩ := Polar.difference_count hk
    (isCompact_singleton (x := (0 : Space d))) θ 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hΛ] with h hh
  refine ⟨(Λ h).map (integerAction d).toEmbedding,by rw [Finset.card_map]; exact hh.1,?_⟩
  intro n hn
  obtain ⟨z,rfl⟩ := (integerAction d).surjective n
  have hz : integerAction d 0 = 0 := by
    have hu := integerAction_add d 0 0
    rw [zero_add] at hu
    exact (left_eq_add.mp hu)
  refine Finset.mem_map.mpr ⟨z,hh.2 0 z ?_ ?_,rfl⟩
  · rw [zero_add]; exact hn
  simp [Polar.actionPoint,hz]

theorem synth_bound {h B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ n, ‖u h n‖ ≤ B) :
    ‖synth u h‖ ≤ ((indices u h).card : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖(∑ k ∈ indices u h, (innerSL ℂ (e () k)).smulRight (u h k))
    (torusUnitary d x)‖ ≤ _
  rw [sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n _
  rw [ContinuousLinearMap.smulRight_apply,norm_smul,mul_comm]
  refine mul_le_mul (hu n) ?_ (norm_nonneg _) hb
  exact (norm_inner_le_norm (𝕜 := ℂ) (e () n) (torusUnitary d x)).trans_eq (by simp)

theorem negligible_of_columns {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ s : Finset (lattice d), h^d * (s.card : ℝ) ≤ C ∧
      ∀ n ∉ s, u h n = 0)
    (hu : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ n, ‖u h n‖ ≤ B*h^N) : Negligible (synth u) := by
  intro N
  obtain ⟨B,hB,hb⟩ := hu (d+N)
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [hc,hb,self_mem_nhdsWithin] with h hh he (hp : 0 < h)
  obtain ⟨s,hs⟩ := hh
  have hi : indices u h ⊆ s := by
    intro n hn
    by_contra ht
    have hz := hs.2 n ht
    unfold indices at hn
    split at hn <;> simp [hz] at hn
  have hi' : ((indices u h).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hi
  refine (synth_bound (by positivity) he).trans ?_
  calc
    _ ≤ (s.card : ℝ) * (B*h^(d+N)) := mul_le_mul_of_nonneg_right hi' (by positivity)
    _ = (h^d * (s.card : ℝ)) * (B*h^N) := by rw [pow_add]; ring
    _ ≤ C * (B*h^N) := mul_le_mul_of_nonneg_right hs.1 (by positivity)
    _ = _ := by ring

end BerryTabor.Toroidal.FourierLocal
