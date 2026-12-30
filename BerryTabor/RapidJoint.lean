module

public import BerryTabor.RapidPoint
public import BerryTabor.RapidSeries
public import BerryTabor.RareWaveLocal

@[expose] public section


/-! # Rapid decay locally uniform in every smooth family -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology Symbol
open scoped ContDiff

variable {E J Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
    {L : Submodule ℤ E} {a b : Z → Y → Modes J E L}

def component (a : Z → Y → Modes J E L) (j : J) (k : L) (z : Z) :=
  slice (fun y => mode (a z y) k) j

structure Joint (a : Z → Y → Modes J E L) : Prop where
  family : ∀ j k, Cube.Family (component a j k)
  bound : ∀ j (n N : ℕ) (p : Z × Y × E), ∃ B : L → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧
    ∀ᶠ q in 𝓝 p, ∀ k, ‖iteratedFDeriv ℝ n (component a j k q.1) q.2‖ * (1+‖k‖)^N ≤ B k

namespace Joint
theorem envelopes (ha : Joint a) (j : J) (n N : ℕ) (p : Z × Y × E) :
    ∃ B : L → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧
      ∀ᶠ q in 𝓝 p, ∀ k, At (fun y => mode (a q.1 y) k) j q.2 n (B k / (1+‖k‖)^N) := by
  choose D hD hd hd' using fun i => ha.bound j i N p

  let B : L → ℝ := fun k => ∑ i ∈ Finset.range (n+1), D i k
  have hB (k : L) : 0 ≤ B k := Finset.sum_nonneg fun i _ => hd i k
  refine ⟨B,summable_sum (fun i _ => hD i),hB,?_⟩
  have he := (eventually_all_finset (I := Finset.range (n+1))).2 fun i _ => hd' i
  filter_upwards [he] with q hq
  intro k
  refine ⟨(ha.family j k).smooth _,div_nonneg (hB k) (by positivity),fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hm := Finset.mem_range.mpr (show i < n+1 by omega)
  exact (hq i hm k).trans (Finset.single_le_sum (fun m _ => hd m k) hm)

theorem add (ha : Joint a) (hb : Joint b) : Joint (a+b) where
  family j k := (ha.family j k).add (hb.family j k)
  bound j n N p := by
    obtain ⟨A,hA,hA',ha'⟩ := ha.bound j n N p
    obtain ⟨B,hB,hB',hb'⟩ := hb.bound j n N p
    refine ⟨_,hA.add hB,fun k => add_nonneg (hA' k) (hB' k),?_⟩
    filter_upwards [ha',hb'] with q hq hr
    intro k
    change ‖iteratedFDeriv ℝ n (component a j k q.1 + component b j k q.1) q.2‖ * _ ≤ _
    rw [iteratedFDeriv_add_apply
      (((ha.family j k).smooth _).of_le (by simp)).contDiffAt
      (((hb.family j k).smooth _).of_le (by simp)).contDiffAt]

    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (hq k) (hr k)

theorem smul (ha : Joint a) (c : ℝ) : Joint (c • a) where
  family j k := (Cube.Family.constant (contDiff_id.const_smul c)).comp (ha.family j k)
  bound j n N p := by
    obtain ⟨A,hA,hA',ha'⟩ := ha.bound j n N p
    refine ⟨_,hA.mul_left ‖c‖,fun k => mul_nonneg (norm_nonneg _) (hA' k),?_⟩
    filter_upwards [ha'] with q hq
    intro k
    change ‖iteratedFDeriv ℝ n (c • component a j k q.1) q.2‖ * _ ≤ _
    rw [iteratedFDeriv_const_smul_apply
      (((ha.family j k).smooth _).of_le (by simp)).contDiffAt,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq k) (norm_nonneg _)

end Joint
end BerryTabor.Toroidal.RapidModes
