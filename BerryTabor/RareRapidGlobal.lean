module

public import BerryTabor.RapidModeRule
public import BerryTabor.RapidPrincipal
public import BerryTabor.RareRapid

@[expose] public section


/-!
# Compactification of local smooth angular rules

Bounds for parametrized symbols specialize to bounds on a neighborhood
of each action point. A finite cover then gives a uniform estimate on
every compact set. Multiplication by a compact action cutoff produces
a global, rapidly decreasing series.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a : Background J E → Modes J E L} {H : Background J E}

namespace ModeRule

theorem smooth (ha : ModeRule a) (hh : ∀ j, ContDiff ℝ ∞ (H j)) (k : L) (j : J) :
    ContDiff ℝ ∞ (mode (a H) k j) := by
  let T := ContinuousLinearMap.inr ℝ ℝ E
  let f := fun (_ : Unit) (_ : ℝ) => a H
  have hf : Joint f := ha.joint (H := fun _ _ => H)
    (fun i => Cube.Family.constant ((hh i).comp contDiff_snd))
  exact ((hf.family j k).smooth ()).comp T.contDiff

theorem local_bound (ha : ModeRule a) (hh : ∀ j, ContDiff ℝ ∞ (H j))
    (j : J) (n N : ℕ) (x : E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 x, ∀ k : L,
      ‖iteratedFDeriv ℝ n (mode (a H) k j) y‖ * (1+‖k‖)^N ≤ B := by
  let T := ContinuousLinearMap.inr ℝ ℝ E
  let f := fun (_ : Unit) (_ : ℝ) => a H
  have hf : Joint f := ha.joint (H := fun _ _ => H)
    (fun i => Cube.Family.constant ((hh i).comp contDiff_snd))
  have ht : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun y => by
    change ‖((0:ℝ),y)‖ ≤ _
    rw [one_mul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  obtain ⟨B,hB,hB',hb⟩ := hf.bound j n N ((),T x)
  refine ⟨∑' k, B k,tsum_nonneg hB',?_⟩
  have hu : Continuous (fun t : E => ((),T t)) := continuous_const.prodMk T.continuous
  filter_upwards [(hu.tendsto x).eventually hb] with y hy
  intro k
  change ‖iteratedFDeriv ℝ n (component f j k () ∘ T) y‖ * _ ≤ _
  rw [T.iteratedFDeriv_comp_right ((hf.family j k).smooth ()) _ (by simp)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    ((hy k).trans (hB.le_tsum k (fun i _ => hB' i)))
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) ht)

theorem compact_bound (ha : ModeRule a) (hh : ∀ j, ContDiff ℝ ∞ (H j))
    (j : J) (n N : ℕ) {K : Set E} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ k : L,
      ‖iteratedFDeriv ℝ n (mode (a H) k j) y‖ * (1+‖k‖)^N ≤ B := by
  refine hK.induction_on (p := fun s => ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ s, ∀ k : L,
    ‖iteratedFDeriv ℝ n (mode (a H) k j) y‖ * (1+‖k‖)^N ≤ B)
    ⟨0,le_rfl,fun _ h => by contradiction⟩ ?_ ?_ ?_
  · rintro s t hst ⟨B,hB,hb⟩
    exact ⟨B,hB,fun y hy => hb y (hst hy)⟩
  · rintro s t ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
    refine ⟨max A B,le_max_of_le_left hA,fun y hy k => ?_⟩
    rcases hy with h|h
    · exact (ha y h k).trans (le_max_left _ _)
    · exact (hb y h k).trans (le_max_right _ _)
  · intro x _
    obtain ⟨B,hB,hb⟩ := ha.local_bound hh j n N x
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hb,B,hB,fun _ hy => hy⟩

theorem bound_of_uniform (ha : ModeRule a) (hh : ∀ j, ContDiff ℝ ∞ (H j))
    (hu : Uniform (a H)) (j : J) (n N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ∀ k : L,
      ‖iteratedFDeriv ℝ n (mode (a H) k j) y‖ * (1+‖k‖)^N ≤ B := by
  obtain ⟨K,hK,h⟩ := hu j
  obtain ⟨B,hB,hb⟩ := ha.compact_bound hh j n N hK
  refine ⟨B,hB,fun y k => ?_⟩
  by_cases hy : y ∈ K
  · exact hb y hy k
  have he : mode (a H) k j =ᶠ[𝓝 y] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact h k z hz
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,zero_mul]
  exact hB

theorem rapid [Fintype J] (ha : ModeRule a) (hh : ∀ j, ContDiff ℝ ∞ (H j))
    (hu : Uniform (a H)) : RapidModes (a H) where
  good k := by
    refine ⟨ha.smooth hh k,fun j => ?_⟩
    obtain ⟨K,hK,h⟩ := hu j
    exact HasCompactSupport.intro hK (h k)
  decay n N := by
    choose B hB hb using fun j => ha.bound_of_uniform hh hu j n N
    exact ⟨∑ j, B j,Finset.sum_nonneg fun j _ => hB j,fun j y k =>
      (hb j y k).trans (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ _))⟩

end ModeRule

end BerryTabor.Toroidal.RapidModes
