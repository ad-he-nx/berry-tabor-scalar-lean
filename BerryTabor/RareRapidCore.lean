module

public import BerryTabor.ModeLinear
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section


/-!
# Rapidly decreasing angular coefficients

The weight bounds hold jointly in all chart indices and over the whole
action space. The constants may depend on the derivative and output weight.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Λ]

structure RapidModes (a : Modes J E Λ) : Prop where
  good : ∀ k, Good (mode a k)
  decay : ∀ n N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x (k : Λ),
    ‖iteratedFDeriv ℝ n (mode a k j) x‖ * (1 + ‖k‖)^N ≤ C

variable {a b : Modes J E Λ}

theorem Nice.rapidModes [Fintype J] (ha : Nice a) : RapidModes a where
  good := ha.good
  decay n N := by
    obtain ⟨s,hs⟩ := ha.finite
    choose C hC using fun (k : Λ) j =>
      (((ha.good k).compact j).iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
        (((ha.good k).smooth j).continuous_iteratedFDeriv (by simp))
    obtain ⟨D,hD⟩ := Finite.exists_le fun i : ↥s × J =>
      C i.1 i.2 * (1 + ‖i.1.val‖)^N
    refine ⟨max D 0,le_max_right _ _,fun j x k => ?_⟩
    by_cases hk : k ∈ s
    · exact (mul_le_mul_of_nonneg_right (hC k j x) (by positivity : 0 ≤ (1+‖k‖)^N)).trans
        ((hD (⟨k,hk⟩,j)).trans (le_max_left _ _))
    rw [hs k hk,Pi.zero_apply,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,zero_mul]
    exact le_max_right _ _

namespace RapidModes

/-- Uniform compact support in action, shared by every harmonic. -/
def Uniform (a : Modes J E Λ) : Prop :=
  ∀ j, ∃ K : Set E, IsCompact K ∧ ∀ k x, x ∉ K → a j x k = 0

theorem bound (ha : RapidModes a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x (k : Λ), ‖a j x k‖ * (1+‖k‖)^N ≤ C := by
  simpa only [norm_iteratedFDeriv_zero,mode] using ha.decay 0 N

theorem zero : RapidModes (0 : Modes J E Λ) where
  good _ := Good.zero _ _
  decay n N := by
    refine ⟨0,le_rfl,fun j x k => ?_⟩
    rw [mode_zero,Pi.zero_apply,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,zero_mul]

theorem add (ha : RapidModes a) (hb : RapidModes b) : RapidModes (a+b) where
  good k := (ha.good k).add (hb.good k)
  decay n N := by
    obtain ⟨A,hA,hA'⟩ := ha.decay n N
    obtain ⟨B,hB,hB'⟩ := hb.decay n N
    refine ⟨A+B,add_nonneg hA hB,fun j x k => ?_⟩
    rw [mode_add,Pi.add_apply,iteratedFDeriv_add_apply
      (((ha.good k).smooth j).of_le (by simp)).contDiffAt
      (((hb.good k).smooth j).of_le (by simp)).contDiffAt]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
    rw [add_mul]
    exact add_le_add (hA' j x k) (hB' j x k)

theorem smul (ha : RapidModes a) (t : ℝ) : RapidModes (t • a) where
  good k := (ha.good k).smul t
  decay n N := by
    obtain ⟨A,hA,hA'⟩ := ha.decay n N
    refine ⟨‖t‖*A,by positivity,fun j x k => ?_⟩
    rw [mode_smul,Pi.smul_apply,iteratedFDeriv_const_smul_apply
      (((ha.good k).smooth j).of_le (by simp)).contDiffAt,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA' j x k) (norm_nonneg t)

theorem neg (ha : RapidModes a) : RapidModes (-a) := by simpa using ha.smul (-1)

theorem sub (ha : RapidModes a) (hb : RapidModes b) : RapidModes (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Modes J E Λ}
    (h : ∀ i ∈ s, RapidModes (f i)) : RapidModes (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end RapidModes
end BerryTabor.Toroidal
