module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section


/-!
# Smooth compactly supported coefficients of toroidal Weyl modes

Finite families have a common bound, also after any fixed list of
directional derivatives. The operations used in the coefficient formulas
preserve the class.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Good (f : J → E → ℂ) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (f j)
  compact : ∀ j, HasCompactSupport (f j)

variable {f g : J → E → ℂ}

namespace Good

theorem bound [Fintype J] (hf : Good f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, ‖f j x‖ ≤ C := by
  choose C hC using fun j => (hf.compact j).exists_bound_of_continuous (hf.smooth j).continuous
  have hp (j : J) : 0 ≤ C j := (norm_nonneg _).trans (hC j 0)
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => hp j,?_⟩
  exact fun j x => (hC j x).trans (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ _))

theorem zero (J E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Good (0 : J → E → ℂ) where
  smooth _ := contDiff_const
  compact _ := by
    change HasCompactSupport (0 : E → ℂ)
    simp [HasCompactSupport,tsupport,Function.support]

theorem add (hf : Good f) (hg : Good g) : Good (f+g) where
  smooth j := (hf.smooth j).add (hg.smooth j)
  compact j := (hf.compact j).add (hg.compact j)

theorem neg (hf : Good f) : Good (-f) where
  smooth j := (hf.smooth j).neg
  compact j := (hf.compact j).neg

theorem sub (hf : Good f) (hg : Good g) : Good (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (hf : Good f) (c : ℝ) : Good (c • f) where
  smooth j := (hf.smooth j).const_smul c
  compact j := (hf.compact j).smul_left (f := fun _ => c)

theorem smul_complex (hf : Good f) (c : ℂ) : Good (c • f) where
  smooth j := (hf.smooth j).const_smul c
  compact j := (hf.compact j).smul_left (f := fun _ => c)

theorem mul (hf : Good f) (hg : Good g) : Good (f*g) where
  smooth j := (hf.smooth j).mul (hg.smooth j)
  compact j := (hf.compact j).mul_right (f' := g j)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → J → E → ℂ}
    (h : ∀ i ∈ s, Good (F i)) : Good (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Good

def directional (f : J → E → ℂ) (v : E) : J → E → ℂ := fun j x => fderiv ℝ (f j) x v

lemma Good.directional (hf : Good f) (v : E) : Good (directional f v) where
  smooth j := ((hf.smooth j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  compact j := (hf.compact j).fderiv_apply ℝ v

/-- Interaction of frequency k in the first factor with frequency l in the
second, evaluated at the Weyl midpoint. -/
def convolution (f g : J → E → ℂ) (k l : E) (h : ℝ) (j : J) (x : E) : ℂ :=
  f j (x + (h/2) • l) * g j (x - (h/2) • k)

lemma convolution_zero (f g : J → E → ℂ) (k l : E) :
    convolution f g k l 0 = f * g := by
  funext j x
  simp [convolution]

end BerryTabor.Toroidal
