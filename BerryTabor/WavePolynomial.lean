module

public import BerryTabor.WaveRule
public import BerryTabor.MatchingWaveFinite

@[expose] public section


/-! # A concrete finite Fourier operator with arbitrary fixed Hermitian corrections -/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open scoped ComplexConjugate Classical

/-- Only indices 1 through order d − 1 are used. -/
structure Lower (d : ℕ) where
  a : ℕ → Modes Unit (Space d) (lattice d)
  nice : ∀ i, Nice (a i)
  hermitian : ∀ i, adj (a i) = a i

namespace Lower
variable (A : Lower d) {f : Point d → ℝ} (θ : Offset d)

def recipe : Recipe d where
  val H i := if i = 0 then principal H (lattice d) else if i < order d then A.a i else 0
  rule := by
    intro i
    by_cases h : i = 0
    · simp only [h,ite_true]
      exact ModeRule.principal _
    by_cases h' : i < order d
    · simp only [h,h',ite_false,ite_true]
      exact ModeRule.constant (A.nice i)
    simp only [h,h',ite_false]
    exact ModeRule.constant Nice.zero

def operator (f : Point d → ℝ) (θ : Offset d) :=
  expand θ (order d) (A.recipe.val (lift f))

lemma good (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : ℕ) :
    Nice (A.recipe.val (lift f) i) := by
  unfold recipe
  dsimp only
  split_ifs
  · exact Nice.principal _ (fun _ => hf.comp (coord _).contDiff)
      (fun _ => hc.comp_homeomorph (coord _).toHomeomorph)
  · exact A.nice _
  · exact Nice.zero

lemma first (f : Point d → ℝ) :
    A.recipe.val (lift f) 0 = principal (lift f) (lattice d) := by simp [recipe]

lemma adjoint (f : Point d → ℝ) (i : ℕ) :
    adj (A.recipe.val (lift f) i) = A.recipe.val (lift f) i := by
  by_cases hi : i = 0
  · rw [hi,A.first]
    funext j x k
    by_cases h : k = 0 <;> simp [adj,Symbol.principal,h]
  by_cases h : i < order d
  · simpa only [recipe,hi,h,ite_false,ite_true] using A.hermitian i
  funext j x k
  simp [adj,recipe,hi,h]

theorem implements (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Implements A.recipe f θ (A.operator f θ) := by
  refine ⟨⟨A.good hf hc,?_,?_⟩,A.first f,?_⟩
  · intro i hi
    have hh : i ≠ 0 := by unfold order at hi; omega
    simp [recipe,hh,not_lt.mpr hi]
  · unfold operator
    rw [sub_self]
    exact Remainder.zero
  intro h
  have he := expand_star θ (order d) (A.good hf hc)
  simp_rw [A.adjoint] at he
  exact congrFun he h

end Lower
end BerryTabor.Toroidal
