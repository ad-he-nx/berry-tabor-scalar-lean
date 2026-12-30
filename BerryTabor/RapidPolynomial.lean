module

public import BerryTabor.RapidRule
public import BerryTabor.ConcentrationRapidLower

@[expose] public section


/-! # A concrete rapid Fourier operator with arbitrary fixed Hermitian corrections -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open scoped ComplexConjugate Classical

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
    exact ModeRule.constant RapidModes.zero

lemma good (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : ℕ) :
    RapidModes (A.recipe.val (lift f) i) := by
  unfold recipe
  dsimp only
  split_ifs
  · exact (Nice.principal _ (fun _ => hf.comp (coord _).contDiff)
      (fun _ => hc.comp_homeomorph (coord _).toHomeomorph)).rapidModes
  · exact A.nice _
  · exact RapidModes.zero

lemma first (f : Point d → ℝ) :
    A.recipe.val (lift f) 0 = principal (lift f) (lattice d) := by simp [recipe]

lemma common (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : ℕ) :
    Uniform (A.recipe.val (lift f) i) := by
  unfold recipe
  dsimp only
  split_ifs
  · exact Uniform.of_nice (Nice.principal _ (fun _ => hf.comp (coord _).contDiff)
      (fun _ => hc.comp_homeomorph (coord _).toHomeomorph))
  · exact A.uniform _
  · exact Uniform.zero

theorem implements (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {Q : Family (Operator d)} (hs : ∀ h, IsSelfAdjoint (Q h))
    (hr : Remainder (order d) (Q - A.operator f θ)) :
    Implements A.recipe f θ Q := by
  refine ⟨⟨A.good hf hc,A.common hf hc,?_,hr⟩,A.first f,hs⟩
  intro i hi
  have hh : i ≠ 0 := by unfold order at hi; omega
  simp [recipe,hh,not_lt.mpr hi]

end Lower
end BerryTabor.Toroidal.RapidModes
