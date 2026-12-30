module

public import BerryTabor.DivisionJet

@[expose] public section


/-! # The loss of one vanishing degree in a smooth Hadamard quotient -/
noncomputable section
namespace BerryTabor.Canonical.Division.Flat
open Set Filter Topology MeasureTheory Hadamard
open scoped ContDiff

variable {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n m : ℕ} {x : E}

theorem avg {f : E × ℝ → F} (hs : ContDiff ℝ ∞ f)
    (h : ∀ t : ℝ, Flat n f (x,t)) : Flat n (average f) x := by
  induction n generalizing F with
  | zero => intro j hj; omega
  | succ n ih =>
    apply Flat.of_deriv
    · simp [average,show ∀ t : ℝ, f (x,t) = 0 from fun t => (h t).at_zero (by omega)]
    rw [show fderiv ℝ (average f) = average (baseDeriv f)
      from funext fun y => (derivative hs y).fderiv]
    apply ih (partial_smooth hs)
    intro t
    exact ((h t).deriv (Nat.lt_succ_self _)).post (hs.fderiv_right (by simp))
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ))

theorem quotient_zero {f : E × V → F} (hs : ContDiff ℝ ∞ f)
    (h : Flat n f (x,0)) (hm : m < n) :
    Flat m (quotient f) (x,0) := by
  apply avg (fiber_smooth hs)
  intro t
  let g (u : (E × V) × ℝ) := (u.1.1,u.2 • u.1.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he : Flat m (fderiv ℝ f) (g ((x,0),t)) := by
    simpa only [g,smul_zero] using h.deriv hm
  have hd := hs.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)
  exact (he.comp hd hg).post (hd.comp hg)
    ((ContinuousLinearMap.compL ℝ V (E × V) F).flip (ContinuousLinearMap.inr ℝ E V))

end BerryTabor.Canonical.Division.Flat
