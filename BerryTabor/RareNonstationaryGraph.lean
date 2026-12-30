module

public import BerryTabor.RareNonstationaryUniform

@[expose] public section


/-!
# Disjoint canonical images exclude critical points

Two phases share the configuration variables. Each may also use its
own auxiliary variables. In those directions the other phase is
constant. A critical point of the phase difference would therefore
give two stationary auxiliary points with the same physical covector.
This is excluded by disjointness of the two prescribed images.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Nonstationary

abbrev Variables (m : ℕ) := EuclideanSpace ℝ (Fin m)

structure Interaction {X : Type*} (S T : Set X) where
  m : ℕ
  Z : Type
  topology : TopologicalSpace Z
  left : Z → Variables m → ℝ
  right : Z → Variables m → ℝ
  amplitude : Z → Variables m → ℂ
  smooth_left : Cube.Family left
  smooth_right : Cube.Family right
  smooth_amplitude : Cube.Family amplitude
  compact : HasCompactSupport (Function.uncurry amplitude)
  leftAux : Set (Variables m)
  rightAux : Set (Variables m)
  physical : Variables m → (Variables m →L[ℝ] ℝ) → X
  left_inactive : ∀ z x v, v ∈ rightAux → fderiv ℝ (left z) x v = 0
  right_inactive : ∀ z x v, v ∈ leftAux → fderiv ℝ (right z) x v = 0
  left_graph : ∀ z x, (z,x) ∈ tsupport (Function.uncurry amplitude) →
    (∀ v ∈ leftAux, fderiv ℝ (left z) x v = 0) → physical x (fderiv ℝ (left z) x) ∈ S
  right_graph : ∀ z x, (z,x) ∈ tsupport (Function.uncurry amplitude) →
    (∀ v ∈ rightAux, fderiv ℝ (right z) x v = 0) → physical x (fderiv ℝ (right z) x) ∈ T

namespace Interaction

variable {X : Type*} {S T : Set X} (A : Interaction S T)

attribute [local instance] Interaction.topology

def phase (z : A.Z) (x : Variables A.m) := A.right z x - A.left z x

theorem no_critical (hd : Disjoint S T)
    (p : A.Z × Variables A.m) (hp : p ∈ tsupport (Function.uncurry A.amplitude)) :
    fderiv ℝ (A.phase p.1) p.2 ≠ 0 := by
  rintro h
  obtain ⟨z,x⟩ := p
  have he : fderiv ℝ (A.right z) x = fderiv ℝ (A.left z) x := by
    apply sub_eq_zero.mp
    rw [← fderiv_sub ((A.smooth_right.smooth z).differentiable (by simp) x)
      ((A.smooth_left.smooth z).differentiable (by simp) x)]
    exact h
  have hl := A.left_graph z x hp (by rw [← he]; exact A.right_inactive z x)
  have hr := A.right_graph z x hp (by rw [he]; exact A.left_inactive z x)
  rw [he] at hr
  exact disjoint_left.mp hd hl hr

theorem uniform_decay (hd : Disjoint S T) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z (h : ℝ), 0 < h →
      ‖osc volume (A.phase z) (A.amplitude z) h‖ ≤ B*h^N :=
  decay volume (A.smooth_right.sub A.smooth_left) A.smooth_amplitude A.compact
    (A.no_critical hd) N

end Interaction
end BerryTabor.Nonstationary
