module

public import BerryTabor.MorseLemma
public import BerryTabor.StationaryLaplace
public import Mathlib.LinearAlgebra.QuadraticForm.Real

@[expose] public section


/-! # Reduction of the Hessian to signed squares by Sylvester's law -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


open Stationary
variable {m : ℕ}

theorem diagonal_aux (H : Hess (E m)) (hs : ∀ x y, H x y = H y x)
    (n : ℕ) (hn : Module.finrank ℝ (E m) = n) :
    ∃ (L : E m ≃L[ℝ] E n) (q : Fin n → ℝ), (∀ i, q i = -1 ∨ q i = 1) ∧
      ∀ x, H x x = form q (L x) := by
  subst n
  let B : LinearMap.BilinForm ℝ (E m) := LinearMap.mk₂ ℝ (fun x y => H x y)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have he : QuadraticMap.associated B.toQuadraticMap = B :=
    QuadraticMap.associated_left_inverse ℝ (B₁ := B) hs
  have hb : (QuadraticMap.associated B.toQuadraticMap).SeparatingLeft := by
    rw [he]
    intro x hx
    apply H.injective
    ext y
    rw [map_zero]
    exact hx y
  obtain ⟨q,hq,⟨e⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared _ hb
  let L := e.toLinearEquiv.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).symm
  refine ⟨L,q,hq,fun x => ?_⟩
  have h := e.map_app' x
  simp only [QuadraticMap.weightedSumSquares_apply,smul_eq_mul,← sq] at h
  exact h.symm

end BerryTabor.Morse
