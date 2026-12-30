module

public import BerryTabor.MatchingWaveLocalization

@[expose] public section


/-!
# Elliptic principal symbol and lower coefficients of the same growth order

The positive weight f+c controls both the symbol and its translations.
The lower coefficients need the corresponding relative bounds on values
and ordinary smoothness and rapid decay on compact action sets.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification

variable {d : ℕ} {a b : ℝ} {f : Point d → ℝ} {W : Set (Point d)}

structure GrowingLower (f : Point d → ℝ) where
  a : ℕ → Modes Unit (Space d) (lattice d)
  nice : ∀ i m, RapidModes (mask (lift (χ m)) (a i))
  hermitian : ∀ i, Toroidal.adj (a i) = a i
  c : ℝ
  pos : ∀ x, 1 ≤ f x + c
  growth : ∃ K : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ x y, f (x+y)+c ≤ D*(1+‖y‖)^K*(f x+c)
  decay : ∀ i N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x (k : lattice d),
    ‖a i j x k‖ * (1+‖k‖)^N ≤ C*(f (coord d x)+c)

namespace GrowingLower

variable (A : GrowingLower f) (θ : Offset d)

def cut (m : ℕ) : Lower d where
  a i := mask (lift (χ m)) (A.a i)
  nice i := A.nice i m
  uniform i := mask_uniform (fun _ => (χ m).hasCompactSupport.comp_homeomorph
    (coord d).toHomeomorph) _
  hermitian i := by rw [mask_adj,A.hermitian]

/-- Divide each column by the principal weight at its input action. -/
def relative (i : ℕ) (h : ℝ) : Modes Unit (Space d) (lattice d) :=
  fun j x k => ((f (coord d (x - (h/2) • (k:Space d))) + A.c)⁻¹ : ℝ) • A.a i j x k

def coupling (θ : Offset d) (h : ℝ) : Operator d :=
  ∑ i ∈ Finset.Ico 1 (order d), h^i • quant θ h (A.relative i h)

def shortCoupling (θ : Offset d) (h : ℝ) : Operator d :=
  ∑ i ∈ Finset.Ico 1 (order d), h^i • short θ h (A.relative i h)

end GrowingLower
end BerryTabor.Toroidal.RapidModes
