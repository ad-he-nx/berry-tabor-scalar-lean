module

public import BerryTabor.MatchingWaveStatistics
public import BerryTabor.RareRapidMask

@[expose] public section


/-!
# Bounded angular symbols with unrestricted action support

The coefficient values are bounded with rapid angular decay, uniformly
in action. Bounds on action derivatives are required only on compact
sets. Each mask gives a compactly supported lower-order symbol.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification

variable {n d : ℕ} {a b : ℝ} {f : Point d → ℝ} {W : Set (Point d)}

structure BoundedLower (d : ℕ) where
  a : ℕ → Modes Unit (Space d) (lattice d)
  decay : ∀ i N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x (k : lattice d),
    ‖a i j x k‖ * (1+‖k‖)^N ≤ C
  nice : ∀ i m, RapidModes (mask (lift (χ m)) (a i))
  hermitian : ∀ i, Toroidal.adj (a i) = a i

namespace BoundedLower

variable (A : BoundedLower d) (θ : Offset d)

def cut (m : ℕ) : Lower d where
  a i := mask (lift (χ m)) (A.a i)
  nice i := A.nice i m
  uniform i := mask_uniform (fun _ => (χ m).hasCompactSupport.comp_homeomorph
    (coord d).toHomeomorph) _
  hermitian i := by rw [mask_adj,A.hermitian]

def coupling (θ : Offset d) (h : ℝ) : Operator d :=
  ∑ i ∈ Finset.Ico 1 (order d), h^i • quant θ h (A.a i)

def shortCoupling (θ : Offset d) (h : ℝ) : Operator d :=
  ∑ i ∈ Finset.Ico 1 (order d), h^i • short θ h (A.a i)

def full (f : Point d → ℝ) (θ : Offset d) (h : ℝ) : State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A.coupling θ h)

def shortFull (f : Point d → ℝ) (θ : Offset d) (h : ℝ) : State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A.shortCoupling θ h)

def withTail (f : Point d → ℝ) (θ : Offset d) (R : ℝ → Operator d) (h : ℝ) :
    State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A.coupling θ h + R h)

end BoundedLower

def BoundedLimit (A : BoundedLower d) (W : Set (Point d)) (f : Point d → ℝ) :=
  (∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume f a b),
    f ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      Statistics V hν (A.full f θ) ∧
      ∀ R : ℝ → Operator d, (∀ h, IsSelfAdjoint (R h)) →
        Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          Statistics V hν (A.withTail f θ R)

end BerryTabor.Toroidal.RapidModes
