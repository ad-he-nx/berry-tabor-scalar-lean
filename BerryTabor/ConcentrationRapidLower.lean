module

public import BerryTabor.ConcentrationRapidSupport
public import BerryTabor.ConcentrationRapidPolynomial
public import BerryTabor.WaveWindow

@[expose] public section


/-!
# Rapid lower coefficients and action-local approximants

The lower operator is the true angular series at each positive order.
The auxiliary short operator agrees with it modulo a norm remainder
at every order and vanishes on basis states outside one fixed compact
action region.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

structure Lower (d : ℕ) where
  a : ℕ → Modes Unit (Space d) (lattice d)
  nice : ∀ i, RapidModes (a i)
  uniform : ∀ i, Uniform (a i)
  hermitian : ∀ i, Toroidal.adj (a i) = a i

namespace Lower

variable (A : Lower d) (θ : Offset d)

def coupling (θ : Offset d) (h : ℝ) : Operator d :=
  ∑ i ∈ Finset.Ico 1 (order d), h^i • quant θ h (A.a i)

def shortCoupling (θ : Offset d) (h : ℝ) : Operator d :=
  ∑ i ∈ Finset.Ico 1 (order d), h^i • short θ h (A.a i)

def full (f : Point d → ℝ) (θ : Offset d) (h : ℝ) : State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A.coupling θ h)

def shortFull (f : Point d → ℝ) (θ : Offset d) (h : ℝ) : State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A.shortCoupling θ h)

def coefficients (f : Point d → ℝ) (i : ℕ) :=
  if i = 0 then principal (lift f) (lattice d) else if i < order d then A.a i else 0

def operator (f : Point d → ℝ) (θ : Offset d) :=
  expand θ (order d) (A.coefficients f)

def shortOperator (f : Point d → ℝ) (θ : Offset d) :=
  A.operator f θ - (A.coupling θ - A.shortCoupling θ)

theorem coupling_sa (h : ℝ) : IsSelfAdjoint (A.coupling θ h) := by
  change star (A.coupling θ h) = _
  erw [coupling,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (quant θ h (A.a i)),star_smul,
    quant_star θ h (A.nice i),A.hermitian]
  simp

theorem shortCoupling_sa (h : ℝ) : IsSelfAdjoint (A.shortCoupling θ h) := by
  change star (A.shortCoupling θ h) = _
  erw [shortCoupling,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : star (short θ h (A.a i)) = short θ h (A.a i) :=
    short_sa θ h (A.nice i) (A.hermitian i)
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (short θ h (A.a i)),star_smul,hs]
  simp

theorem selfAdjoint (f : Point d → ℝ) (h : ℝ) : IsSelfAdjoint (A.full f θ h) :=
  perturbed_selfAdjoint _ _ (A.coupling_sa θ h)

theorem shortSA (f : Point d → ℝ) (h : ℝ) : IsSelfAdjoint (A.shortFull f θ h) :=
  perturbed_selfAdjoint _ _ (A.shortCoupling_sa θ h)

theorem coupling_error (K : ℕ) : Remainder K (A.coupling θ - A.shortCoupling θ) := by
  let R (i : ℕ) := (fun h => quant θ h (A.a i)) - fun h => short θ h (A.a i)
  have he : A.coupling θ - A.shortCoupling θ =
      ∑ i ∈ Finset.Ico 1 (order d), liftPower i (R i) := by
    funext h
    simp only [Pi.sub_apply,coupling,shortCoupling,Finset.sum_apply,liftPower,R,
      smul_sub,Finset.sum_sub_distrib]
  rw [he]
  exact Remainder.sum _ fun i _ =>
    (lift_order i (short_error θ K (A.nice i))).weaken (by omega)

theorem short_error (f : Point d → ℝ) (K : ℕ) :
    Remainder K (A.shortOperator f θ - A.operator f θ) := by
  rw [shortOperator,sub_right_comm,sub_self,zero_sub]
  exact (A.coupling_error θ K).neg

theorem support : ∃ K : Set (Point d), IsCompact K ∧
    ∀ θ : Offset d, ∀ h : ℝ, ∀ i : Index d,
      location θ h i ∉ K → A.shortCoupling θ h (basis Unit (lattice d) i) = 0 := by
  choose C hc hh using fun j => short_action (A.nice j) (A.uniform j)
  let s := Finset.Ico 1 (order d)
  refine ⟨⋃ j ∈ s, C j,s.finite_toSet.isCompact_biUnion (fun j _ => hc j),?_⟩
  intro u h i hx
  rw [shortCoupling,sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hn : location u h i ∉ C j := fun he => hx (mem_iUnion₂.mpr ⟨j,hj,he⟩)
  rw [smul_apply,hh j u h i hn,smul_zero]

