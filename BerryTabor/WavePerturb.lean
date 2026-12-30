module

public import BerryTabor.WaveSupport
public import BerryTabor.MatchingWaveElliptic

@[expose] public section


/-! # The unbounded Fourier operator before restricting to an energy band -/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open scoped lp

namespace Lower
variable (A : Lower d) (θ : Offset d)

def full (f : Point d → ℝ) (θ : Offset d) (h : ℝ) : State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A.coupling θ h)

theorem coupling_sa (h : ℝ) : IsSelfAdjoint (A.coupling θ h) := by
  change star (A.coupling θ h) = _
  erw [coupling,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (quant θ h (A.a i)),star_smul,
    quant_star θ h (A.nice i),A.hermitian]
  simp

theorem selfAdjoint (f : Point d → ℝ) (h : ℝ) : IsSelfAdjoint (A.full f θ h) :=
  perturbed_selfAdjoint _ _ (A.coupling_sa θ h)

theorem decompose (f : Point d → ℝ) (h : ℝ) :
    A.operator f θ h = quant θ h (Symbol.principal (lift f) (lattice d)) + A.coupling θ h := by
  unfold operator expand
  rw [← Finset.sum_range_add_sum_Ico _ (by unfold order; omega : 1 ≤ order d),
    Finset.sum_range_one,A.first,pow_zero]
  have hu : (1:ℝ) • quant θ h (Symbol.principal (lift f) (lattice d)) =
      quant θ h (Symbol.principal (lift f) (lattice d)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply,one_smul]
  rw [hu,coupling]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_Ico.mp hi
  simp [recipe,hi.2,show i ≠ 0 by omega]

lemma on_basis {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : ℝ) (i : Index d) :
    A.operator f θ h (basis Unit (lattice d) i) =
      (f (location θ h i) : ℂ) • basis Unit (lattice d) i +
        A.coupling θ h (basis Unit (lattice d) i) := by
  rw [A.decompose,add_apply]
  have hp := A.good hf hc 0
  rw [A.first] at hp
  exact congrArg (· + _) (Weyl.principal_diag θ hp h i.1 i.2)

end Lower
end BerryTabor.Toroidal
