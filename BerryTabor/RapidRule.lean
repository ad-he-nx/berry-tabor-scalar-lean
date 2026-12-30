module

public import BerryTabor.RapidTheory
public import BerryTabor.Realization
public import BerryTabor.RapidTrack
public import BerryTabor.WaveRule
public import BerryTabor.SingleAction

@[expose] public section


/-! # The rapid torus normal form has a fixed smooth local rule -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

abbrev Recipe (d : ℕ) := Formal Unit (lattice d)
def rule (p : Recipe d) (q : ℚ) : Jet.Rule d :=
  (p.steps (order d) q (d+2) (order d - 1)).jet (coord d) (order d) ()

variable {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (θ : Offset d)

def weyl (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (θ : Offset d) :
    WeylRules (calculus (L := lattice d) θ (order d)) (lift f) (freq f) :=
  rules θ _ (fun _ => hf.comp (coord _).contDiff) (smooth_freq hf)
    (fun _ => ((Jets.frequency_compact hc).comp_homeomorph (coord d).toHomeomorph).comp_left
      (g := (coord d).symm) (map_zero _))
    (fun _ => Jets.divisor_eq hf)

variable {θ} {p : Recipe d} {P : Family (Operator d)}

structure Implements (p : Recipe d) (f : Point d → ℝ) (θ : Offset d)
    (P : Family (Operator d)) : Prop where
  rep : Represents θ (order d) P (p.val (lift f))
  first : p.val (lift f) 0 = principal (lift f) (lattice d)
  sa : ∀ h, IsSelfAdjoint (P h)

namespace Implements

variable (hP : Implements p f θ P)
include hP

lemma op : P ∈ (calculus θ (order d)).ops := ⟨_,hP.rep⟩

lemma principal_eq : (calculus θ (order d)).c 0 P = principal (lift f) (lattice d) :=
  (congrFun hP.rep.coeff_eq 0).trans hP.first

variable (hc : HasCompactSupport f)
include hf hc in
lemma local_rule {q : ℚ} (hq : (0 : ℝ) < q) (h : ℝ) (x : Space d) :
    energy (calculus θ (order d))
      (twist ((weyl hf hc θ).steps P q (d+2) (order d - 1)) P) h () x =
      (rule p q).symbol f h (coord d x) := by
  let r := p.steps (order d) q (d+2) (order d - 1)
  have he := p.rep_steps (weyl hf hc θ) rfl (fun _ => Jets.divisor_eq hf) hP.rep hP.sa
    hq (by omega : 0 < d+2) (order d - 1) (by unfold order; omega)
  have hp := ((weyl hf hc θ).normalize hP.op hP.sa hP.principal_eq hq
    (by omega : 0 < d+2) (order d - 1) (by unfold order; omega)).2.2.1
  unfold rule
  rw [energy_formula _ (by unfold order; omega) hp,
    Formal.jet_eq _ _ _ _ (A := lift f) (x := x) (f := f) (by rfl)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hc := congrFun he.coeff_eq i
  change h ^ i * (coeff θ (order d) i _ () x 0).re = _
  rw [hc]

end Implements
end BerryTabor.Toroidal.RapidModes
