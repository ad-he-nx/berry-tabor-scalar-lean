module

public import BerryTabor.RapidTheorem
public import BerryTabor.RareRapidCompare
public import BerryTabor.RareRapidMask

@[expose] public section


/-! # The angular response to a local variation of the Hamiltonian -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}

open Compactification

variable {W : Set (Point (n+2))} {H : Batch.FunctionSpace d}

theorem rule_congr {p q : Recipe d} {f : Point d → ℝ}
    (he : p.val (lift f) = q.val (lift f)) (δ : ℚ) :
    (rule p δ).symbol f = (rule q δ).symbol f := by
  funext h y
  obtain ⟨x,rfl⟩ := (coord d).surjective y
  have ha : SeqAgreeAt () () x (p.val (lift f)) (q.val (lift f)) := by
    rw [he]
    exact fun _ => Filter.EventuallyEq.rfl
  have hs := ha.steps Filter.EventuallyEq.rfl (order d) δ (d+2) (order d-1)
  unfold rule
  rw [Formal.jet_eq _ _ _ _ (A := lift f) (x := x) (f := f) (by rfl),
    Formal.jet_eq _ _ _ _ (A := lift f) (x := x) (f := f) (by rfl)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [show (p.steps (order d) δ (d+2) (order d-1)).val (lift f) i () x =
    (q.steps (order d) δ (d+2) (order d-1)).val (lift f) i () x from
      (hs i).eq_of_nhds]

def raise (c : ℕ) (H : Background Unit (Space d)) : Background Unit (Space d) :=
  fun j x => H j x + c


lemma ModeRule.raised {a : Background Unit (Space d) → Modes Unit (Space d) (lattice d)}
    (ha : ModeRule a) (c : ℕ) : ModeRule (fun H => a (raise c H)) := by
  constructor
  · intro k
    refine ⟨?_,?_⟩
    · intro u v j x he
      exact (ha.localModes k).germ (H := raise c u) (H' := raise c v)
        (he.fun_comp (· + (c:ℝ)))
    intro Z Y _ _ _ F hF j
    exact (ha.localModes k).family (H := fun z y => raise c (F z y))
      (fun r => (hF r).add (Cube.Family.constant contDiff_const)) j
  intro Z Y _ _ _ F hF
  exact ha.joint (H := fun z y => raise c (F z y))
    (fun r => (hF r).add (Cube.Family.constant contDiff_const))

def response (p : Recipe d) (c m : ℕ) : Recipe d where
  val G i := if i = 0 then Symbol.principal G (lattice d) else if i < order d then
    mask (lift (χ m)) (p.val (raise c G) i) else 0
  rule := by
    intro i
    by_cases h : i = 0
    · simp only [h,ite_true]
      exact ModeRule.principal _
    by_cases h' : i < order d
    · simp only [h,h',ite_false,ite_true]
      exact ((p.rule i).raised c).masked (χ := lift (χ m))
        (fun _ => (χ m).contDiff.comp (coord _).contDiff)
        (fun _ => (χ m).hasCompactSupport.comp_homeomorph (coord _).toHomeomorph)
    simp only [h,h',ite_false]
    exact ModeRule.zero

end BerryTabor.Toroidal.RapidModes
