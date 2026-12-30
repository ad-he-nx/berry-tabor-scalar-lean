module

public import BerryTabor.RareWaveEnergy
public import BerryTabor.WaveRule
public import BerryTabor.MatchingWaveModel
public import BerryTabor.AtlasTheorem

@[expose] public section


/-!
# An atlas of toroidal Weyl expansions before normalization

A separate reference recipe is fixed on each chart. For a finite
selection of boxes we assume an actual self-adjoint toroidal expansion
whose coefficients before conjugation agree locally with those recipes.
The frequency, normal-form calculus, scalar corrections and their local
laws are then determined by the construction.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Selection
open IntegralActions (Space coord lattice)
open Rare.Box (Point partial₀)
open Symbol Toroidal

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    {B : Selection V O f} (G : B.Geometry)
    (p : ℕ → Recipe (n+2))

/-- All data refer to the untransformed operator. Its finite support
and order remainder are encoded by membership in the toroidal calculus. -/
structure FourierCharts where
  θ : ℝ → Fin B.m → Space (n+2)
  Q : Family (Op (Fin B.m) (lattice (n+2)))
  op : Q ∈ (calculus θ (order (n+2))).ops
  sa : ∀ h, IsSelfAdjoint (Q h)
  first : (calculus θ (order (n+2))).c 0 Q = Symbol.principal G.g (lattice (n+2))
  germ : ∀ i, ∀ x ∈ G.charts.region i,
    SeqAgreeAt i () x (fun k => (calculus θ (order (n+2))).c k Q)
      ((p (B.κ i)).val (lift (f (B.κ i))))

namespace FourierCharts
variable {G p} (T : FourierCharts G p)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : V.Projects O f)
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0)

theorem frequency_smooth (G : B.Geometry) (i : Fin B.m) :
    ContDiff ℝ ∞ (G.charts.ω i) := by
  have he : G.charts.ω i = frequencies G.g i := by
    funext x
    exact ext_inner_left ℝ fun k => (G.gradient i x k).trans (frequencies_inner G.g i x k).symm
  rw [he]
  exact (InnerProductSpace.toDual ℝ _).symm.contDiff.comp
    ((G.smooth i).fderiv_right (m := ∞) (by simp))

def weyl : WeylRules (calculus (L := lattice (n+2)) T.θ (order (n+2))) G.g G.charts.ω :=
  Toroidal.rules T.θ _ G.smooth (frequency_smooth G) G.gradient

def model : Model (G.model hf hp hne T.θ) (Toroidal.F (Fin B.m) (lattice (n+2))) :=
  Toroidal.model (G.model hf hp hne T.θ) (calculus (L := lattice (n+2)) T.θ (order (n+2)))
    (fun _ hx => certificate (L := lattice (n+2)) (θ := T.θ) (K := order (n+2)) hx) T.weyl T.Q T.op T.sa T.first

theorem local_rule (q : ℚ) (hq : (0:ℝ) < q) (h : ℝ) (i : Fin B.m)
    (x : Space (n+2)) (hx : x ∈ G.charts.region i) :
    ((T.model hf hp hne).effective hq).H h i x =
      (rule (p (B.κ i)) q).symbol (f (B.κ i)) h (coord _ x) := by
  exact (p (B.κ i)).energy_steps (B := lift (f (B.κ i))) (j := i) (j' := ()) (x := x) T.weyl rfl G.gradient (coord _) T.op T.sa T.first
    (G.germ i x hx) (T.germ i x hx) hq (by omega : 0 < (n+2)+2)
    (order (n+2)-1) (by unfold order;omega) (f := f (B.κ i)) (by rfl) h

/-- This Hilbert space is nontrivial as soon as one technical box is
retained. A positive-volume band always allows such a selection. -/
theorem nontrivial_space (hm : 0 < B.m) : Nontrivial (Toroidal.F (Fin B.m) (lattice (n+2))) := by
  refine ⟨e (⟨0,hm⟩ : Fin B.m) (0 : lattice (n+2)),0,?_⟩
  intro h
  have hh := congrArg norm h
  rw [e_norm,norm_zero] at hh
  exact one_ne_zero hh

def realize {S : ℝ → SpectralBand} (hm : 0 < B.m)
    (he : Egorov (T.model hf hp hne) S) :
    Realization G hf hp hne (fun q j => rule (p j) q) S where
  θ := T.θ
  F := Toroidal.F (Fin B.m) (lattice (n+2))
  nontrivial := nontrivial_space hm
  M := T.model hf hp hne
  egorov := he
  local_rule q hq := Eventually.of_forall fun h => T.local_rule hf hp hne q hq h

end FourierCharts
end BerryTabor.Selection
