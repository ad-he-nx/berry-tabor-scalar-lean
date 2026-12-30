module

public import BerryTabor.RareRapidEnergy
public import BerryTabor.RapidRule
public import BerryTabor.RareRapidModel
public import BerryTabor.RareWaveAtlas

@[expose] public section


/-!
# An atlas of smooth toroidal Weyl expansions before normalization

There is no angular cutoff. For each finite selection an actual
self-adjoint operator expansion agrees as a germ with one fixed recipe
for each chart. The recipes, the selected operator and its compact
extensions need not use the same domain.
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
    (p : ℕ → RapidModes.Recipe (n+2))

/-- The order remainder and angular decay are both supplied by membership
in the toroidal calculus. Agreement here concerns the original operator. -/
structure RapidCharts where
  θ : ℝ → Fin B.m → Space (n+2)
  Q : Family (Op (Fin B.m) (lattice (n+2)))
  op : Q ∈ (RapidModes.calculus θ (order (n+2))).ops
  sa : ∀ h, IsSelfAdjoint (Q h)
  first : (RapidModes.calculus θ (order (n+2))).c 0 Q =
    Symbol.principal G.g (lattice (n+2))
  germ : ∀ i, ∀ x ∈ G.charts.region i,
    RapidModes.SeqAgreeAt i () x (fun k => (RapidModes.calculus θ (order (n+2))).c k Q)
      ((p (B.κ i)).val (lift (f (B.κ i))))

namespace RapidCharts
variable {G p} (T : RapidCharts G p)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : V.Projects O f)
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0)

theorem frequency_compact (G : B.Geometry) (i : Fin B.m) :
    HasCompactSupport (G.charts.ω i) := by
  have he : G.charts.ω i = frequencies G.g i := by
    funext x
    exact ext_inner_left ℝ fun k => (G.gradient i x k).trans (frequencies_inner G.g i x k).symm
  rw [he]
  exact ((G.compact i).fderiv ℝ).comp_left
    (g := (InnerProductSpace.toDual ℝ _).symm) (map_zero _)

def weyl : WeylRules (RapidModes.calculus (L := lattice (n+2)) T.θ (order (n+2))) G.g G.charts.ω :=
  RapidModes.rules T.θ _ G.smooth (FourierCharts.frequency_smooth G) (frequency_compact G) G.gradient

def model : Model (G.model hf hp hne T.θ) (Toroidal.F (Fin B.m) (lattice (n+2))) :=
  RapidModes.model (G.model hf hp hne T.θ)
    (RapidModes.calculus (L := lattice (n+2)) T.θ (order (n+2)))
    (fun _ hx => RapidModes.certificate (L := lattice (n+2)) (θ := T.θ) (K := order (n+2)) hx)
    T.weyl T.Q T.op T.sa T.first

theorem local_rule (q : ℚ) (hq : (0:ℝ) < q) (h : ℝ) (i : Fin B.m)
    (x : Space (n+2)) (hx : x ∈ G.charts.region i) :
    ((T.model hf hp hne).effective hq).H h i x =
      (RapidModes.rule (p (B.κ i)) q).symbol (f (B.κ i)) h (coord _ x) := by
  exact (p (B.κ i)).energy_steps (B := lift (f (B.κ i))) (j := i) (j' := ()) (x := x)
    T.weyl rfl G.gradient (coord _) T.op T.sa T.first
    (G.germ i x hx) (T.germ i x hx) hq (by omega : 0 < (n+2)+2)
    (order (n+2)-1) (by unfold order;omega) (f := f (B.κ i)) (by rfl) h

def realize {S : ℝ → SpectralBand} (hm : 0 < B.m)
    (he : Egorov (T.model hf hp hne) S) :
    Realization G hf hp hne (fun q j => RapidModes.rule (p j) q) S where
  θ := T.θ
  F := Toroidal.F (Fin B.m) (lattice (n+2))
  nontrivial := FourierCharts.nontrivial_space hm
  M := T.model hf hp hne
  egorov := he
  local_rule q hq := Eventually.of_forall fun h => T.local_rule hf hp hne q hq h

end RapidCharts
end BerryTabor.Selection
