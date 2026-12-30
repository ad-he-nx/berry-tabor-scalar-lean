module

public import BerryTabor.RareRapidMerge
public import BerryTabor.RareRapidSplit

@[expose] public section


/-!
# Physical comparison from individual action-angle charts

Each intertwiner acts on a single torus. The Fourier series, shifted
lattice and action cutoff appearing in the input are also on that torus.
The maps for distinct cells only interact through the pairwise Gram
bound on their cutoff images.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor

open Symbol Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace Toroidal.RapidModes

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    {θ : ℝ → J → E} {χ : J → E → ℝ} {K d : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y}

def localQ (θ : ℝ → J → E) (K : ℕ) (p : ℕ → Modes J E L) (j : J) :
    Family (Op Unit L) :=
  expand (soloθ j θ) K (fun i => solo j (p i))

def localA (θ : ℝ → J → E) (K : ℕ) (χ : J → E → ℝ) (j : J) :
    Family (Op Unit L) :=
  actionCut (soloθ j θ) K (fun _ => χ j)

theorem operators_of_local {p : ℕ → Modes J E L} (hp : ∀ i, RapidModes (p i))
    (hs : ∀ j, ContDiff ℝ ∞ (χ j)) (hc : ∀ j, HasCompactSupport (χ j))
    (ht : LocalOperators d P (localQ θ K p) (localA θ K χ)) :
    OperatorEstimate d P (expand θ K p) (actionCut θ K χ) :=
  ht.merge piece piece_bound sum_inner_piece
    (fun j => piece_expand j θ hp K) (fun j => piece_cut j θ hs hc K)

end Toroidal.RapidModes

namespace ActionAtlas

open Probe Selection Toroidal.RapidModes
open IntegralActions (Space)

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (P : ℝ → Y →ₗ.[ℂ] Y)

def CellComparison : Prop :=
  ∀ (B : Selection V A.O (A.action u)), 0 < B.m →
    ∃ (θ : ℝ → Fin B.m → Space (n+2)) (T : B.Cutoff (B.geometry (A.smooth u)).some),
      let C := (B.cutoff (B.geometry (A.smooth u)).some).some
      LocalOperators (n+2) P
        (localQ θ (order (n+2)) (C.extension p (A.smooth u)).terms)
        (localA θ (order (n+2)) T.χ)

variable {A p u V P}

theorem CellComparison.operators (ht : A.CellComparison p u V P) :
    A.OperatorComparison p u V P := by
  intro B hm
  obtain ⟨θ,T,h⟩ := ht B hm
  let C := (B.cutoff (B.geometry (A.smooth u)).some).some
  exact ⟨θ,T,operators_of_local (C.extension p (A.smooth u)).rapid T.smooth T.compact h⟩

end ActionAtlas
end BerryTabor
