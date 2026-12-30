module

public import BerryTabor.RareRapidOffsupport
public import BerryTabor.RareRapidChange

@[expose] public section


/-!
# Microlocal input with arbitrary extensions and ordinary cutoffs

The physical comparison may use an arbitrary smooth action cutoff
equal to one near each retained cell. Its Weyl coefficients need only
agree with the prescribed local rules on a neighborhood of that cell.
There is no assumption involving the auxiliary compact extensions or
the specific plateau powers used in the proof.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor

open Symbol Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace Toroidal.RapidModes

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {d : ℕ}

structure LocalModels (d : ℕ) (S : J → Set E) (g : J → ℕ → Modes Unit E L) where
  θ : ℝ → J → E
  χ : J → E → ℝ
  q : J → ℕ → Modes Unit E L
  smooth : ∀ i, ContDiff ℝ ∞ (χ i)
  compact : ∀ i, HasCompactSupport (χ i)
  near : ∀ i x, x ∈ S i → χ i =ᶠ[𝓝 x] 1
  rapid : ∀ i k, RapidModes (q i k)
  germ : ∀ i x, x ∈ S i → ∀ k < order d, AgreeAt () () x (q i k) (g i k)

namespace LocalModels

variable {S : J → Set E} {g : J → ℕ → Modes Unit E L} (M : LocalModels d S g)

def Q (i : J) : Family (Op Unit L) :=
  expand (soloθ i M.θ) (order d) (M.q i)

def A (i : J) : Family (Op Unit L) :=
  diagonal (soloθ i M.θ) (fun _ => M.χ i)

variable [Fintype J] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem restrict {p : ℕ → Modes J E L} {P : ℝ → Y →ₗ.[ℂ] Y}
    (ht : LocalOperators d P M.Q M.A)
    (hs : ∀ j, IsCompact (S j)) (hp : ∀ k, RapidModes (p k))
    (he : ∀ i x, x ∈ S i → SeqAgreeAt i () x p (g i)) :
    ∃ χ : J → E → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i x, x ∈ S i → χ i =ᶠ[𝓝 x] 1) ∧
      LocalOperators d P (localQ M.θ (order d) p) (localA M.θ (order d) χ) := by
  have hag (i : J) (x : E) (hx : x ∈ S i) (k) (hk : k < order d) :
      AgreeAt () () x (M.q i k) (solo i (p k)) :=
    EventuallyEq.trans (M.germ i x hx k hk) (EventuallyEq.symm (he i x hx k))
  choose χ hχ hk hn hψ ha using fun i => shrink (p := M.q i)
    (q := fun k => solo i (p k)) (hs i) (M.near i) (hag i)
  refine ⟨χ,hχ,hk,hn,ht.smaller ?_ ?_ ?_⟩
  · intro i
    exact diagonal_actionCut (soloθ i M.θ) (fun _ => hχ i) (fun _ => hk i)
      (fun _ => M.smooth i) (fun _ => M.compact i) (fun _ => hψ i) (order d)
  · intro i
    exact actionCut_bound (soloθ i M.θ) (fun _ => hχ i) (fun _ => hk i) (order d)
  · intro i
    exact expand_offsupport (soloθ i M.θ) (fun _ => hχ i) (fun _ => hk i)
      (M.rapid i) (fun k => rapid_solo i (hp k)) (fun _ => ha i)

end LocalModels
end Toroidal.RapidModes

namespace Selection

open IntegralActions (Space coord)
open Rare.Box (Point)

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    (B : Selection V O f)
    (p : ℕ → RapidModes.Recipe (n+2))

abbrev PhysicalCharts := RapidModes.LocalModels (n+2)
  (fun i => coord (n+2) ⁻¹' B.cell i)
  (fun i => (RapidModes.physicalRecipe p (B.κ i)).val (lift (f (B.κ i))))

end Selection

namespace ActionAtlas

open Probe Selection

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (P : ℝ → Y →ₗ.[ℂ] Y)

def Microlocal : Prop :=
  ∀ (B : Selection V A.O (A.action u)), 0 < B.m →
    ∃ M : B.PhysicalCharts p, LocalOperators (n+2) P M.Q M.A

variable {A p u V P}

theorem Microlocal.cells (ht : A.Microlocal p u V P) :
    A.CellComparison p u V P := by
  intro B hm
  obtain ⟨M,h⟩ := ht B hm
  let G := (B.geometry (A.smooth u)).some
  let C := (B.cutoff G).some
  let D := C.extension p (A.smooth u)
  have hc : ∀ i, IsCompact (IntegralActions.coord (n+2) ⁻¹' B.cell i) :=
    fun i => G.region i ▸ G.charts.compact i
  have hg (i : Fin B.m) (x) (hx : x ∈ IntegralActions.coord (n+2) ⁻¹' B.cell i) :
      RapidModes.SeqAgreeAt i () x D.terms
        ((RapidModes.physicalRecipe p (B.κ i)).val (Toroidal.lift (A.action u (B.κ i)))) := by
    rw [← G.region] at hx
    exact D.germ i (G.germ i x hx) (C.near i x hx)
  obtain ⟨χ,hs,hk,hn,hc⟩ := M.restrict h hc D.rapid hg
  exact ⟨M.θ,⟨χ,hs,hk,fun i x hx => hn i x (G.region i ▸ hx)⟩,hc⟩

theorem Microlocal.operators (ht : A.Microlocal p u V P) :
    A.OperatorComparison p u V P := ht.cells.operators

end ActionAtlas
end BerryTabor
