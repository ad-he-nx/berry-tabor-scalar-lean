module

public import BerryTabor.RareRapidExtension
public import BerryTabor.RareRapidAtlas
public import BerryTabor.SelectionInstance

@[expose] public section


/-!
# Constructing the local toroidal operator for any regular selection

The principal compact extensions are provided by the geometry of the
selection. Lower coefficients are localized with smooth cutoffs equal
to one near the entire retained cell, including its boundary.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor
open Symbol Toroidal
open IntegralActions (Space coord lattice)
open Rare.Box (Point partial₀)

namespace Toroidal.RapidModes

def physicalRecipe {d : ℕ} (p : ℕ → Recipe d) (j : ℕ) : Recipe d :=
  (p j).physical (order d)

end Toroidal.RapidModes

namespace Selection

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    (B : Selection V O f)
    (p : ℕ → RapidModes.Recipe (n+2))
    (hf : ∀ j, ContDiff ℝ ∞ (f j))

/-- The extension is unrestricted outside the selected boxes. -/
structure Cutoff (G : B.Geometry) where
  χ : Fin B.m → Space (n+2) → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (χ j)
  compact : ∀ j, HasCompactSupport (χ j)
  near : ∀ j x, x ∈ G.charts.region j → χ j =ᶠ[𝓝 x] 1

theorem cutoff (G : B.Geometry) : Nonempty (B.Cutoff G) := by
  choose χ hs hc he using fun j => Probe.Jets.cutoff
    (S := B.cell j) (f := fun _ => 1) isCompact_Icc contDiff_const
  refine ⟨fun j => χ j ∘ coord _,fun j => (hs j).comp (coord _).contDiff,
    fun j => (hc j).comp_homeomorph (coord _).toHomeomorph,?_⟩
  intro j x hx
  rw [G.region] at hx
  exact (he j _ hx).comp_tendsto (coord _).continuous.continuousAt

variable {B} {G : B.Geometry}

namespace Cutoff

variable (C : B.Cutoff G)

def extension : RapidModes.Extension (fun j => p (B.κ j)) (order (n+2))
    (fun j => f (B.κ j) ∘ coord _) G.g where
  positive := by unfold order; omega
  smooth j := (hf _).comp (coord _).contDiff
  smooth_principal := G.smooth
  compact_principal := G.compact
  χ := C.χ
  smooth_cut := C.smooth
  compact_cut := C.compact

def charts (θ : ℝ → Fin B.m → Space (n+2)) :
    RapidCharts G (RapidModes.physicalRecipe p) where
  θ := θ
  Q := expand θ (order (n+2)) (C.extension p hf).terms
  op := ⟨_,(C.extension p hf).represents θ⟩
  sa := (C.extension p hf).selfAdjoint θ
  first := (congrFun ((C.extension p hf).represents θ).coeff_eq 0).trans (C.extension p hf).first
  germ := by
    intro i x hx
    let D := C.extension p hf
    have hh := D.germ i (G.germ i x hx) (C.near i x hx)
    intro k
    exact (congrArg (fun a => RapidModes.AgreeAt i () x a
      ((RapidModes.physicalRecipe p (B.κ i)).val (lift (f (B.κ i))) k))
      (congrFun (D.represents θ).coeff_eq k)).mpr (hh k)

end Cutoff

/-- All data for the local expansion except for the lattice shifts are
fixed by the finite selection, the input recipes and the principal functions. -/
def compactCharts (B : Selection V O f) (p : ℕ → RapidModes.Recipe (n+2))
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (θ : ℝ → Fin B.m → Space (n+2)) :
    RapidCharts (B.geometry hf).some (RapidModes.physicalRecipe p) :=
  (B.cutoff (B.geometry hf).some).some.charts p hf θ

end Selection
end BerryTabor
