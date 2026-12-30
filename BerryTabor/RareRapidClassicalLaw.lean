module

public import BerryTabor.RareRapidPhysicalMaps
public import BerryTabor.RareRapidFoliation
public import BerryTabor.FoliationLaw

@[expose] public section


/-!
# Scalar theorem with classical chart data on the original phase space

Each original action chart has a real smooth angular prescription.
The local comparison tests only fixed classical cutoffs on Haar L²
of a single angle torus. It is independent of the countable atlas
refinement, selected regular cells, conjugations, resonance tests and
spectral labels. Different original charts are compared in pairs only
when their cutoff supports in phase space are disjoint.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Foliation

open IntegralActions (Space coord)
open Toroidal

variable {b n d : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

section

variable (A : Foliation μ W ι b d) (u : A.atlas.fixed)

theorem chartAction_smooth (j : ι) :
    ContDiffOn ℝ ∞ (A.chartAction u j) (A.O j) := by
  have he : A.chartAction u j = (u.val (A.index j)).val ∘ A.anchor j :=
    funext fun _ => A.atlas.energy_chart u (A.index j) _
  rw [he]
  exact (u.val _).smooth.comp_contDiffOn (A.smooth j)

theorem chart_collar (j : ι) {S : Set (Space d)} (hc : IsCompact S)
    (hs : S ⊆ coord d ⁻¹' A.O j) :
    Nonempty (Angular.Collar S (A.chartAction u j ∘ coord d)) :=
  Angular.Collar.exists_on hc ((A.opened j).preimage (coord d).continuous) hs
    ((A.chartAction_smooth u j).comp (coord d).contDiff.contDiffOn (fun _ hx => hx))

end

variable (A : Foliation μ W ι b (n+2)) {k : ι → ℕ}
    (p : ∀ j, Angular.Prescription (n+2) (k j))

def ClassicalTransports (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) :=
  Angular.Transports P
    (fun j => coord _ ⁻¹' (A.O j ∩ A.chartAction u j ⁻¹' Ioo a c))
    (fun j => A.chartAction u j ∘ coord _) p A.fullTube

structure ClassicalInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : PhaseTrace μ (A.atlas.energy u) (n+2) P ∨
    ∀ a c, PhaseWindow μ (A.atlas.energy u) a c → A.atlas.energy u ⁻¹' Icc a c ⊆ W →
      Resolution μ (A.atlas.energy u) a c (n+2) P
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.ClassicalTransports p u P a c)

theorem ClassicalInputs.inputs {A : Foliation μ W ι b (n+2)}
    {p : ∀ j, Angular.Prescription (n+2) (k j)}
    {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} (h : A.ClassicalInputs p u P) :
    A.Inputs (fun j => (p j).recipe) u P := by
  refine ⟨h.graph,h.count,?_⟩
  intro a c V hw
  exact band_microlocal (V := V.band) (p := fun j => (p j).recipe)
    ⟨Angular.Transports.chartMaps (h.charts a c V hw).some⟩

theorem classical_poisson (Y : Type) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.ClassicalInputs p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.poisson (fun j => (p j).recipe) Y
  exact ⟨D,hD,fun u hu => ⟨(hp u hu).1,fun P ht => (hp u hu).2 P ht.inputs⟩,hk⟩

end BerryTabor.Foliation
