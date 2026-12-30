module

public import BerryTabor.FoliationAtlas
public import BerryTabor.PhaseTrace
public import BerryTabor.AllOrigins
public import BerryTabor.RareRapidMicrolocal

@[expose] public section


/-! # The general scalar theorem conditional on analytic inputs -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {H : X → ℝ} {a c : ℝ} {Q : ℝ → Y →ₗ.[ℂ] Y}

namespace Foliation

variable {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b (n+2))
    (p : ι → RapidModes.Recipe (n+2))


/-- Use compact graph embedding, a smooth trace identity or a tight packet
transform, and local comparisons with fixed classical symbol rules.
The analytic inputs concern only the original operator. -/
structure Inputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : PhaseTrace μ (A.atlas.energy u) (n+2) P ∨
    ∀ a c, PhaseWindow μ (A.atlas.energy u) a c → A.atlas.energy u ⁻¹' Icc a c ⊆ W →
      Resolution μ (A.atlas.energy u) a c (n+2) P
  local_models : ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c),
    A.atlas.energy u ⁻¹' Icc a c ⊆ W →
      A.atlas.atlas.Microlocal (p ∘ A.J) u V.band P


def Law (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) :=
  ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c), A.atlas.energy u ⁻¹' Icc a c ⊆ W →
    ∃ hν : V.band.ν ≪ volume, ∀ Z : ℝ → Spectrum,
      (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) →
      Tendsto (fun h => V.absoluteLaw hν (Z h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem poisson (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.Inputs p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  let G := A.atlas.atlas
  obtain ⟨D,hD,hp,hk⟩ := G.prepared A.atlas.shift_continuous
    (fun q j => RapidModes.rule (RapidModes.physicalRecipe (p ∘ A.J) j) q)
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩

  intro P ht
  have hd := DiscreteFamily.of_graph ht.graph
  suffices hh : A.Law u P from
    ⟨fun a c => ⟨_,hd.read a c⟩,hh,all_origins (by omega) hh⟩
  intro a c V hw
  have hj := V.projects A.partition hw (fun i => (G.smooth u i).continuous.measurable)
    (A.atlas.energy_action u)
  have ha := hj.ac (G.smooth u) (G.nonzero u (hp u hu).1)
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, (bands P a c h).J = Icc a c :=
    .of_forall fun _ => physicalBand_interval _ _ _
  have hcount : UpperWeyl (n+2) (bands P a c) V.band.mass :=
    ht.count.elim (fun h => h.upper hd V ha) (fun h => ((h a c V hw).localized hd).upper V)
  have hm := (ht.local_models a c V hw).operators.localComparison hd
  have h := G.upper_conclusion (p ∘ A.J) u V.band (bands P a c) (hp u hu).1
    (hp u hu).2 hj hb hcount hm
  exact ⟨ha,fun Z hz => V.absolute_poisson_of_multiplicity ha hb h (hd.multiplicity hz)⟩

end Foliation
end BerryTabor
