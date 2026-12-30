module

public import BerryTabor.RareRapidOpenLaw

@[expose] public section


/-! # Reduction using a one-sided count only on absolutely continuous bands -/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Foliation

open IntegralActions (Space coord)
open Toroidal

variable {b n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : Foliation μ W ι b (n+2)) {k : ι → ℕ}
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure UpperInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c),
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → V.band.ν ≪ volume →
      UpperWeyl (n+2) (bands P a c) V.band.mass
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.OpenQuantization p u P a c)

theorem upper_poisson (Y : Type) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.UpperInputs p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  let G := A.atlas.atlas
  let r := A.refinedRecipe p
  obtain ⟨D,hD,hp,hk⟩ := G.prepared A.atlas.shift_continuous
    (fun q j => RapidModes.rule (RapidModes.physicalRecipe r j) q)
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
    ht.count a c V hw ha
  have hm := A.open_microlocal p (V := V.band) (ht.charts a c V hw)
  have h := G.upper_conclusion r u V.band (bands P a c) (hp u hu).1
    (hp u hu).2 hj hb hcount (hm.operators.localComparison hd)
  exact ⟨ha,fun Z hz => V.absolute_poisson_of_multiplicity ha hb h (hd.multiplicity hz)⟩

end BerryTabor.Foliation
