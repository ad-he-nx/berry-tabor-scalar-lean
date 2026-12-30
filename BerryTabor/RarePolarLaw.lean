module

public import BerryTabor.RarePolarRecipe
public import BerryTabor.RareRapidOpenLaw

@[expose] public section


/-!
# Scalar statistics from preliminary local quantization

The unnormalized Gram and energy-compression symbols are prescribed
independently on the original open charts. The corrected recipe, cutoffs,
comparison operators and angular coefficients are constructed before
applying the local law. The local hypotheses involve no normalized
intertwiner.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Foliation

open IntegralActions (Space coord)
open Toroidal

variable {b n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

def polarRecipe (i : ℕ) : RapidModes.Recipe (n+2) :=
  Polar.recipe (A.refinedRecipe g i) (A.refinedRecipe p i)

def PolarQuantization (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) :=
  Polar.Charts P
    (fun j => coord _ ⁻¹' (A.O j ∩ A.chartAction u j ⁻¹' Ioo a c))
    (fun j => Polar.gramSeries ((g j).raw (A.chartAction u j ∘ coord _)))
    (fun j => (p j).raw (A.chartAction u j ∘ coord _)) A.fullTube

theorem polar_microlocal {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} {V : PhaseBand}
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h))
    (h : Nonempty (A.PolarQuantization g p u P V.a V.b)) :
    A.atlas.atlas.Microlocal (A.polarRecipe g p) u V P := by
  intro B _
  let D := fun j => A.O j ∩ A.chartAction u j ⁻¹' Ioo V.a V.b
  have hD (i) : interiorAction V A.base (A.atlas.atlas.action u) i ⊆ D (A.J i) := by
    intro x hx
    refine ⟨A.base_sub _ hx.1,?_⟩
    rw [mem_preimage,A.chartAction_read u i hx.1]
    exact hx.2
  obtain ⟨U,hu,hs,hsub,hsep⟩ := B.collars A.base_open (fun i => (A.atlas.atlas.smooth u i).continuous)
  have ho (i) : U i ⊆ A.base (B.κ i) := (hsub i).trans inter_subset_left
  let S (i) := coord (n+2) ⁻¹' B.cell i
  let R (i) := coord (n+2) ⁻¹' U i
  have hc (i) : IsCompact (S i) := (coord _).toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hr (i) : IsOpen (R i) := (hu i).preimage (coord _).continuous
  have hin (i) : R i ⊆ coord (n+2) ⁻¹' D (A.J (B.κ i)) :=
    preimage_mono ((hsub i).trans (hD _))
  exact RapidModes.ChartMaps.assemble (Polar.Charts.normalized h.some hp)
    (κ := A.J ∘ B.κ) hc hr (fun i => preimage_mono (hs i)) hin
    (A.distinct_actions (B := B) ho hsep) (fun i j _ => A.distinct_tubes (B := B) ho i j)
    (fun i x hx => Polar.recipe_agree
      (A.refined_agree g u (B.κ i) x (B.sub i hx).1)
      (A.refined_agree p u (B.κ i) x (B.sub i hx).1))

structure PolarInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : PhaseTrace μ (A.atlas.energy u) (n+2) P ∨
    ∀ a c, PhaseWindow μ (A.atlas.energy u) a c → A.atlas.energy u ⁻¹' Icc a c ⊆ W →
      Resolution μ (A.atlas.energy u) a c (n+2) P
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.PolarQuantization g p u P a c)

theorem polar_poisson (Y : Type) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.PolarInputs g p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  let G := A.atlas.atlas
  let r := A.polarRecipe g p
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
    ht.count.elim (fun h => h.upper hd V ha) (fun h => ((h a c V hw).localized hd).upper V)
  have hm := A.polar_microlocal g p (V := V.band)
    (ht.graph.mono fun _ h => h.selfAdjoint) (ht.charts a c V hw)
  have h := G.upper_conclusion r u V.band (bands P a c) (hp u hu).1
    (hp u hu).2 hj hb hcount (hm.operators.localComparison hd)
  exact ⟨ha,fun Z hz => V.absolute_poisson_of_multiplicity ha hb h (hd.multiplicity hz)⟩

end BerryTabor.Foliation
