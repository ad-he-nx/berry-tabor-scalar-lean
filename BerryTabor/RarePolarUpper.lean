module

public import BerryTabor.RarePolarAnchor
public import BerryTabor.RarePolarPhysical
public import BerryTabor.RarePolarDisjoint

@[expose] public section


/-!
# Scalar prediction from a principal graph calculus

All chart data use unnormalized operators out of the flat-angle L²
space. Local assumptions concern the first-order composition of principal
graph symbols, the two scalar matrix expansions and disjointness of
individual graph images. In particular there is no assumption involving
the normalized symbol or the image of a normalized quasimode.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Foliation
open IntegralActions Toroidal
open RapidModes (Patch)

variable {b d n : ℕ} {ι : Type*} [Nonempty ι] {X Y : Type}
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

section

variable (A : Foliation μ W ι b d) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

def chartDomain (u : A.atlas.fixed) (a c : ℝ) (j : ι) :=
  coord d ⁻¹' (A.O j ∩ A.chartAction u j ⁻¹' Ioo a c)

structure Canonical (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) where
  chart : ∀ e : Patch (A.chartDomain u a c), Polar.Preliminary P e.K
    (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)
  separate : ∀ e f : Patch (A.chartDomain u a c), e.chart ≠ f.chart →
    ∀ S ⊆ (chart e).D, IsCompact S → ∀ R ⊆ (chart f).D, IsCompact R →
      Disjoint (A.fullTube e.chart S) (A.fullTube f.chart R) →
      Polar.Separated (chart e).θ (chart f).θ (chart e).A (chart f).A S R

end

variable (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

def polarCharts {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} {a c : ℝ}
    (M : A.Canonical g p u P a c) : A.PolarQuantization g p u P a c where
  chart e := (M.chart e).chart
  separated e f h x y hd := by
    obtain ⟨x',y',hx,hy,hd⟩ := A.tube_enlarge x y (M.chart e).opened (M.chart f).opened
      (M.chart e).inside (M.chart f).inside hd
    exact ⟨x',y',hx,hy,(M.separate e f h _ x'.inside x'.compact _ y'.inside y'.compact hd).overlap x' y'⟩

structure CanonicalInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c),
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → V.band.ν ≪ volume →
      UpperWeyl (n+2) (bands P a c) V.band.mass
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.Canonical g p u P a c)

theorem canonical_poisson (Y : Type) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.CanonicalInputs g p u P →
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
    ht.count a c V hw ha
  have hm := A.polar_microlocal g p (V := V.band)
    (ht.graph.mono fun _ h => h.selfAdjoint) ⟨A.polarCharts g p (ht.charts a c V hw).some⟩
  have h := G.upper_conclusion r u V.band (bands P a c) (hp u hu).1
    (hp u hu).2 hj hb hcount (hm.operators.localComparison hd)
  exact ⟨ha,fun Z hz => V.absolute_poisson_of_multiplicity ha hb h (hd.multiplicity hz)⟩

end BerryTabor.Foliation
