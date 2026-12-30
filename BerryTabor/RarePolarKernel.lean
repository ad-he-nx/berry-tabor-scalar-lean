module

public import BerryTabor.RareNonstationaryKernel
public import BerryTabor.RarePolarUpper
public import BerryTabor.StationaryRepresentation

@[expose] public section


/-!
# Scalar statistics from local graph kernels

The two compressions of an unnormalized graph are given before
stationary phase, as finite sums of oscillatory integrals with a
summably controlled remainder. The overlap of two charts is a sum
of phase differences. The only required physical-side symbolic
operation is composition at principal order on a localized graph.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor

open IntegralActions Toroidal
open RapidModes (Patch TestCut)

variable {b n d k r : ℕ} {ι : Type*} [Nonempty ι] {X Y : Type}
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace Polar
open Symbol Angular

structure Kernel (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d)) (H : Space d → ℝ)
    {O : Set (Space d)} (g : OpenPrescription O r) (p : OpenPrescription O k) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  A : Map (Angular.Physical d) Y
  L : Map (Angular.Physical d) Y
  graph : Graph P A L
  bounded : small 0 L
  gramSymbol : Amplitudes d
  energySymbol : Amplitudes d
  gramRegular : ∀ i < order d, Regular (gramSymbol i)
  energyRegular : ∀ i < order d, Regular (energySymbol i)
  gram : Stationary.Representation (order d) θ A A gramSymbol
  energy : Stationary.Representation (order d) θ A L energySymbol
  leading : ∀ x ∈ D, gramSymbol 0 x = 1
  gram_germ : ∀ x ∈ S, ∀ i < order d, gramSymbol i =ᶠ[𝓝 x] rawAmplitude g H 1 i
  energy_germ : ∀ x ∈ S, ∀ i < order d, energySymbol i =ᶠ[𝓝 x] rawAmplitude p H H i
  calculus : ∀ b : TestCut D, ∃ S ⊆ D, tsupport b.χ ⊆ S ∧
    ∃ C : GraphClass A (↥S × Angle d),
      after A (actionOperator θ b) ∈ C.ops ∧ after L (actionOperator θ b) ∈ C.ops

def Kernel.preliminary {S O : Set (Space d)} {P : ℝ → Y →ₗ.[ℂ] Y} {H : Space d → ℝ}
    {g : OpenPrescription O r} {p : OpenPrescription O k}
    (T : Kernel P S H g p) : Preliminary P S H g p where
  D := T.D
  opened := T.opened
  collar := T.collar
  inside := T.inside
  θ := T.θ
  A := T.A
  L := T.L
  graph := T.graph
  bounded := T.bounded
  gramSymbol := T.gramSymbol
  energySymbol := T.energySymbol
  gramRegular := T.gramRegular
  energyRegular := T.energyRegular
  gram := T.gram.matrices
  energy := T.energy.matrices
  leading := T.leading
  gram_germ := T.gram_germ
  energy_germ := T.energy_germ
  calculus := T.calculus

end Polar

namespace Foliation

variable (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure Kernels (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) where
  chart : ∀ e : Patch (A.chartDomain u a c), Polar.Kernel P e.K
    (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)
  interaction : ∀ e f : Patch (A.chartDomain u a c), e.chart ≠ f.chart →
    ∀ S ⊆ (chart e).D, IsCompact S → ∀ R ⊆ (chart f).D, IsCompact R →
      Disjoint (A.fullTube e.chart S) (A.fullTube f.chart R) →
      Nonstationary.Overlap (chart e).θ (chart f).θ (chart e).A (chart f).A S R
        (A.fullTube e.chart S) (A.fullTube f.chart R)

def canonicalOfKernels {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} {a c : ℝ}
    (M : A.Kernels g p u P a c) : A.Canonical g p u P a c where
  chart e := (M.chart e).preliminary
  separate e f h S hs hc R hr hr' hd := (M.interaction e f h S hs hc R hr hr' hd).separated hd

structure KernelInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c),
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → V.band.ν ≪ volume →
      UpperWeyl (n+2) (bands P a c) V.band.mass
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.Kernels g p u P a c)

theorem kernel_poisson (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.KernelInputs g p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.canonical_poisson g p Y
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro P hP
  exact (hp u hu).2 P ⟨hP.graph,hP.count,
    fun a c V hw => ⟨A.canonicalOfKernels g p (hP.charts a c V hw).some⟩⟩

end Foliation
end BerryTabor
