module

public import BerryTabor.RarePhaseFrame
public import BerryTabor.RarePolarRightLaw

@[expose] public section


/-!
# Scalar statistics from graph phase patches

The preliminary quantizer and its image under the physical operator
are specified through their weak columns. Arbitrary smooth amplitudes
on these patches belong to the localized kernel space. No composition
or principal-symbol rule for operators is supplied.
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

structure FrameChart (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d)) (H : Space d → ℝ)
    {O : Set (Space d)} (g : OpenPrescription O r) (p : OpenPrescription O k) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  A : Map (Angular.Physical d) Y
  L : Map (Angular.Physical d) Y
  graph : Graph P A L
  square : SelfPair θ L
  gramSymbol : Amplitudes d
  energySymbol : Amplitudes d
  gramRegular : ∀ i < order d, Regular (gramSymbol i)
  energyRegular : ∀ i < order d, Regular (energySymbol i)
  gram : Stationary.Representation (order d) θ A A gramSymbol
  energy : Stationary.Representation (order d) θ A L energySymbol
  leading : ∀ x ∈ D, gramSymbol 0 x = 1
  gram_germ : ∀ x ∈ S, ∀ i < order d, gramSymbol i =ᶠ[𝓝 x] rawAmplitude g H 1 i
  energy_germ : ∀ x ∈ S, ∀ i < order d, energySymbol i =ᶠ[𝓝 x] rawAmplitude p H H i


  frame : PhaseShift.Frame D θ A L

namespace FrameChart

variable {S O : Set (Space d)} {P : ℝ → Y →ₗ.[ℂ] Y} {H : Space d → ℝ}
    {g : OpenPrescription O r} {p : OpenPrescription O k} (M : FrameChart P S H g p)

def right : RightChart P S H g p where
  D := M.D
  opened := M.opened
  collar := M.collar
  inside := M.inside
  θ := M.θ
  A := M.A
  L := M.L
  graph := M.graph
  square := M.square
  gramSymbol := M.gramSymbol
  energySymbol := M.energySymbol
  gramRegular := M.gramRegular
  energyRegular := M.energyRegular
  gram := M.gram
  energy := M.energy
  leading := M.leading
  gram_germ := M.gram_germ
  energy_germ := M.energy_germ
  kernels := M.frame.kernels M.opened (M.gram.matrices.bound M.gramRegular)

end FrameChart
end Polar

namespace Foliation

variable (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure FrameKernels (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) where
  chart : ∀ e : Patch (A.chartDomain u a c), Polar.FrameChart P e.K
    (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)
  interaction : ∀ e f : Patch (A.chartDomain u a c), e.chart ≠ f.chart →
    ∀ S ⊆ (chart e).D, IsCompact S → ∀ R ⊆ (chart f).D, IsCompact R →
      Disjoint (A.fullTube e.chart S) (A.fullTube f.chart R) →
      Nonstationary.Overlap (chart e).θ (chart f).θ (chart e).A (chart f).A S R
        (A.fullTube e.chart S) (A.fullTube f.chart R)


def FrameKernels.right {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} {a c : ℝ}
    (M : A.FrameKernels g p u P a c) : A.RightKernels g p u P a c where
  chart e := (M.chart e).right
  interaction := M.interaction

structure FrameInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c),
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → V.band.ν ≪ volume →
      UpperWeyl (n+2) (bands P a c) V.band.mass
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.FrameKernels g p u P a c)

theorem frame_poisson (Y : Type) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.FrameInputs g p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by

  obtain ⟨D,hD,hp,hk⟩ := A.right_poisson g p Y
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro P ht
  exact (hp u hu).2 P ⟨ht.graph,ht.count,fun a c V hw =>
    ⟨FrameKernels.right A g p (ht.charts a c V hw).some⟩⟩

end Foliation
end BerryTabor
