module

public import BerryTabor.ReadingLinkTest
public import BerryTabor.TransportPrediction
public import BerryTabor.TransportReadout

@[expose] public section


/-!
# Physical packet form of the remaining hypotheses

Only the energy columns are approximated. The source atoms determine the
Gram columns exactly. The three forward matrix symbols are constructed.
There is one signed integral check at each retained order.
-/
noncomputable section
namespace BerryTabor.Polar
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : OpenPrescription O r} {p : OpenPrescription O k}
    {tube : Set (Space d) → Set X}

structure PhysicalPatch (B : Canonical.Cross.Partition m J d X)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (S : Set (Space d))
    (O : Set (Space d))
    (tube : Set (Space d) → Set X) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  count : ℕ
  atoms : Fin count → Atom B P D tube
  image : Readout B θ (∑ i, (atoms i).second θ) (forwardOrder d)
  aa : (Readout.atoms B atoms θ (forwardOrder d)).Recharted (Readout.atoms B atoms θ (forwardOrder d))
  al : (Readout.atoms B atoms θ (forwardOrder d)).Recharted image
  ll : image.Recharted image

namespace PhysicalPatch
variable (F : PhysicalPatch B P S O tube)

def first := Readout.atoms B F.atoms F.θ (forwardOrder d)
def gram := (F.first.rechart_test F.first F.aa (F.first.rechart_bound F.aa) (F.first.rechart_bound F.aa)).some
def energy := (F.first.rechart_test F.image F.al (F.first.rechart_bound F.aa) (F.image.rechart_bound F.ll)).some
def square := (F.image.rechart_test F.image F.ll (F.image.rechart_bound F.ll) (F.image.rechart_bound F.ll)).some

structure Checks (H : Space d → ℝ) (g : OpenPrescription O r) (p : OpenPrescription O k) : Prop where
  unit : ∀ x ∈ F.D, F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x
  first_germ : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
    F.gram.symbol i () y = modes (rawAmplitude g H 1 i) () y
  second_germ : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
    F.energy.symbol i () y = modes (rawAmplitude p H H i) () y
  mean : DiagonalTest.meanTest F.D (forwardOrder d)
    (DiagonalTest.schurJet (forwardOrder d) (order d+d)
      F.gram.symbol F.energy.symbol F.square.symbol)

def integral (hc : F.Checks H g p) : IntegralPatch B P S H g p tube :=
  ⟨F.D,F.opened,F.collar,F.inside,F.θ,F.count,F.atoms,F.gram,F.energy,F.square,
    hc.unit,hc.first_germ,hc.second_germ,hc.mean⟩

end PhysicalPatch
end BerryTabor.Polar

namespace BerryTabor
open Set Filter Topology MeasureTheory IntegralActions Toroidal
open Canonical.Transport
open RapidModes (Patch)

namespace Foliation

variable {b n : ℕ} {ι : Type*} [Nonempty ι] {X M : Type}
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [MeasurableSpace M] {m : Measure M}
    (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure PhysicalData (u : A.atlas.fixed) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (a c : ℝ) where
  size : ℕ
  base : Canonical.Cross.Partition m (Fin size) (n+2) X
  atlas : ∀ e : Patch (A.chartDomain u a c), Polar.PhysicalPatch base P e.K
    (coord _ ⁻¹' A.O e.chart) (A.fullTube e.chart)
  checks : ∀ e, (atlas e).Checks (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)

def PhysicalData.integrate {u : A.atlas.fixed} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a c : ℝ} (F : A.PhysicalData g p u P a c) :
    A.IntegralData g p u P a c :=
  ⟨F.size,F.base,fun e => (F.atlas e).integral (F.checks e)⟩

end Foliation
end BerryTabor
namespace BerryTabor.Liouville
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Toroidal Toroidal.FourierLocal
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

variable {n : ℕ}
    [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    (A : Liouville μ W ι b (n+2)) [IsLocallyFiniteMeasure μ]
    {r k : ι × X → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    {M : Type} [TopologicalSpace M] [ChartedSpace (Model (n+2)) M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,Model (n+2)) ∞ M] (m : Measure M) [IsFiniteMeasure m] (π : X → M)

theorem physical_prediction (ha : A.LiftedChanges)
    (hW : IsCompact (closure W))
    (U : Set A.foliation.atlas.Modifications) (hU : U ∈ 𝓝 0) :
    ∃ (Q : ProbabilityMeasure A.foliation.atlas.Modifications)
      (K : Set A.foliation.atlas.Modifications), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications), v ∈ K) ∧
      ∀ f : A.foliation.atlas.Field, (∀ t, IsCompact (f.val ⁻¹' Iic t)) →
        ∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications),
          let u := A.foliation.atlas.encode (A.foliation.atlas.vary f v)
          HasCompactSupport v.val.val ∧ A.Regular (f.val + v.val.val) ∧
          ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
            (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) →
            KernelCalculus m π μ (f.val + v.val.val) P (n+2) →
            (∀ a c, PhaseWindow μ (f.val + v.val.val) a c →
              (f.val + v.val.val) ⁻¹' Icc a c ⊆ W →
              Nonempty (A.foliation.PhysicalData g p u P a c)) →
            Prediction μ W (f.val + v.val.val) P (n+2) := by
  obtain ⟨Q,K,hK,hs,hm,hh⟩ := A.integral_prediction g p m π ha hW U hU
  refine ⟨Q,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f hf] with v hv
  refine ⟨hv.1,hv.2.1,fun P hp hc ht => hv.2.2 P hp hc ?_⟩
  intro a c V hw
  exact ⟨Foliation.PhysicalData.integrate A.foliation g p (ht a c V hw).some⟩

end BerryTabor.Liouville
