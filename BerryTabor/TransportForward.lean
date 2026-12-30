module

public import BerryTabor.TransportLaw
public import BerryTabor.TransportAction
public import BerryTabor.TransportCalculus
public import BerryTabor.FrameBridgeForward

@[expose] public section


/-!
# From a finite list of physical packets and symbol tests to the spectral law

All operators in the three tests are constructed from the same atoms.
There is no input quantizer, frame, pairwise separation estimate, Weyl
count, Gram inverse, physical spectral comparison, or Poisson assumption.
The three stationary expansions and their symbol identities are required.
-/
noncomputable section
namespace BerryTabor
open Set Filter Topology MeasureTheory IntegralActions Toroidal
open Canonical.Transport
open RapidModes (Patch)

namespace Polar
open Angular Symbol

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : OpenPrescription O r} {p : OpenPrescription O k}
    {tube : Set (Space d) → Set X}

structure ForwardPatch (B : Canonical.Cross.Partition m J d X)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (S : Set (Space d)) (H : Space d → ℝ)
    {O : Set (Space d)} (g : OpenPrescription O r) (p : OpenPrescription O k)
    (tube : Set (Space d) → Set X) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  count : ℕ
  atoms : Fin count → Atom B P D tube
  a : Amplitudes d
  c : Amplitudes d
  s : Amplitudes d
  ra : ∀ i < forwardOrder d, Regular (a i)
  rc : ∀ i < forwardOrder d, Regular (c i)
  rs : ∀ i < forwardOrder d, Regular (s i)
  gram : Matrices (forwardOrder d) θ
    (pair (∑ i, (atoms i).first θ) (∑ i, (atoms i).first θ)) a
  energy : Matrices (forwardOrder d) θ
    (pair (∑ i, (atoms i).first θ) (∑ i, (atoms i).second θ)) c
  square : Matrices (forwardOrder d) θ
    (pair (∑ i, (atoms i).second θ) (∑ i, (atoms i).second θ)) s
  unit : ∀ x ∈ D, a 0 x = 1
  first_germ : ∀ x ∈ S, ∀ i < order d, a i =ᶠ[𝓝 x] rawAmplitude g H 1 i
  second_germ : ∀ x ∈ S, ∀ i < order d, c i =ᶠ[𝓝 x] rawAmplitude p H H i
  identity : CompatibleForward D a c s

def ForwardPatch.diagonal (F : ForwardPatch B P S H g p tube)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed) : DiagonalChart P S H g p :=
  DiagonalChart.of_forward F.opened F.collar F.inside
    (Graph.sum fun i => (F.atoms i).graph F.θ hs) F.ra F.rc F.rs
    F.gram F.energy F.square F.unit F.first_germ F.second_germ F.identity

end Polar
namespace Foliation

variable {b n : ℕ} {ι : Type*} [Nonempty ι] {X M : Type}
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [MeasurableSpace M] {m : Measure M}
    (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure ForwardData (u : A.atlas.fixed) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (a c : ℝ) where
  size : ℕ
  base : Canonical.Cross.Partition m (Fin size) (n+2) X
  atlas : ∀ e : Patch (A.chartDomain u a c), Polar.ForwardPatch base P e.K
    (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart) (A.fullTube e.chart)

def forwardTransport {u : A.atlas.fixed} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {a c : ℝ}
    (F : A.ForwardData g p u P a c) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed) :
    A.TransportData g p u P a c where
  size := F.size
  base := F.base
  chart e := (F.atlas e).diagonal hs
  source e S hS hc := Atom.assembly (F.atlas e).atoms (F.atlas e).θ _ S hS hc

end Foliation
end BerryTabor
end

noncomputable section
namespace BerryTabor.Liouville

open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Toroidal Toroidal.FourierLocal
open scoped ContDiff ENNReal

variable {b n : ℕ} {ι : Type*} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    (A : Liouville μ W ι b (n+2)) [IsLocallyFiniteMeasure μ]
    {r k : ι × X → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    {M : Type} [TopologicalSpace M] [ChartedSpace (Model (n+2)) M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,Model (n+2)) ∞ M] (m : Measure M) [IsFiniteMeasure m] (π : X → M)

theorem forward_perturbations (ha : A.Affine)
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
              Nonempty (A.foliation.ForwardData g p u P a c)) →
            Prediction μ W (f.val + v.val.val) P (n+2) := by
  obtain ⟨Q,K,hK,hs,hm,hh⟩ := A.transport_perturbations g p m π ha hW U hU
  refine ⟨Q,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f hf] with v hv
  refine ⟨hv.1,hv.2.1,fun P hp hc ht => hv.2.2 P hp hc.closed ?_⟩
  intro a c V hw
  exact ⟨A.foliation.forwardTransport g p (ht a c V hw).some (hp.mono fun _ h => h.isClosed)⟩

end BerryTabor.Liouville
