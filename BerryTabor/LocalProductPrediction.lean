module

public import BerryTabor.LocalProductTest

@[expose] public section


/-!
# Scalar prediction from chartwise compact local operator products

A conditional result. The atlas and its finite symbol tests are required
for each admissible band. The two lower-symbol prescriptions are fixed
before the perturbation measure is chosen.
-/
noncomputable section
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

structure LocalProducts (u : A.atlas.fixed) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (a c : ℝ) where
  size : ℕ
  base : Canonical.Cross.Partition m (Fin size) (n+2) X
  atlas : ∀ e : Patch (A.chartDomain u a c), Polar.ProductPatch base P e.K
    (coord _ ⁻¹' A.O e.chart) (A.fullTube e.chart)
  checks : ∀ e, (atlas e).physical.Checks (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)

def LocalProducts.physical {u : A.atlas.fixed} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a c : ℝ} (F : A.LocalProducts g p u P a c) :
    A.PhysicalData g p u P a c :=
  ⟨F.size,F.base,fun e => (F.atlas e).physical,F.checks⟩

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

theorem product_prediction (ha : A.LiftedChanges)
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
              Nonempty (A.foliation.LocalProducts g p u P a c)) →
            Prediction μ W (f.val + v.val.val) P (n+2) := by
  obtain ⟨Q,K,hK,hs,hm,hh⟩ := A.physical_prediction g p m π ha hW U hU
  refine ⟨Q,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f hf] with v hv
  refine ⟨hv.1,hv.2.1,fun P hp hc ht => hv.2.2 P hp hc ?_⟩
  intro a c V hw
  exact ⟨Foliation.LocalProducts.physical A.foliation g p (ht a c V hw).some⟩

end BerryTabor.Liouville
