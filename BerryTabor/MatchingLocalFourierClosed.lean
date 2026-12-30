module

public import BerryTabor.MatchingLocalFourierConfiguration
public import BerryTabor.MatchingLocalFourierKernel

@[expose] public section


/-!
# Physical closed-manifold Poisson theorem

In local coordinates the self-adjoint operator is prescribed on smooth
cutoffs times characters by the ordinary left Fourier formula with a
smooth principal symbol and an h-order remainder of one lower order.
The projected phase measure is normalized by the canonical cotangent
change-of-variables identity. No spectral count or a priori graph
regularity is part of the assumptions.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}

variable {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

def ClosedCalculus (m : Measure M) (π : X → M) (μ : Measure X) (H : X → ℝ)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (d : ℕ) [ChartedSpace (Model d) M] : Prop :=
  Measurable π ∧ ∀ x, ∃ A : Coordinate m π μ d, x ∈ A.image ∧ Nonempty (A.ClassicalChart H P)

theorem ClosedCalculus.configuration (h : ClosedCalculus m π μ H P d)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : Configuration m π μ H P d := by
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨A,hA,⟨S⟩⟩ := h.2 x
  exact ⟨A,hA,S.weak hs⟩

end BerryTabor.Toroidal.FourierLocal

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
    {k : ι × X → ℕ}
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    {M : Type} [TopologicalSpace M] [ChartedSpace (Model (n+2)) M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,Model (n+2)) ∞ M] (m : Measure M) (π : X → M)

theorem poisson_closed (ha : A.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
        (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) →
        ClosedCalculus m π μ f.val P (n+2) →
        (∀ a c, PhaseWindow μ f.val a c → f.val ⁻¹' Icc a c ⊆ W →
          Nonempty (A.foliation.OpenQuantization p (A.foliation.atlas.encode f) P a c)) →
          Prediction μ W f.val P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.poisson_configuration p m π ha
  exact ⟨D,hD,fun f hf => ⟨(hp f hf).1,fun hc P hs hS =>
    (hp f hf).2 hc P hs (hS.configuration hs)⟩,hk⟩

end BerryTabor.Liouville
