module

public import BerryTabor.MatchingLocalFourierClassical
public import BerryTabor.LiouvilleLaw

@[expose] public section


/-!
# Scalar Liouville theorem with a local configuration calculus

The input on the configuration side is a single fixed finite system
of coordinate charts, local Fourier matrices, and h-order errors.
The action side uses the physical quantizations on the original patches.
-/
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
    {k : ι × X → ℕ}
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    {M : Type} [MeasurableSpace M] {m : Measure M}
    {J : Type} [Fintype J] {C : BasePartition m J (n+2)} {π : X → M}

theorem poisson_local_fourier (ha : A.Affine) (B : Toroidal.Atlas C π μ) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
        (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) →
        ClassicalSystem B f.val P →
        (∀ a c, PhaseWindow μ f.val a c → f.val ⁻¹' Icc a c ⊆ W →
          Nonempty (A.foliation.OpenQuantization p (A.foliation.atlas.encode f) P a c)) →
          Prediction μ W f.val P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.poisson p (Lp ℂ 2 m) ha
  refine ⟨D,hD,fun f hf => ⟨(hp f hf).1,?_⟩,hk⟩
  intro hc P hs hS hq
  apply (hp f hf).2 hc
  apply LocalFourier.upperInputs
  · rw [PhaseAtlas.encode_energy]
    exact hS.localFourier hs
  · rwa [PhaseAtlas.encode_energy]
  · rwa [PhaseAtlas.encode_energy]

end BerryTabor.Liouville
