module

public import BerryTabor.LiouvillePerturbations
public import BerryTabor.LiouvilleRight
public import BerryTabor.RarePolarRightLaw
public import BerryTabor.MatchingLocalFourierClosed

@[expose] public section


/-! # Scalar theorem from weak physical equations and phase kernels -/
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
    [IsManifold 𝓘(ℝ,Model (n+2)) ∞ M] (m : Measure M) (π : X → M)

theorem closed_poisson (ha : A.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
        (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) →
        ClosedCalculus m π μ f.val P (n+2) →
        (∀ a c, PhaseWindow μ f.val a c → f.val ⁻¹' Icc a c ⊆ W →
          Nonempty (A.foliation.RightKernels g p (A.foliation.atlas.encode f) P a c)) →
          Prediction μ W f.val P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.right_poisson g p (Lp ℂ 2 m) ha
  refine ⟨D,hD,fun f hf => ⟨(hp f hf).1,?_⟩,hk⟩
  intro hc P hs hS hq
  apply (hp f hf).2 hc
  unfold RightAnalytic
  rw [PhaseAtlas.encode_energy]
  exact ⟨(hS.configuration hs).localFourier hs,hq⟩

theorem closed_perturbations (ha : A.Affine)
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
            ClosedCalculus m π μ (f.val + v.val.val) P (n+2) →
            (∀ a c, PhaseWindow μ (f.val + v.val.val) a c →
              (f.val + v.val.val) ⁻¹' Icc a c ⊆ W →
              Nonempty (A.foliation.RightKernels g p u P a c)) →
            Prediction μ W (f.val + v.val.val) P (n+2) := by
  obtain ⟨_,_,hp,hq⟩ := A.closed_poisson g p m π ha
  obtain ⟨Q,K,hK,hs,hm,hh⟩ := hq U hU
  refine ⟨Q,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f] with v hv
  obtain ⟨hn,ht⟩ := hp _ hv
  refine ⟨A.foliation.atlas.modification_compact hW v,?_⟩
  rw [show f.val + v.val.val = (A.foliation.atlas.vary f v).val from
    (funext (A.foliation.atlas.vary_apply f v)).symm]
  exact ⟨hn,ht (A.foliation.atlas.vary_proper A.open_chart hW hf v)⟩

end BerryTabor.Liouville
