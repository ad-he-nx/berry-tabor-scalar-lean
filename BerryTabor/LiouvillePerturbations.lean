module

public import BerryTabor.LiouvilleLaw

@[expose] public section


/-! # A single transverse law for a Liouville fibration -/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Liouville
variable [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    {n : ℕ} (A : Liouville μ W ι b (n+2))
open Parametrization (family covers)

open Toroidal

variable [IsLocallyFiniteMeasure μ] {k : ι × X → ℕ}
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- A common probability law of arbitrarily small, compactly supported smooth
perturbations works for every fixed proper background. -/
theorem perturbations (ha : A.Affine)
    (hW : IsCompact (closure W))
    (U : Set A.foliation.atlas.Modifications) (hU : U ∈ 𝓝 0) :
    ∃ (Q : ProbabilityMeasure A.foliation.atlas.Modifications)
      (K : Set A.foliation.atlas.Modifications), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications), v ∈ K) ∧
      ∀ f : A.foliation.atlas.Field, (∀ t, IsCompact (f.val ⁻¹' Iic t)) →
        ∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications),
          let u := A.foliation.atlas.encode (A.foliation.atlas.vary f v)
          HasCompactSupport v.val.val ∧ A.Regular (f.val + v.val.val) ∧
          ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.foliation.UpperInputs p u P →
            Prediction μ W (f.val + v.val.val) P (n+2) := by
  obtain ⟨_,_,hp,hq⟩ := A.poisson p Y ha
  obtain ⟨Q,K,hK,hs,hm,hh⟩ := hq U hU
  refine ⟨Q,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f] with v hv
  obtain ⟨hn,ht⟩ := hp _ hv
  refine ⟨A.foliation.atlas.modification_compact hW v,?_⟩
  rw [show f.val + v.val.val = (A.foliation.atlas.vary f v).val from
    (funext (A.foliation.atlas.vary_apply f v)).symm]
  exact ⟨hn,ht (A.foliation.atlas.vary_proper A.open_chart hW hf v)⟩

end Liouville
end BerryTabor
