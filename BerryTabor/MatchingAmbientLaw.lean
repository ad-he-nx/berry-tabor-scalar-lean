module

public import BerryTabor.MatchingAmbient
public import BerryTabor.Manifold

@[expose] public section


/-!
# Scalar theorem for actual functions and closed-window variations

Every variation is supported on the closure of the prescribed window.
Compactness of this closure implies preservation of compact sublevels.
-/

noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι T : Type*} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace PhaseAtlas

variable {O : ℕ → Set (Point d)} {P : ActionPartition μ W O}
    (A : PhaseAtlas P b)

theorem modification_compact (hW : IsCompact (closure W)) (v : A.Modifications) :
    HasCompactSupport v.val.val :=
  hW.of_isClosed_subset (isClosed_tsupport _) v.property

theorem vary_outside (f : A.Field) (v : A.Modifications) {x : X} (hx : x ∉ closure W) :
    (A.vary f v).val x = f.val x := by
  rw [A.vary_apply,show v.val.val x = 0 from by_contra fun h =>
    hx (v.property (subset_closure h)),add_zero]

theorem vary_proper (ho : ∀ i, IsOpenMap (A.chart i)) (hW : IsCompact (closure W))
    {f : A.Field} (hf : ∀ t, IsCompact (f.val ⁻¹' Iic t)) (v : A.Modifications) (t : ℝ) :
    IsCompact ((A.vary f v).val ⁻¹' Iic t) := by
  refine ((hf t).union hW).of_isClosed_subset
    (isClosed_Iic.preimage (A.field_continuous ho _)) ?_
  intro x hx
  by_cases h : x ∈ closure W
  · exact Or.inr h
  left
  rwa [mem_preimage,A.vary_outside f v h] at hx

end PhaseAtlas

namespace ActionProducts
open Toroidal

variable [BorelSpace X] [TopologicalSpace T] [MeasurableSpace T]
    [BorelSpace T] [SecondCountableTopology T] {ν : Measure T}
    [T2Space X] [CompactSpace T] [IsProbabilityMeasure ν] [Nonempty ι]
    [IsLocallyFiniteMeasure μ] {n : ℕ} (A : ActionProducts μ ν W ι b (n+2)) {k : ι → ℕ}
    (p : ∀ j, Angular.Prescription (n+2) (k j))
    (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem poisson_functions (ho : ∀ i, IsOpenMap (A.chart i)) (ha : A.foliation.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.foliation.Nondegenerate (A.foliation.atlas.encode f) ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Y →ₗ.[ℂ] Y,
        A.foliation.ClassicalInputs p (A.foliation.atlas.encode f) P →
          Prediction μ W f.val P (n+2))) := by
  have h := A.foliation.atlas.prevalent_functions (A.poisson p Y ho ha)
  simp only [energy,PhaseAtlas.encode_energy] at h
  exact h

/-- A common probability law of arbitrarily small, compactly supported smooth
perturbations works for every fixed proper background. -/
theorem poisson_perturbations (ho : ∀ i, IsOpenMap (A.chart i)) (ha : A.foliation.Affine)
    (hW : IsCompact (closure W))
    (U : Set A.foliation.atlas.Modifications) (hU : U ∈ 𝓝 0) :
    ∃ (Q : ProbabilityMeasure A.foliation.atlas.Modifications)
      (K : Set A.foliation.atlas.Modifications), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications), v ∈ K) ∧
      ∀ f : A.foliation.atlas.Field, (∀ t, IsCompact (f.val ⁻¹' Iic t)) →
        ∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications),
          let u := A.foliation.atlas.encode (A.foliation.atlas.vary f v)
          HasCompactSupport v.val.val ∧ A.foliation.Nondegenerate u ∧
          ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.foliation.ClassicalInputs p u P →
            Prediction μ W (f.val + v.val.val) P (n+2) := by
  obtain ⟨_,_,hp,hq⟩ := A.poisson_functions p Y ho ha
  obtain ⟨Q,K,hK,hs,hm,hh⟩ := hq U hU
  refine ⟨Q,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f] with v hv
  obtain ⟨hn,ht⟩ := hp _ hv
  refine ⟨A.foliation.atlas.modification_compact hW v,hn,fun P hP => ?_⟩
  have h := ht (A.foliation.atlas.vary_proper ho hW hf v) P hP
  rwa [show f.val + v.val.val = (A.foliation.atlas.vary f v).val from
    (funext (A.foliation.atlas.vary_apply f v)).symm]

end ActionProducts
end BerryTabor
