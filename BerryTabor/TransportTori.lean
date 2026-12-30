module

public import BerryTabor.TorusTransition
public import BerryTabor.TransportForward

@[expose] public section


/-! # The scalar implication for lifted changes of action-angle coordinates -/
noncomputable section
namespace BerryTabor.Liouville
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Toroidal Toroidal.FourierLocal
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

/-- Local action functions with lifts of the changes of angular chart.
    The winding matrices are not given and need not agree across components. -/
def LiftedChanges (A : Liouville μ W ι b d) : Prop :=
  ∀ j k (x : X), x ∈ A.U j → x ∈ A.U k →
    ∃ f : Space d → Space d, Nonempty (TorusTransition.Lift ((coord d).symm (A.π j x)) f) ∧
      ∀ᶠ y in 𝓝 x, A.π k y = coord d (f ((coord d).symm (A.π j y)))

theorem LiftedChanges.affine {A : Liouville μ W ι b d} (h : A.LiftedChanges) : A.Affine := by
  intro j k x hj hk
  obtain ⟨f,⟨F⟩,hf⟩ := h j k x hj hk
  obtain ⟨L,v,hv⟩ := F.affine
  let e := coord d
  have hc : ContinuousAt (fun y => e.symm (A.π j y)) x :=
    e.symm.continuous.continuousAt.comp (A.submersion j x hj).contMDiffAt.continuousAt
  refine ⟨(e.symm.trans L).trans e,e v,?_⟩
  filter_upwards [hf,hc.eventually hv] with y hy he
  rw [hy,he,map_add]
  rfl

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

theorem packet_prediction (ha : A.LiftedChanges)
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
  exact A.forward_perturbations g p m π ha.affine hW U hU

end BerryTabor.Liouville
