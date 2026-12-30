module

public import BerryTabor.RephaseOpenRange
public import BerryTabor.MatchingLocalFourierObservation

@[expose] public section


/-! # A measurable angular fundamental cell over the physical region -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Toroidal.FourierLocal
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)} (A : ActionCoordinates P D)

def liftedSet (S : Set X) : Set (E d × E d) :=
  {z | ∃ hz : z ∈ univ ×ˢ D, z.1 ∈ cell 0 ∧ A.phase (projectBase ⟨z,hz⟩) ∈ S}

theorem cell_preimage {S : Set X} {x : X} (hx : x ∈ S) (hr : x ∈ range A.phase) :
    ∃ z : Cover D, z.val ∈ A.liftedSet S ∧ A.phase (projectBase z) = x := by
  obtain ⟨u,rfl⟩ := hr
  let z : Cover D := ⟨(rep 0 u.val.1,u.val.2),mem_univ _,u.property.2⟩
  have he : projectBase z = u := Subtype.ext (Prod.ext (torus_rep _ _) rfl)
  exact ⟨z,⟨z.property,rep_mem 0 _,by rw [show (⟨z.val,z.property⟩ : Cover D) = z from rfl,he]; exact hx⟩,
    congrArg A.phase he⟩

theorem lifted_tube {K : Set (E d)} (hs : K ⊆ D) :
    A.liftedSet (A.tube K) = cell 0 ×ˢ K := by
  ext z
  constructor
  · rintro ⟨hz,hc,u,hu,he⟩
    rw [A.injective he] at hu
    exact ⟨hc,hu⟩
  rintro ⟨hc,hu⟩
  exact ⟨⟨mem_univ _,hs hu⟩,hc,_,hu,rfl⟩

theorem lifted_union (S T : Set X) : A.liftedSet (S ∪ T) = A.liftedSet S ∪ A.liftedSet T := by
  ext z
  simp only [liftedSet,mem_ofPred_eq,mem_union]
  constructor
  · rintro ⟨h,hc,hs|ht⟩
    · exact .inl ⟨h,hc,hs⟩
    · exact .inr ⟨h,hc,ht⟩
  rintro (⟨h,hc,hs⟩|⟨h,hc,ht⟩)
  · exact ⟨h,hc,.inl hs⟩
  · exact ⟨h,hc,.inr ht⟩

theorem lifted_disjoint {S T : Set X} (h : Disjoint S T) :
    Disjoint (A.liftedSet S) (A.liftedSet T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,_,hs⟩ ⟨_,_,ht⟩
  exact Set.disjoint_left.mp h hs ht

theorem lifted_measurable [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] [BorelSpace X] (h : P.Smooth b) {S : Set X} (hm : MeasurableSet S) :
    MeasurableSet (A.liftedSet S) := by
  let U := (fun z : Cover D => z.val.1) ⁻¹' cell 0 ∩ (A.phase ∘ projectBase) ⁻¹' S
  have hu : MeasurableSet U := ((cell_measurable _).preimage
    continuous_subtype_val.fst.measurable).inter
      (hm.preimage ((A.phase_continuous h).comp projectBase_continuous).measurable)
  have he : A.liftedSet S = (Subtype.val : Cover D → _) '' U := by
    ext z
    constructor
    · rintro ⟨hz,hc,hs⟩
      exact ⟨⟨z,hz⟩,⟨hc,hs⟩,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy.1,hy.2⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe (isOpen_univ.prod A.opened).measurableSet).measurableSet_image' hu

end BerryTabor.Canonical.Unity.ActionCoordinates
