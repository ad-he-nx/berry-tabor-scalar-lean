module

public import BerryTabor.ConcentrationPanel

@[expose] public section


/-!
# Almost-everywhere nondegeneracy on a countable union of action charts

The same ambient variation works in every chart. No lower bound is
imposed on the gradient or on the Hessian determinant across a chart.
-/

noncomputable section

namespace BerryTabor.ActionAtlas

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point core)
open Batch (FunctionSpace)

variable {H E : Type} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [MetricSpace E] [AddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {shift : H → E → H} {d : ℕ} (A : ActionAtlas shift d)

private theorem regular_compact (hc : ∀ u, Continuous (shift u))
    (j : ℕ) {K : Set (Point d)} (hK : IsCompact K) (hk : K ⊆ A.O j) :
    Prevalent shift (fun u => ∀ᵐ x ∂volume.restrict K, Jets.Regular (A.read j u).val x) := by
  let B := A.localized j (A.opened j) (Set.Subset.refl _) hK hk
  let P (u : H) := ∀ᵐ x ∂volume.restrict K, Jets.Regular (A.read j u).val x
  have hm : MeasurableSet {u | P u} := A.obs j (Cube.measurable_regular_on K)
  refine ⟨_,hm,fun _ h => h,?_⟩
  intro U hU
  have hu : B.map ⁻¹' U ∈ 𝓝 0 := B.cont.continuousAt.preimage_mem_nhds
    (by rw [B.zero]; exact hU)
  obtain ⟨S,_,hh,hp⟩ := Cube.prevalent_regular d
  obtain ⟨Q,T,hT,hsub,hfull,hg⟩ := hp _ hu
  refine ⟨Q.map B.map,B.map '' T,hT.image B.cont,image_subset_iff.mpr hsub,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff B.cont.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ B.map '' T} from (hT.image B.cont).measurableSet)]
    exact hfull.mono fun _ hx => mem_image_of_mem B.map hx
  intro u
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff B.cont.measurable.aemeasurable
    (show MeasurableSet {v | shift u v ∈ {z | P z}} from (hc u).measurable hm)]
  filter_upwards [hg (A.read j u)] with v hv
  change ∀ᵐ x ∂volume.restrict K, Jets.Regular (A.read j (shift u (B.map v))).val x
  filter_upwards [ae_restrict_mem hK.measurableSet,ae_restrict_of_ae (hh _ hv)] with x hx hreg
  exact (Jets.regular_iff (B.germ v u x hx)).mpr hreg

variable [CompleteSpace E] [IsIsometricVAdd E E]

theorem regular_prevalent (hc : ∀ u, Continuous (shift u)) :
    Prevalent shift (fun u => ∀ j, ∀ᵐ x ∂volume.restrict (A.O j),
      Jets.Regular (A.read j u).val x) := by
  apply Prevalent.all hc A.add
  intro j
  have hσ : IsSigmaCompact (A.O j) := by
    have : LocallyCompactSpace (A.O j) :=
      (A.opened j).isOpenEmbedding_subtypeVal.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hu⟩ := hσ
  have hx (u : H) :
      (∀ᵐ x ∂volume.restrict (A.O j), Jets.Regular (A.read j u).val x) ↔
        ∀ i, ∀ᵐ x ∂volume.restrict (K i), Jets.Regular (A.read j u).val x := by
    rw [← hu,ae_restrict_iUnion_iff]
  simp_rw [hx]
  exact Prevalent.all hc A.add fun i =>
    A.regular_compact hc j (hK i) ((subset_iUnion K i).trans_eq hu)

end BerryTabor.ActionAtlas

