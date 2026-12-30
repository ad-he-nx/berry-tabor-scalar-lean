module

public import BerryTabor.ConcentrationLine
public import BerryTabor.Multiply
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section


/-!
# Transverse measures restricted to an open action region

Multiplication by a single smooth cutoff transfers each Borel condition
that only uses a compact subset of the domain. Countable intersections
then share a common probe supported in the closure of the domain.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Probe.Jets Filter MeasureTheory Set Topology
open Rare.Box (Point)

variable {d : ℕ} {W K : Set (Point d)} {P Q : Variation (Point d) → Prop}

theorem localize_germ (hW : IsOpen W) (hK : IsClosed K) (hk : K ⊆ W)
    (hp : Prevalent translate P) (hm : MeasurableSet {H | Q H})
    (hl : ∀ H G : Variation (Point d), P H → (∀ x ∈ K, H.val =ᶠ[𝓝 x] G.val) → Q G) :
    Transverse W Q := by
  obtain ⟨V,hV,hv,hv'⟩ := normal_exists_closure_subset hK hW hk
  obtain ⟨f,hf,_,h₀,h₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    hW.isClosed_compl isClosed_closure (Set.disjoint_left.mpr fun _ hx hy => hx (hv' hy))
  let g : Variation (Point d) := ⟨f,hf⟩
  have hc := mul_continuous g
  have hz : mul g 0 = 0 := variation_eq (funext fun x => mul_zero _)
  obtain ⟨A,hA,hp,hq⟩ := hp
  refine ⟨hm,fun U hU => ?_⟩
  have he : mul g ⁻¹' U ∈ 𝓝 0 := hc.continuousAt.preimage_mem_nhds (hz.symm ▸ hU)
  obtain ⟨ν,S,hS,hs,ha,ht⟩ := hq _ he
  refine ⟨ν.map (mul g),mul g '' S,hS.image hc,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨hs hv,fun x hx => ?_⟩
    change f x * v.val x = 0
    rw [(h₀ x).mp hx,zero_mul]
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hc.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ mul g '' S} from (hS.image hc).measurableSet)]
    exact ha.mono fun _ hv => mem_image_of_mem _ hv
  intro H
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hc.measurable.aemeasurable
    (show MeasurableSet {v | Q (translate H v)} from (translate_continuous H).measurable hm)]
  filter_upwards [ht H] with v hv'
  refine hl _ _ (hp _ hv') fun x hx => ?_
  filter_upwards [hV.mem_nhds (hv hx)] with y hy
  change H.val y + v.val y = H.val y + f y * v.val y
  rw [(h₁ y).mp (subset_closure hy),one_mul]

theorem localize (hW : IsOpen W) (hK : IsCompact K) (hk : K ⊆ W)
    (hp : Prevalent translate P) (hm : MeasurableSet {H | Q H})
    (hl : ∀ H G : Variation (Point d), P H → EqOn H.val G.val K → Q G) :
    Transverse W Q :=
  localize_germ hW hK.isClosed hk hp hm fun H G h he =>
    hl H G h fun _ hx => (he _ hx).eq_of_nhds

theorem measurable_regular_on (K : Set (Point d)) :
    MeasurableSet {H : Variation (Point d) | ∀ᵐ x ∂volume.restrict K, Regular H.val x} := by
  have hm := measurable_regular (f := fun H : Variation (Point d) => H.val)
    (fun H => H.smooth) (variation_joint d).continuous.measurable
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := volume.restrict K) hm.compl) measurable_const

theorem regular_on (hW : IsOpen W) :
    Transverse W (fun H : Variation (Point d) => ∀ᵐ x ∂volume.restrict W, Regular H.val x) := by
  have hσ : IsSigmaCompact W := by
    have : LocallyCompactSpace W := hW.isOpenEmbedding_subtypeVal.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hu⟩ := hσ
  have he (i : ℕ) : Transverse W (fun H : Variation (Point d) =>
      ∀ᵐ x ∂volume.restrict (K i), Regular H.val x) := by
    have hk : K i ⊆ W := (subset_iUnion K i).trans_eq hu
    refine localize_germ hW (hK i).isClosed hk (prevalent_regular d)
      (measurable_regular_on _) fun H G hH he => ?_
    filter_upwards [ae_restrict_mem (hK i).measurableSet,ae_restrict_of_ae hH] with x hx h
    exact (regular_iff (he x hx)).mp h
  have hx (H : Variation (Point d)) :
      (∀ᵐ x ∂volume.restrict W, Regular H.val x) ↔
        ∀ i, ∀ᵐ x ∂volume.restrict (K i), Regular H.val x := by
    rw [← hu,ae_restrict_iUnion_iff]
  simp_rw [hx]
  exact Transverse.all he

end BerryTabor.Cube

