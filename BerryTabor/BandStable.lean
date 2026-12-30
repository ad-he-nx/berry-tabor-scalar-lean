module

public import BerryTabor.ScalarEndToEnd

@[expose] public section


/-!
# Stability of an interior spectral band under smooth variations

A variation supported in the closure of the perturbation region may modify
the Hamiltonian at boundary points. Use a compact tube at that boundary
to exclude new phase points of the band outside the open region.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Toroidal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X]
    (T : TorusCover μ W P ι)

theorem Variation.continuous_eval :
    Continuous (fun z : T.Variation × X => z.1.val z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨v,x⟩
  obtain ⟨e,he⟩ := Parametrization.through ((n+2)+(n+2)) x
  have hc := (Variation.family (T := T) ⟨e.map,e.smooth⟩).continuous
  have hi : ContinuousAt (fun z : T.Variation × X => (z.1,e.inv z.2)) (v,x) :=
    continuousAt_fst.prodMk
      ((e.inverse.continuousOn.continuousAt (e.opened.mem_nhds he)).comp continuousAt_snd)
  apply (hc.continuousAt.comp hi).congr_of_eventuallyEq
  have hp : Tendsto Prod.snd (𝓝 (v,x)) (𝓝 x) := continuous_snd.continuousAt
  filter_upwards [hp.eventually (e.opened.eventually_mem he)] with z hz
  exact congrArg z.1.val (e.right z.2 hz).symm

theorem Variation.continuous_add_eval {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun z : T.Variation × X => (f + z.1.val) z.2) :=
  (hf.comp continuous_snd).add (Variation.continuous_eval T)


/-- Closed target sets remain confined to the open perturbation window,
even if the perturbations need only be supported in its closure. -/
theorem Variation.confined (ho : IsOpen W) (hc : IsCompact (closure W))
    {f : X → ℝ} (hf : Continuous f) {B : Set ℝ} (hB : IsClosed B)
    (hs : f ⁻¹' B ⊆ W) :
    ∀ᶠ v : T.Variation in 𝓝 0, (f + v.val) ⁻¹' B ⊆ W := by
  let D := closure W ∩ Wᶜ
  have hd : IsCompact D := hc.inter_right ho.isClosed_compl
  let g (z : T.Variation × X) := (f + z.1.val) z.2
  have hep : ({0} : Set T.Variation) ×ˢ D ⊆ g ⁻¹' Bᶜ := by
    rintro ⟨v,x⟩ ⟨hv,hx⟩
    change v = 0 at hv
    subst v
    simpa only [mem_preimage,mem_compl_iff,g,Variation.zero_val,add_zero] using
      (show f x ∉ B from fun h => hx.2 (hs h))
  obtain ⟨U,V,hu,_,hu₀,hv,he⟩ := generalized_tube_lemma isCompact_singleton hd
    (hB.isOpen_compl.preimage (Variation.continuous_add_eval T hf)) hep
  filter_upwards [hu.mem_nhds (hu₀ (mem_singleton _))] with v h
  intro x hx
  by_contra hn
  by_cases hm : x ∈ closure W
  · exact (show g (v,x) ∉ B from he ⟨h,hv ⟨hm,hn⟩⟩) hx
  have hz : v.val x = 0 := by_contra fun hne => hm (v.mem.2 (subset_tsupport _ hne))
  exact hn (hs (by simpa only [mem_preimage,Pi.add_apply,hz,add_zero] using hx))


/-- One open neighborhood of a strictly interior point stays in the band
for every sufficiently small perturbation. -/
theorem Variation.common_inside {f : X → ℝ} (hf : Continuous f)
    {B : Set ℝ} (ho : IsOpen B) (hx : ∃ x, f x ∈ B) :
    ∃ D : Set X, IsOpen D ∧ D.Nonempty ∧
      ∀ᶠ v : T.Variation in 𝓝 0, D ⊆ (f + v.val) ⁻¹' B := by
  obtain ⟨x,hx⟩ := hx
  let g (z : T.Variation × X) := (f + z.1.val) z.2
  have hep : ({0} : Set T.Variation) ×ˢ ({x} : Set X) ⊆ g ⁻¹' B := by
    rintro ⟨v,y⟩ ⟨hv,hy⟩
    change v = 0 at hv
    change y = x at hy
    subst v y
    simpa only [mem_preimage,g,Variation.zero_val,add_zero] using hx
  obtain ⟨U,D,hu,hd,hu₀,hd₀,he⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_singleton (ho.preimage (Variation.continuous_add_eval T hf)) hep
  refine ⟨D,hd,⟨x,hd₀ (mem_singleton _)⟩,?_⟩
  filter_upwards [hu.mem_nhds (hu₀ (mem_singleton _))] with v h
  exact fun y hy => show g (v,y) ∈ B from he ⟨h,hy⟩

end BerryTabor.Canonical.Unity.TorusCover

