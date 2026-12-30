module

public import BerryTabor.ConcentrationJetFrame
public import BerryTabor.MovingSupported

@[expose] public section


/-!
# From normalized boxes to a single supported law of perturbations

All countably many rational batches may be tested with one Borel event.
Closed-cube locality lets independent probes be extended to the ambient
space using cutoffs. The physical rule is evaluated after that extension.
-/

noncomputable section

namespace BerryTabor.Jet.Rule

open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Batch (Frame FunctionSpace perturb extend Ω law)
open Batch.Moving (Simultaneous Smooth normalized normalized_smooth On)

variable {m d n : ℕ} (T : Rule (n+2)) (F : Fin m → Frame (n+2))
  {L : ℝ} {W : Set (Point (n+2))}

theorem measurable_event (L : ℝ) :
    MeasurableSet {H : FunctionSpace (n+2) | Simultaneous (normalized F L (T.symbol H.val))} := by
  apply Batch.Moving.measurable_event (T.measurable_normalized F L)
    (fun H => normalized_smooth F (T.symbol_smooth H.smooth))
  simp only [normalized,zero_mul,Rule.symbol_zero,ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    ((F k).pull_continuous L).measurable (Cube.increasing_open _).measurableSet

def Batches (d : ℕ) := ∀ {m : ℕ} (R : Fin m → Rule d)
    (H : Fin m → Point d → ℝ) (N : ℕ), (∀ i, ContDiff ℝ ∞ (H i)) →
      ∀ᵐ ξ ∂law m d, Simultaneous (fun t k => (R k).symbol (Batch.proposed H N ξ k) t)

theorem extended_ae (hb : Batches (n+2)) (hL : 0 < L)
    (c : Fin m → FunctionSpace (n+2))
    (hc : ∀ i j x, x ∈ core (F j).lo L → (c i).val x = if i = j then 1 else 0)
    (N : ℕ) (H : FunctionSpace (n+2)) :
    ∀ᵐ ξ ∂law m (n+2),
      Simultaneous (normalized F L
        (T.symbol (Cube.translate H (extend F L c (perturb N ξ))).val)) := by
  let R (i) := T.inFrame (F i) hL
  let K (i) := H.val ∘ (F i).chart L
  have hs (i) : ContDiff ℝ ∞ (K i) := H.smooth.comp ((F i).chart_smooth L)
  filter_upwards [hb R K N hs] with ξ hξ
  let v := perturb N ξ
  let G := Cube.translate H (extend F L c v)
  have hg (i) : ContDiff ℝ ∞ (Batch.proposed K N ξ i) :=
    Cube.smooth _ _ (hs i) _
  apply hξ.congr (fun i => (R i).symbol_smooth (hg i))
    (normalized_smooth F (T.symbol_smooth G.smooth))
  intro t i
  rw [T.normalized_eq F hL]
  apply (R i).symbol_congr (hg i) (G.smooth.comp ((F i).chart_smooth L))
  intro x hx
  change H.val ((F i).chart L x) + (v i).val x =
    H.val ((F i).chart L x) + (extend F L c v).val ((F i).chart L x)
  rw [Batch.extend_identity F hL hc v i hx]

theorem prevalent (hb : Batches (n+2)) (hL : 0 < L)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) :
    Prevalent Cube.translate (fun H => Simultaneous (normalized F L (T.symbol H.val))) := by
  refine ⟨_,measurable_event T F L, fun _ h => h, ?_⟩
  intro U hU
  obtain ⟨c,hc⟩ := Batch.separate F hd
  have he := Batch.extend_continuous F L c
  have hu : extend F L c ⁻¹' U ∈ 𝓝 0 := he.continuousAt.preimage_mem_nhds
    (by rw [Batch.extend_zero]; exact hU)
  obtain ⟨N,hN⟩ := Batch.perturb_small hu
  let f := extend F L c ∘ (perturb (m := m) (d := n+2) N)
  have hf : Continuous f := he.comp (Batch.perturb_continuous _ _ _)
  have hk := isCompact_range hf
  let P : ProbabilityMeasure (Ω m (n+2)) := ⟨law _ _,inferInstance⟩
  refine ⟨P.map f,range f,hk,?_,?_,?_⟩
  · rintro _ ⟨ξ,rfl⟩
    exact hN (mem_range_self ξ)
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hk.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro H
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | Cube.translate H v ∈
      {H | Simultaneous (normalized F L (T.symbol H.val))}} from
        (Cube.translate_continuous H).measurable (measurable_event T F L))]
  exact extended_ae T F hb hL c hc N H

theorem transverse (hb : Batches (n+2)) (hW : IsOpen W) (hL : 0 < L)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    (hw : ∀ i, core (F i).lo L ⊆ W) :
    Cube.Transverse W (fun H => Simultaneous (normalized F L (T.symbol H.val))) := by
  apply Cube.localize hW (K := ⋃ i, core (F i).lo L)
    (isCompact_iUnion (fun _ => isCompact_Icc)) (iUnion_subset hw)
    (T.prevalent F hb hL hd) (T.measurable_event F L)
  intro H G hp he
  apply hp.congr (normalized_smooth F (T.symbol_smooth H.smooth))
    (normalized_smooth F (T.symbol_smooth G.smooth))
  exact T.normalized_congr F hL H.smooth G.smooth fun i x hx =>
    he (mem_iUnion.mpr ⟨i,(F i).chart_inside hL hx⟩)

theorem supported_prevalent (hb : Batches (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ On W (T.symbol H.val)) := by
  let I := Σ m : ℕ, ℚ × (Fin m → Batch.RationalFrame (n+2))
  let frames := fun z : I => fun i => (z.2.2 i).val
  let ok := fun z : I => 0 < z.2.1 ∧ Pairwise
    (fun i j => Disjoint (core (frames z i).lo z.2.1) (core (frames z j).lo z.2.1)) ∧
    ∀ i, core (frames z i).lo z.2.1 ⊆ W
  have hs (z : {z : I // ok z}) :
      Cube.Transverse W (fun H =>
        Simultaneous (normalized (frames z.val) z.val.2.1 (T.symbol H.val))) :=
    T.transverse _ hb hW (by exact_mod_cast z.property.1) z.property.2.1 z.property.2.2
  obtain ⟨A,hA,hp,hk⟩ :=
    ((Cube.regular_on hW).and (Cube.Transverse.all hs)).prevalent
  refine ⟨A,hA,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  intro m L F hL hf hd hw
  let z : I := ⟨m,L,fun i => ⟨F i,hf i⟩⟩
  exact (hp H hH).2 ⟨z,hL,hd,hw⟩

end BerryTabor.Jet.Rule

