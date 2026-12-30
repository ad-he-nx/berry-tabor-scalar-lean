module

public import BerryTabor.ConcentrationJetPrevalent

@[expose] public section


/-!
# Countably many local rules on the same supported probe

The family can be indexed by rational cutoff parameters or by any
countable type fixed before the perturbation is sampled.
-/

noncomputable section

namespace BerryTabor

open Filter MeasureTheory Set Topology Probe
open Rare.Box (Point)

variable {ι : Type*} [Countable ι] {d n : ℕ}

namespace Cube

variable {W : Set (Point d)} {P : Variation (Point d) → Prop}

theorem supported_borel (hp : Prevalent (shiftOn W) P) :
    ∃ Q : Variation (Point d) → Prop, Transverse W Q ∧ ∀ H, Q H → P H := by
  obtain ⟨A,hA,hp,hq⟩ := hp
  refine ⟨(· ∈ A),⟨hA,?_⟩,hp⟩
  intro U hU
  let f : supported W → Variation (Point d) := Subtype.val
  have hf : Continuous f := continuous_subtype_val
  obtain ⟨Q,K,hK,hk,hv,ht⟩ := hq (f ⁻¹' U) (hf.continuousAt.preimage_mem_nhds hU)
  refine ⟨Q.map f, f '' K, hK.image hf,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨hk hv,v.property⟩
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ f '' K} from (hK.image hf).measurableSet)]
    exact hv.mono fun _ hv => mem_image_of_mem _ hv
  intro H
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | translate H v ∈ A} from (translate_continuous H).measurable hA)]
  exact ht H

theorem supported_all {P : ι → Variation (Point d) → Prop}
    (hp : ∀ i, Prevalent (shiftOn W) (P i)) :
    Prevalent (shiftOn W) (fun H => ∀ i, P i H) := by
  choose Q hQ he using fun i => supported_borel (hp i)
  obtain ⟨A,hA,hp,hk⟩ := (Transverse.all hQ).prevalent
  exact ⟨A,hA,fun H hH i => he i H (hp H hH i),hk⟩

theorem supported_and {P Q : Variation (Point d) → Prop}
    (hp : Prevalent (shiftOn W) P) (hq : Prevalent (shiftOn W) Q) :
    Prevalent (shiftOn W) (fun H => P H ∧ Q H) := by
  obtain ⟨A,hA,ha⟩ := supported_borel hp
  obtain ⟨B,hB,hb⟩ := supported_borel hq
  obtain ⟨S,hS,h,hh⟩ := (hA.and hB).prevalent
  exact ⟨S,hS,fun H hH => ⟨ha H (h H hH).1,hb H (h H hH).2⟩,hh⟩

end Cube

namespace Jet

variable {W : Set (Point (n+2))}

theorem supported_countable (T : ι → Rule (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
        ∀ i, Batch.Moving.On W ((T i).symbol H.val)) := by
  apply Cube.supported_and (Cube.regular_on hW).prevalent
  apply Cube.supported_all
  intro i
  obtain ⟨A,hA,hp,hk⟩ := supported_prevalent (T i) hW
  exact ⟨A,hA,fun H hH => (hp H hH).2,hk⟩

end Jet
end BerryTabor

