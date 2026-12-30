module

public import BerryTabor.BorelEvent

@[expose] public section


/-!
# Transverse measures and the scalar reduction

The quantifiers keep the Borel sufficient set fixed. A single law in
each prescribed neighborhood must work for every fixed background.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

/-- Transverse-measure prevalence. The acting space is allowed to be a
space of variations with smaller support than the backgrounds. -/
def Prevalent {H E : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    (shift : H → E → H) (goal : H → Prop) : Prop :=
  ∃ A : Set H, MeasurableSet A ∧ (∀ u ∈ A, goal u) ∧
    ∀ U ∈ 𝓝 (0 : E), ∃ (P : ProbabilityMeasure E) (K : Set E),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(P : Measure E), v ∈ K) ∧
      ∀ background : H, ∀ᵐ v ∂(P : Measure E), shift background v ∈ A

variable {H E Ω : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Zero E] [T2Space E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]

/-- Fixed data specifying the foliation, quantization and admissible bands.
A regularity predicate may record the a.e. gradient and Hessian conclusions. -/
structure Problem (H : Type*) where
  regular : H → Prop
  admissible : H → PhaseBand → (ℝ → SpectralBand) → Prop

def Problem.goal (Q : Problem H) (d : ℕ) (u : H) : Prop :=
  Q.regular u ∧ ∀ V S, Q.admissible u V S → V.Conclusion d S

/-- Deterministic obligations on a Borel set of Hamiltonians.
Nothing is imposed on the behavior of the true eigenvalues away from it. -/
structure RegularSet (Q : Problem H) (D : Candidates H) (n : ℕ) where
  carrier : Set H
  measurable : MeasurableSet carrier
  regular : ∀ u ∈ carrier, Q.regular u
  interpolate : ∀ u ∈ carrier, D.Interpolates (n+2) u
  charts : ∀ u ∈ carrier, ∀ V S, Q.admissible u V S → D.Geometry n u V S

/-- A common realization space drives every scale. The exposure used to
estimate a given scale is free to depend on that scale. -/
def Probes (shift : H → E → H) (P : ProbabilityMeasure Ω)
    {Q : Problem H} {D : Candidates H} {n : ℕ} (R : RegularSet Q D n) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ f : Ω → E, Continuous f ∧ range f ⊆ U ∧
    ∀ u : H, (∀ᵐ ω ∂(P : Measure Ω), shift u (f ω) ∈ R.carrier) ∧
      (D.pull (shift u ∘ f)).Blocks P n


/-- Conditional reduction of the scalar claim to the analytic chart,
random perturbation and regularity data. -/
theorem prevalent_of_charts (shift : H → E → H)
    (hs : ∀ u, Continuous (shift u)) (P : ProbabilityMeasure Ω)
    (Q : Problem H) (D : Candidates H) {n : ℕ} (R : RegularSet Q D n)
    (hm : D.Observable (n+2)) (hp : Probes shift P R) :
    Prevalent shift (Q.goal (n+2)) := by
  let A := R.carrier ∩ D.event (n+2)
  have hA : MeasurableSet A := R.measurable.inter (D.measurable_event hm)
  refine ⟨A,hA,fun u hu => ⟨R.regular u hu.1,fun V S had =>
    D.conclusion hu.2 (R.interpolate u hu.1) (R.charts u hu.1 V S had)⟩,?_⟩
  intro U hU
  obtain ⟨f,hf,hu,h⟩ := hp U hU
  have hc := isCompact_range hf
  refine ⟨P.map f,range f,hc,hu,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hc.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro u
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | shift u v ∈ A} from (hs u).measurable hA)]
  obtain ⟨hr,hb⟩ := h u
  exact hr.and (D.ae_event ((D.pull (shift u ∘ f)).trials hb))

end BerryTabor
