module

public import BerryTabor.ConcentrationSplit
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.CompactOpen

@[expose] public section


/-!
# A compactly supported law of smooth perturbations

On a coordinate domain modeled on a real normed vector space, we equip the
space of smooth variations with the topology induced by all derivatives in
compact-open topology. A uniform summable bound at each derivative order
makes the entire probe a continuous image of the product of coefficient
supports. We allow a different coefficient space at each index.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe

/-- Smooth scalar functions, with no restriction on the support yet. -/
structure Variation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E → ℝ
  smooth : ContDiff ℝ ∞ val

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Variation

/-- All derivatives, including order zero, in compact-open topology. -/
def jets (f : Variation E) (k : ℕ) : C(E, E [×k]→L[ℝ] ℝ) :=
  ⟨iteratedFDeriv ℝ k f.val, f.smooth.continuous_iteratedFDeriv (by simp)⟩

theorem jets_injective : Function.Injective (jets (E := E)) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  have he : f = g := by
    funext x
    have hh := congrArg (fun J : ∀ k : ℕ, C(E, E [×k]→L[ℝ] ℝ) => J 0 x (fun _ => 0)) h
    change iteratedFDeriv ℝ 0 f x (fun _ => 0) = iteratedFDeriv ℝ 0 g x (fun _ => 0) at hh
    simpa only [iteratedFDeriv_zero_apply] using hh
  cases he
  rfl

instance : TopologicalSpace (Variation E) := TopologicalSpace.induced jets inferInstance
instance : T2Space (Variation E) := (IsEmbedding.induced jets_injective).t2Space
instance : MeasurableSpace (Variation E) := borel _
instance : BorelSpace (Variation E) := ⟨rfl⟩

end Variation

/-- Jointly parameterized smooth terms with uniform bounds in each seminorm.
The bound is allowed to grow with the derivative order. -/
structure Series {ι : Type*} (U : ι → Type*) [∀ i, TopologicalSpace (U i)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  term : ∀ i, U i → E → ℝ
  smooth : ∀ i u, ContDiff ℝ ∞ (term i u)
  joint : ∀ (k : ℕ) i, Continuous (fun z : U i × E => iteratedFDeriv ℝ k (term i z.1) z.2)
  bound : ℕ → ι → ℝ
  summable : ∀ k, Summable (bound k)
  estimate : ∀ k i u x, ‖iteratedFDeriv ℝ k (term i u) x‖ ≤ bound k i

namespace Series

variable {ι : Type*} {U : ι → Type*} [∀ i, TopologicalSpace (U i)] (S : Series U E)

theorem terms_summable (ξ : ∀ i, U i) (x : E) :
    Summable (fun i => S.term i (ξ i) x) := by
  refine (S.summable 0).of_norm_bounded fun i => ?_
  simpa only [norm_iteratedFDeriv_zero] using S.estimate 0 i (ξ i) x

/-- The sum uses all coefficients, independently of any later choice of h. -/
def realization (ξ : ∀ i, U i) : Variation E where
  val x := ∑' i, S.term i (ξ i) x
  smooth := contDiff_tsum (N := ⊤) (v := S.bound)
    (fun i => S.smooth i (ξ i)) (fun k _ => S.summable k)
    (fun k i x _ => S.estimate k i (ξ i) x)

theorem realization_derivative (ξ : ∀ i, U i) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (S.realization ξ).val x =
      ∑' i, iteratedFDeriv ℝ k (S.term i (ξ i)) x :=
  iteratedFDeriv_tsum_apply (N := ⊤) (v := S.bound)
    (fun i => S.smooth i (ξ i)) (fun k _ => S.summable k)
    (fun k i x _ => S.estimate k i (ξ i) x) le_top x

theorem realization_bound (ξ : ∀ i, U i) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (S.realization ξ).val x‖ ≤ ∑' i, S.bound k i := by
  rw [S.realization_derivative]
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => S.estimate k i (ξ i) x) (S.summable k)
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum
    (fun i => S.estimate k i (ξ i) x) (S.summable k))

theorem continuous_realization : Continuous S.realization := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (∀ i, U i) × E => iteratedFDeriv ℝ k (S.realization z.1).val z.2)
  simp_rw [S.realization_derivative]
  refine continuous_tsum (fun i => ?_) (S.summable k)
    (fun i z => S.estimate k i (z.1 i) z.2)
  exact (S.joint k i).comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

theorem compact_range [∀ i, CompactSpace (U i)] : IsCompact (Set.range S.realization) :=
  isCompact_range S.continuous_realization

/-- Zero extension is preserved by the infinite superposition. -/
theorem vanishes_off {W : Set E} (hs : ∀ i u x, x ∉ W → S.term i u x = 0)
    (ξ : ∀ i, U i) {x : E} (hx : x ∉ W) : (S.realization ξ).val x = 0 := by
  simp [realization, fun i => hs i (ξ i) x hx]

section Law

variable [∀ i, MeasurableSpace (U i)]
  (law : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (law i)]

/-- The pushforward law in the smooth topology. -/
def distribution : Measure (Variation E) := (Measure.infinitePi law).map S.realization

instance : IsProbabilityMeasure (S.distribution law) := by unfold distribution; infer_instance

variable [Countable ι] [∀ i, SecondCountableTopology (U i)] [∀ i, BorelSpace (U i)]
  [∀ i, CompactSpace (U i)]

theorem distribution_compact :
    ∃ K : Set (Variation E), IsCompact K ∧ S.distribution law K = 1 := by
  refine ⟨Set.range S.realization, S.compact_range, ?_⟩
  rw [distribution, Measure.map_apply S.continuous_realization.measurable
    S.compact_range.isClosed.measurableSet]
  simp

end Law
end Series
end BerryTabor.Probe
