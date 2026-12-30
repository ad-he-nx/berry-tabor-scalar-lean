module

public import BerryTabor.MatchingLocalFourierChannel

@[expose] public section


/-!
# Weighted phase volume in cotangent charts

The normalized phase volume in each coordinate patch is the product
of torus Haar and ordinary Lebesgue measure on momenta. The configuration
density cancels from the upper count through the half-density pullback.
-/

noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Set Topology Filter
open Rare.Box (Point)
open scoped ENNReal NNReal

variable {M T X : Type} [MeasurableSpace M] [MeasurableSpace T]
    [MeasurableSpace X] {m : Measure M} {ν : Measure T} {μ : Measure X}
    {π : X → M} {A : BaseChannel m ν} {d : ℕ}

structure CotangentChart (A : BaseChannel m ν) (π : X → M) (μ : Measure X) (d : ℕ) where
  phase : T × Point d → X
  momentum : X → Point d
  measurable : Measurable momentum
  base_eq : ∀ t ∈ A.domain, ∀ ξ, π (phase (t,ξ)) = A.fromChart t
  mom_eq : ∀ t ∈ A.domain, ∀ ξ, momentum (phase (t,ξ)) = ξ
  change : MeasurePreserving phase ((ν.restrict A.domain).prod volume)
    (μ.restrict (π ⁻¹' A.image))

namespace CotangentChart

variable (C : CotangentChart A π μ d)

def density (A : BaseChannel m ν) (π : X → M) (x : X) := A.χ.val (π x) ^ 2

def cylinder (B : Set (Point d)) := (C.momentum ⁻¹' B).indicator (density A π)

theorem cylinder_measurable (hπ : Measurable π) {B : Set (Point d)} (hB : MeasurableSet B) :
    Measurable (C.cylinder B) :=
  ((A.χ.measurable.comp hπ).pow_const 2).indicator (C.measurable hB)

theorem cylinder_outside (B : Set (Point d)) (x : X) (hx : x ∉ π ⁻¹' A.image) :
    C.cylinder B x = 0 := by
  by_cases h : x ∈ C.momentum ⁻¹' B
  · rw [cylinder,indicator_of_mem h,density,A.outside _ hx,zero_pow (by decide : 2 ≠ 0)]
  exact indicator_of_notMem h _

theorem cylinder_pull (B : Set (Point d)) :
    C.cylinder B ∘ C.phase =ᵐ[(ν.restrict A.domain).prod volume]
      fun z => A.localCut.val z.1 ^ 2 * B.indicator (1 : Point d → ℝ) z.2 := by
  have ha : ∀ᵐ z ∂((ν.restrict A.domain).prod (volume : Measure (Point d))), z.1 ∈ A.domain :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem A.domain_measurable)
  filter_upwards [ha] with z hz
  obtain ⟨t,ξ⟩ := z
  change t ∈ A.domain at hz
  simp only [Function.comp_apply,cylinder,indicator,mem_preimage,C.mom_eq t hz,
    density,C.base_eq t hz,BaseChannel.localCut,hz,ite_true,Pi.one_apply]
  split <;> rename_i hh <;> simp only [mem_preimage,C.mom_eq t hz] at hh <;> simp [hh]

theorem projection [IsFiniteMeasure ν] (hπ : Measurable π)
    {B : Set (Point d)} (hB : MeasurableSet B) (hf : volume B ≠ ⊤) :
    Integrable (C.cylinder B) μ ∧ (∫ x, C.cylinder B x ∂μ) = volume.real B * A.mass := by
  have hm := C.cylinder_measurable hπ hB
  have hi : Integrable (B.indicator (1 : Point d → ℝ)) volume :=
    (integrable_indicator_iff hB).mpr (integrableOn_const hf)
  have he : IntegrableOn (C.cylinder B) (π ⁻¹' A.image) μ := by
    apply (C.change.integrable_comp hm.aestronglyMeasurable).mp
    exact (A.localCut.integrable.mul_prod hi).congr (C.cylinder_pull B).symm
  refine ⟨he.integrable_of_forall_notMem_eq_zero (C.cylinder_outside B),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (C.cylinder_outside B),
    ← C.change.map_eq,integral_map C.change.measurable.aemeasurable hm.aestronglyMeasurable]
  refine (integral_congr_ae (C.cylinder_pull B)).trans ?_
  rw [integral_prod_mul (fun t => A.localCut.val t ^ 2) (B.indicator (1 : Point d → ℝ)),
    integral_indicator_one hB,mul_comm]
  unfold BaseChannel.mass
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  simp [BaseChannel.localCut,ht]

end CotangentChart

local instance instPhaseCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instPhaseProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {J : Type} [Fintype J] (C : BasePartition m J d)

/-- Local configurations and their cotangent lifts. -/
structure Atlas (C : BasePartition m J d) (π : X → M) (μ : Measure X) where
  measurable : Measurable π
  chart : ∀ j, CotangentChart (C.chart j) π μ d
  cover : ∀ j x, π x ∈ (C.chart j).image → ∃ t ∈ (C.chart j).domain,
    (chart j).phase (t,(chart j).momentum x) = x

namespace Atlas

variable {C} (A : Atlas C π μ)

def weights : PhaseWeights μ C.frame.mass d where
  density j := CotangentChart.density (C.chart j) π
  momentum j := (A.chart j).momentum
  nonneg _ _ := sq_nonneg _
  partition := .of_forall fun x => C.square (π x)
  projection j _ hb hf := (A.chart j).projection A.measurable hb hf

theorem frozen {H : X → ℝ} {q : J → Point d → ℝ} {R δ : ℝ}
    (ho : ∀ j t, t ∈ (C.chart j).domain → (C.chart j).localCut.val t ≠ 0 →
      ∀ ξ, |q j ξ| ≤ R → |H ((A.chart j).phase (t,ξ)) - q j ξ| ≤ δ) :
    A.weights.Frozen H q R δ := by
  intro j x hx hq
  have hn : (C.chart j).χ.val (π x) ≠ 0 := by
    intro he
    change 0 < (C.chart j).χ.val (π x) ^ 2 at hx
    simp [he] at hx
  have hm : π x ∈ (C.chart j).image := by_contra fun hh => hn ((C.chart j).outside _ hh)
  obtain ⟨t,ht,he⟩ := A.cover j x hm
  have hu : (C.chart j).localCut.val t ≠ 0 := by
    simp only [BaseChannel.localCut,indicator_of_mem ht,Function.comp_apply,
      ← (A.chart j).base_eq t ht ((A.chart j).momentum x),he]
    exact hn
  have h := ho j t ht hu _ hq
  rw [show (A.chart j).phase (t,A.weights.momentum j x) = x from he] at h
  exact h

end Atlas
end BerryTabor.Toroidal
