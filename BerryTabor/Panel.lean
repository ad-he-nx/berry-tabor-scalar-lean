module

public import BerryTabor.ConcentrationJetPrevalent

@[expose] public section


/-! # Finite disjoint action charts in an ambient space of Hamiltonians

The maps read smooth action functions in normalized coordinates. Extensions
of variations on disjoint closed boxes need only agree on those boxes.
The ambient space, its topology, and the rules are fixed before sampling.
-/
noncomputable section
namespace BerryTabor
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Batch (FunctionSpace perturb Ω law)
open Batch.Moving (Simultaneous Smooth)

variable {H E : Type} [MeasurableSpace H]
    [TopologicalSpace E] [Zero E]
    {shift : H → E → H} {n : ℕ}

structure Panel (shift : H → E → H) (d : ℕ) where
  m : ℕ
  read : Fin m → H → FunctionSpace d
  obs : ∀ i, Measurable (read i)
  extend : (Fin m → FunctionSpace d) → E
  cont : Continuous extend
  zero : extend 0 = 0
  identity : ∀ i H v x, x ∈ core 0 1 →
    (read i (shift H (extend v))).val x = (read i H).val x + (v i).val x

namespace Panel
variable (P : Panel shift (n+2)) (T : Fin P.m → Jet.Rule (n+2))

def levels (u : H) (t : ℝ) (i : Fin P.m) := (T i).symbol (P.read i u).val t

lemma smooth (u : H) : Smooth (P.levels T u) :=
  fun i => (T i).symbol_smooth (P.read i u).smooth

lemma event : MeasurableSet {u | Simultaneous (P.levels T u)} := by
  refine Batch.Moving.measurable_event ?_ (P.smooth T) ?_
  · intro t i
    have hm : Measurable fun z : H × Point (n+2) => (P.read i z.1,t,z.2) :=
      ((P.obs i).comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    exact (T i).symbol_family.continuous.measurable.comp hm
  · simp only [levels, Jet.Rule.symbol_zero, ofPred_forall]
    exact MeasurableSet.iInter fun i => P.obs i (Cube.increasing_open _).measurableSet

variable [TopologicalSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E] [T2Space E]

theorem prevalent (hc : ∀ u, Continuous (shift u)) :
    Prevalent shift (fun u => Simultaneous (P.levels T u)) := by
  refine ⟨_,P.event T,fun _ h => h,?_⟩
  intro U hU
  have hu : P.extend ⁻¹' U ∈ 𝓝 0 := P.cont.continuousAt.preimage_mem_nhds
    (by rw [P.zero]; exact hU)
  obtain ⟨N,hN⟩ := Batch.perturb_small hu
  let f := P.extend ∘ (perturb (m := P.m) (d := n+2) N)
  have hf : Continuous f := P.cont.comp (Batch.perturb_continuous _ _ _)
  have hk := isCompact_range hf
  let Q : ProbabilityMeasure (Ω P.m (n+2)) := ⟨law _ _,inferInstance⟩
  refine ⟨Q.map f,range f,hk,?_,?_,?_⟩
  · rintro _ ⟨ξ,rfl⟩
    exact hN (mem_range_self ξ)
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hk.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro u
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | shift u v ∈ {x | Simultaneous (P.levels T x)}} from
      (hc u).measurable (P.event T))]
  let G := fun i => (P.read i u).val
  have hg (i) := (P.read i u).smooth
  filter_upwards [Jet.rational_ae T G N hg] with ξ hξ
  apply hξ.congr (Jet.smooth T G N hg ξ) (P.smooth T (shift u (f ξ)))
  intro t i
  apply (T i).symbol_congr (Cube.smooth _ _ (hg i) _) (P.read i (shift u (f ξ))).smooth
  intro x hx
  exact (P.identity i u (perturb N ξ) x hx).symm

end Panel
end BerryTabor
