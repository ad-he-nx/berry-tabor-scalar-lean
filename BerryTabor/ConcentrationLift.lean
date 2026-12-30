module

public import BerryTabor.ConcentrationEuclidean

@[expose] public section


/-!
# Lifting a local action variation to the smooth phase space

Compactly supported functions of the action coordinates are extended by
zero outside the chart. The projection is only required to be smooth in
the chart. A compact action subset must have closed preimage there, as
is the case for product coordinates with compact fibers.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point core)
open Batch (Frame FunctionSpace)
open scoped ContDiff

variable {b d : ℕ}

theorem extend_coordinates {U K : Set (Point b)} (hU : IsOpen U)
    (hK : IsClosed K) (hk : K ⊆ U)
    {π : Point b → Point d} (hπ : ContDiffOn ℝ ∞ π U) :
    ∃ p : Point b → Point d, ContDiff ℝ ∞ p ∧ EqOn p π K := by
  obtain ⟨V,hV,hv,hv'⟩ := normal_exists_closure_subset hK hU hk
  obtain ⟨f,hf,_,h₀,h₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    hV.isClosed_compl hK (Set.disjoint_left.mpr fun _ hx hy => hx (hv hy))
  refine ⟨fun x => f x • π x,contDiff_iff_contDiffAt.mpr fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hf.contDiffAt.smul (hπ.contDiffAt (hU.mem_nhds hx))
    apply (contDiffAt_const (c := (0 : Point d))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hv' x) hx)] with y hy
    rw [(h₀ y).mp (fun h => hy (subset_closure h)),zero_smul]
  change f x • π x = _
  rw [(h₁ x).mp hx,one_smul]

def pullAction {π : Point b → Point d} (hπ : ContDiff ℝ ∞ π) (v : FunctionSpace d) :
    FunctionSpace b := ⟨v.val ∘ π,v.smooth.comp hπ⟩

theorem pullAction_continuous {π : Point b → Point d} (hπ : ContDiff ℝ ∞ π) :
    Continuous (pullAction hπ) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hf : Family fun v : FunctionSpace d => v.val :=
    ⟨fun v => v.smooth, variation_joint d⟩
  exact (hf.comp (Family.constant hπ)).joint k

theorem add_chart {U : Set (Point b)} {π : Point b → Point d} {K : Set (Point d)}
    (hU : IsOpen U) (hπ : ContDiffOn ℝ ∞ π U) (hK : IsClosed (U ∩ π ⁻¹' K)) :
    ∃ B : supported K → FunctionSpace b, Continuous B ∧
      ∀ (v : supported K) (x : Point b), (B v).val x = U.indicator (v.val.val ∘ π) x := by
  obtain ⟨V,hV,hv,hv'⟩ := normal_exists_closure_subset hK hU inter_subset_left
  obtain ⟨p,hp,he⟩ := extend_coordinates hU isClosed_closure hv' hπ
  obtain ⟨f,hf,_,h₀,h₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    hV.isClosed_compl hK (Set.disjoint_left.mpr fun _ hx hy => hx (hv hy))
  let g : FunctionSpace b := ⟨f,hf⟩
  let B (v : supported K) := mul g (pullAction hp v.val)
  refine ⟨B,(mul_continuous g).comp ((pullAction_continuous hp).comp continuous_subtype_val),?_⟩
  intro v x
  change f x * v.val.val (p x) = _
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,Function.comp_apply]
    by_cases h : π x ∈ K
    · have h' : x ∈ U ∩ π ⁻¹' K := ⟨hx,h⟩
      rw [(h₁ x).mp h',one_mul,he (subset_closure (hv h'))]
    by_cases hx' : x ∈ V
    · rw [he (subset_closure hx'),v.property _ h,mul_zero]
    rw [(h₀ x).mp hx',v.property _ h,zero_mul]
  have hx' : x ∉ V := fun h => hx (hv' (subset_closure h))
  rw [(h₀ x).mp hx',zero_mul,indicator_of_notMem hx]

end BerryTabor.Cube

