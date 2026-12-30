module

public import BerryTabor.CanonicalGenerator
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-! # Smooth extension of the phase germ from a mixed chart -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


theorem smooth_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hf
  obtain ⟨V,hV,hXV,hVU,_⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  obtain ⟨b,hb,hs,hr⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  have ha : 0 < b x := lt_of_le_of_ne (hr (mem_range_self x)).1
    (Ne.symm (show b x ≠ 0 from (hb.symm ▸ hXV (mem_singleton x) : x ∈ Function.support b)))
  let c : E → ℝ := fun y => Real.smoothTransition (2*b y / b x)
  have hc : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).div_const _)
  refine ⟨fun y => c y • f y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ closure V
    · exact hc.contDiffAt.smul (hu (hVU hy))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
    have hz' : b z = 0 := by
      by_contra he
      exact hz (subset_closure (hb ▸ (show z ∈ Function.support b from he)))
    simp only [c,hz',mul_zero,zero_div,Real.smoothTransition.zero_of_nonpos le_rfl,zero_smul]
  · filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self ha))]
      with y hy
    have he : c y = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by
      change b x / 2 < b y at hy
      linarith))
    rw [he,one_smul]

variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}

variable {x : V × V}

theorem Generator.extend [FiniteDimensional ℝ V] (G : Generator q p x t) :
    ∃ S : V × V → ℝ, ContDiff ℝ ∞ S ∧
      ∀ᶠ u in 𝓝 (project q p t x), GeneratedAt q p t G.z S u := by
  obtain ⟨S,hs,he⟩ := smooth_extension (G.target.mono fun _ h => h.2.1)
  refine ⟨S,hs,?_⟩
  filter_upwards [G.target,eventually_eventually_nhds.mpr he] with u hu heu
  exact ⟨hu.1,hs.contDiffAt,hu.2.2.congr_of_eventuallyEq heu⟩

end BerryTabor.Canonical
