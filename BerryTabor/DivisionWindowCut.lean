module

public import BerryTabor.DivisionSeparation

@[expose] public section


/-! # Spatial cutoffs in the original configuration space -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m}

def baseCut (A : Coordinate m π μ d) (f : SquareCut (Angle d)) : SquareCut M where
  val := A.image.indicator (f.val ∘ A.toChart)
  measurable := (f.measurable.comp A.chart_measurable).indicator A.image_measurable
  bound x := by
    by_cases h : x ∈ A.image
    · rw [indicator_of_mem h]; exact f.bound _
    rw [indicator_of_notMem h,abs_zero]; exact zero_le_one

theorem baseCut_apply (f : SquareCut (Angle d)) {t : Angle d} (ht : t ∈ A.domain) :
    (A.baseCut f).val (A.fromChart t) = f.val t := by
  change A.image.indicator (f.val ∘ A.toChart) (A.fromChart t) = _
  rw [indicator_of_mem (A.from_maps ht),comp_apply,A.inverse ht]

def baseSupport (A : Coordinate m π μ d) (f : SquareCut (Angle d)) :=
  A.fromChart '' tsupport f.val

theorem LocalCut.compact (hf : A.LocalCut f) : IsCompact (A.baseSupport f) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn (A.from_continuous.mono hf.2)

theorem baseCut_zero {x : M} (hx : x ∉ A.baseSupport f) : (A.baseCut f).val x = 0 := by
  by_cases he : x ∈ A.image
  · rw [← A.right he,baseCut_apply f (A.maps he)]
    exact image_eq_zero_of_notMem_tsupport (fun hz => hx ⟨_,hz,A.right he⟩)
  · exact indicator_of_notMem he _

theorem LocalCut.continuous [T2Space M] (hf : A.LocalCut f) :
    Continuous (A.baseCut f).val := by
  have hc : Continuous f.val :=
    (((project_open d).isQuotientMap (project_continuous d)
      (project_surjective d)).continuous_iff.mpr hf.1.continuous)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ A.baseSupport f
  · obtain ⟨t,ht,rfl⟩ := hx
    have hu := A.open_image.mem_nhds (A.from_maps (hf.2 ht))
    apply (hc.continuousAt.comp (A.chart_continuous.continuousAt hu)).congr_of_eventuallyEq
    exact eventually_of_mem hu fun z hz => indicator_of_mem hz _
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    exact eventually_of_mem (hf.compact.isClosed.isOpen_compl.mem_nhds hx)
      fun z hz => baseCut_zero hz

theorem LocalCut.separate (hf : A.LocalCut f)
    (hn : ∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) :
    Disjoint (A.baseSupport f) (tsupport (fun x => 1 - (A.baseCut g).val x)) := by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hu := A.open_image.mem_nhds (A.from_maps (hf.2 ht))
  have he := (A.chart_continuous.continuousAt hu).tendsto
  rw [A.inverse (hf.2 ht)] at he
  filter_upwards [hu,he.eventually (hn t ht)] with z hz h
  change (1:ℝ) - A.image.indicator (g.val ∘ A.toChart) z = 0
  rw [indicator_of_mem hz,comp_apply,h]
  simp

end BerryTabor.Toroidal.FourierLocal.Coordinate
