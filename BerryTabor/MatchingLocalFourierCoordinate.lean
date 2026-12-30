module

public import BerryTabor.MatchingLocalFourierCover
public import BerryTabor.MatchingLocalFourierRefine

@[expose] public section


/-!
# Measured configuration coordinates and cotangent lifts

A coordinate patch is written in an open subset of the unit torus.
The inverse is smooth on its Euclidean lift. Change of variables on
configuration uses the density amplitude and on the cotangent fibers
uses ordinary Liouville volume.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instCoordinateCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instCoordinateProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}


structure Coordinate (m : Measure M) (π : X → M) (μ : Measure X) (d : ℕ)
    [ChartedSpace (Model d) M] extends HalfDensityMap m (volume : Measure (Angle d)) where
  open_domain : IsOpen domain
  open_image : IsOpen image
  toChart : M → Angle d
  chart_measurable : Measurable toChart
  chart_continuous : ContinuousOn toChart image
  maps : MapsTo toChart image domain
  inverse : LeftInvOn toChart fromChart domain
  right : RightInvOn toChart fromChart image
  from_continuous : ContinuousOn fromChart domain
  from_maps : MapsTo fromChart domain image
  smooth : ContMDiffOn 𝓘(ℝ,Point d) 𝓘(ℝ,Model d) ∞
    (fromChart ∘ project) (project ⁻¹' domain)
  phase : Angle d × Point d → X
  momentum : X → Point d
  momentum_measurable : Measurable momentum
  base_eq : ∀ t ∈ domain, ∀ ξ, π (phase (t,ξ)) = fromChart t
  mom_eq : ∀ t ∈ domain, ∀ ξ, momentum (phase (t,ξ)) = ξ
  phase_change : MeasurePreserving phase
    (((volume : Measure (Angle d)).restrict domain).prod volume)
    (μ.restrict (π ⁻¹' image))
  cover : ∀ x, π x ∈ image → ∃ t ∈ domain, phase (t,momentum x) = x

namespace Coordinate
variable (A : Coordinate m π μ d)

def channel (χ : SquareCut M) (hs : tsupport χ.val ⊆ A.image) :
    BaseChannel m (volume : Measure (Angle d)) where
  toHalfDensityMap := A.toHalfDensityMap
  domain_measurable := A.open_domain.measurableSet
  χ := χ
  outside _ hx := notMem_support.mp fun h => hx (hs (subset_tsupport _ h))

def localize (χ : SquareCut M) (hs : tsupport χ.val ⊆ A.image) :
    SquareCut (Angle d) := (A.channel χ hs).localCut

theorem localize_eq (χ : SquareCut M) (hs : tsupport χ.val ⊆ A.image)
    (t : Angle d) (ht : t ∈ A.domain) :
    (A.localize χ hs).val t = χ.val (A.fromChart t) :=
  indicator_of_mem ht _

theorem contained [CompactSpace M] (χ : SquareCut M) (hs : tsupport χ.val ⊆ A.image) :
    tsupport (A.localize χ hs).val ⊆ A.toChart '' tsupport χ.val := by
  apply closure_minimal _ (((isClosed_tsupport χ.val).isCompact.image_of_continuousOn
    (A.chart_continuous.mono hs)).isClosed)
  intro t ht
  have hd : t ∈ A.domain := by
    by_contra hn
    exact ht (indicator_of_notMem hn _)
  refine ⟨A.fromChart t,subset_tsupport _ ?_,A.inverse hd⟩
  rw [mem_support,← A.localize_eq χ hs t hd]
  exact ht

theorem supported [CompactSpace M] (χ : SquareCut M) (hs : tsupport χ.val ⊆ A.image) :
    tsupport (A.localize χ hs).val ⊆ A.domain :=
  (A.contained χ hs).trans (image_subset_iff.mpr (A.maps.mono_left hs))

theorem localize_smooth [CompactSpace M] (χ : SquareCut M) (hs : tsupport χ.val ⊆ A.image)
    (hc : ContMDiff 𝓘(ℝ,Model d) 𝓘(ℝ) ∞ χ.val) :
    ContDiff ℝ ∞ ((A.localize χ hs).val ∘ project) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : project y ∈ A.domain
  · have hd : project ⁻¹' A.domain ∈ 𝓝 y :=
      (project_continuous d).continuousAt (A.open_domain.mem_nhds hy)
    apply (contMDiffAt_iff_contDiffAt.mp
      ((hc _).comp y (A.smooth.contMDiffAt hd))).congr_of_eventuallyEq
    exact eventually_of_mem hd fun z hz => A.localize_eq χ hs (project z) hz
  have hn := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (A.supported χ hs h))
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (hn.comp_tendsto (project_continuous d).continuousAt)

theorem localize_nested [CompactSpace M] (χ ψ : SquareCut M) (hs : tsupport χ.val ⊆ A.image)
    (ht : tsupport ψ.val ⊆ A.image) (h1 : ∀ x ∈ tsupport χ.val, ψ.val =ᶠ[𝓝 x] 1) :
    ∀ t ∈ tsupport (A.localize χ hs).val, (A.localize ψ ht).val =ᶠ[𝓝 t] 1 := by
  intro t hh
  have hd := A.supported χ hs hh
  obtain ⟨x,hx,he⟩ := A.contained χ hs hh
  have hy : A.fromChart t = x := he ▸ A.right (hs hx)
  have hc := A.from_continuous.continuousAt (A.open_domain.mem_nhds hd)
  have hm : ψ.val ∘ A.fromChart =ᶠ[𝓝 t] 1 :=
    (h1 (A.fromChart t) (hy.symm ▸ hx)).comp_tendsto hc
  exact EventuallyEq.trans (eventually_of_mem (A.open_domain.mem_nhds hd)
    fun z hz => A.localize_eq ψ ht z hz) hm

end Coordinate
end BerryTabor.Toroidal.FourierLocal
