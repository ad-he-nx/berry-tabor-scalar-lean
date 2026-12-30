module

public import BerryTabor.UnityLeft

@[expose] public section


/-!
# Families differing from a reference symbol on a compact set

A single jointly smooth family, equal to a fixed temperate symbol off
a common compact set, gives the model family of complete symbols after
spatial localization. This includes compactly supported families.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

open Calibration Maslov Maslov.Geometry IntegralActions
open Rare.Box (Label)
open scoped RealInnerProductSpace
variable {P : CotangentAtlas m d X I} {D : Set (E d)}
open Polar (forwardOrder loss)
variable [BorelSpace M] {T : Type*}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}

open Angular Division
variable {k : ℕ} {O : Set (E d)}


structure LeftModel (d k : ℕ) where
  ref : Plane.Spatial d
  growth : Function.HasTemperateGrowth ref.val
  val : Angular.Input d k → Left.Data d → ℂ
  smooth : ContDiff ℝ ∞ (fun w : Angular.Input d k × Left.Data d => val w.1 w.2)
  compact : ∃ K : Set (Left.Data d), IsCompact K ∧ ∀ v, tsupport (val v - ref.val) ⊆ K

namespace LeftModel
variable (B : LeftModel d k)

theorem slice_smooth (v : Angular.Input d k) : ContDiff ℝ ∞ (B.val v) :=
  B.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem foot : ∃ K : Set (E d), IsCompact K ∧
    ∀ v h x ξ, B.val v (h,x,ξ) ≠ 0 → x ∈ K := by
  obtain ⟨K,hK,hs⟩ := B.ref.foot
  obtain ⟨S,hS,ht⟩ := B.compact
  have hc : Continuous (fun w : Left.Data d => w.2.1) := continuous_snd.fst
  refine ⟨K ∪ (fun w : Left.Data d => w.2.1) '' S,hK.union (hS.image hc),?_⟩
  intro v h x ξ hn
  by_cases he : B.ref.val (h,x,ξ) = 0
  · have hh : (B.val v - B.ref.val) (h,x,ξ) ≠ 0 := by
      rwa [Pi.sub_apply,he,sub_zero]
    exact .inr ⟨(h,x,ξ),ht v (subset_closure hh),rfl⟩
  exact .inl (hs h x ξ he)

def spatial (v : Angular.Input d k) : Plane.Spatial d where
  val := B.val v
  smooth := B.slice_smooth v
  foot := by
    obtain ⟨K,hK,hs⟩ := B.foot
    exact ⟨K,hK,hs v⟩

theorem temperate (v : Angular.Input d k) :
    Function.HasTemperateGrowth (B.spatial v).val := by
  obtain ⟨K,hK,hs⟩ := B.compact
  have hc : HasCompactSupport (B.val v - B.ref.val) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs v)
  have he := hc.hasTemperateGrowth ((B.slice_smooth v).sub B.ref.smooth)
  simpa only [sub_add_cancel,spatial] using he.add B.growth

theorem localized (ρ : Plane.Cut (E d)) :
    ContDiff ℝ ∞ (fun w : Angular.Input d k × Left.Data d =>
      ((B.spatial w.1).localized ρ (B.temperate w.1)).val w.2) := by
  obtain ⟨K,hK,hs⟩ := B.compact
  let : FiniteDimensional ℝ (Angular.Input d k) := Angular.finite_input d k
  apply Plane.Spatial.localized_perturbation ρ B.temperate B.growth
  exact Plane.Spatial.LocalGrowth.of_compact
    (B.smooth.sub (B.ref.smooth.comp contDiff_snd)) hK hs

end LeftModel
end BerryTabor.Canonical.Unity
