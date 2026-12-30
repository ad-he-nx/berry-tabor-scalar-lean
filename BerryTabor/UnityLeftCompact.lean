module

public import BerryTabor.UnityLeftLocal

@[expose] public section


/-! # A compact family of test symbols is sufficient -/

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


namespace LeftModel

def blank (d : ℕ) : Plane.Spatial d where
  val := 0
  smooth := contDiff_const
  foot := ⟨∅,isCompact_empty,fun _ _ _ h => (h rfl).elim⟩

theorem blank_growth (d : ℕ) : Function.HasTemperateGrowth (blank d).val := by
  change Function.HasTemperateGrowth (fun _ : Left.Data d => (0:ℂ))
  exact Function.HasTemperateGrowth.const (0 : ℂ)

theorem sub_blank (f : Left.Data d → ℂ) : f - (blank d).val = f := sub_zero f

def ofCompact (β : Angular.Input d k → Left.Data d → ℂ)
    (hs : ContDiff ℝ ∞ (fun w : Angular.Input d k × Left.Data d => β w.1 w.2))
    (hc : ∃ K : Set (Left.Data d), IsCompact K ∧ ∀ v, tsupport (β v) ⊆ K) :
    LeftModel d k where
  ref := blank d
  growth := blank_growth d
  val := β
  smooth := hs
  compact := by
    obtain ⟨K,hK,hs⟩ := hc
    exact ⟨K,hK,fun v => by
      rw [sub_blank]
      exact hs v⟩

end LeftModel

namespace LeftSymbols
variable (Z : LeftSymbols P Q H) (A : ActionCoordinates P D)

theorem local_of_compact
    (h : ∀ W : ChartWindow P, ∃ β : Angular.Input d k → Left.Data d → ℂ,
      ContDiff ℝ ∞ (fun w : Angular.Input d k × Left.Data d => β w.1 w.2) ∧
      (∃ K : Set (Left.Data d), IsCompact K ∧ ∀ v, tsupport (β v) ⊆ K) ∧
      ∀ t (e : E d → ℝ), Leaves A.tube O (H t) e →
        ∀ x ∈ O, ∀ w : E d × E d, w.1 ∈ W.O → P.physical W.i w ∈ A.tube {x} →
          Flat (2*(2*forwardOrder d))
            (β (jet k (fun _ => e) () x) - (Z.σ W t).val) (0,w)) :
    Z.Local A O k := by
  intro W
  obtain ⟨β,hs,hc,hβ⟩ := h W
  exact ⟨LeftModel.ofCompact β hs hc,hβ⟩

end LeftSymbols
end BerryTabor.Canonical.Unity
