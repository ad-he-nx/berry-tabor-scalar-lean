module

public import BerryTabor.UnityLeftModel

@[expose] public section


/-!
# Transport of physical symbol locality through left quantization

Only the jets of the Kohn–Nirenberg symbol enter the hypothesis.
Averaging against the modulated input cutoff preserves the required
vanishing order, including derivatives in the semiclassical parameter.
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


namespace LeftSymbols
variable (Z : LeftSymbols P Q H) (A : ActionCoordinates P D)

def Local (O : Set (E d)) (k : ℕ) :=
  ∀ W : ChartWindow P, ∃ B : LeftModel d k,
    ∀ t (e : E d → ℝ), Leaves A.tube O (H t) e →
      ∀ x ∈ O, ∀ w : E d × E d, w.1 ∈ W.O → P.physical W.i w ∈ A.tube {x} →
        Flat (2*(2*forwardOrder d))
          (B.val (jet k (fun _ => e) () x) - (Z.σ W t).val) (0,w)

def models (W : ChartWindow P) (B : LeftModel d k) :
    Models (Z.collars.formula W) k where
  model v := (B.spatial v).localized W.ρ (B.temperate v)
  smooth := B.localized W.ρ
  compact := by
    obtain ⟨K,hK,_,hs⟩ := Z.collars.support W
    obtain ⟨S,hS,hb⟩ := B.foot
    refine ⟨K ∪ S,hK.union hS,?_⟩
    intro h x ξ hx
    refine ⟨fun t => ?_,fun v => ?_⟩
    · by_contra hn
      exact hx (.inl (hs t h x ξ hn))
    · by_contra hn
      exact hx (.inr (localized_support W.ρ (B.temperate v) (hb v) h x ξ hn))

theorem collar_local (h : Z.Local A O k) : Z.collars.Local A O k := by
  intro W
  obtain ⟨B,hB⟩ := h W
  refine ⟨Z.models W B,?_⟩
  intro t e he x hx w hw hy
  exact Plane.Spatial.localized_flat W.ρ (B.temperate (jet k (fun _ => e) () x))
    (Z.law W t).growth (hB t e he x hx w hw hy)

variable [Fintype J] [CompactSpace M] [NeZero d] (R : Rack P J)

theorem jets (h : Z.Local A O k) : Nonempty ((Z.collars.family R A).Jets O k) :=
  Z.collars.jets A R (Z.collar_local A h)

theorem uniform [Nonempty T] (ho : IsOpen O) (h : Z.Local A O k)
    (F : Selection (A.configured R) O O) :
    ∃ g : OpenPrescription O 0, ∃ p : OpenPrescription O k, ∀ t (e : E d → ℝ),
      Leaves A.tube O (H t) e →
        (F.patch ((Z.collars.family R A).op t)).physical.Checks e g p :=
  Z.collars.uniform A R ho (Z.collar_local A h) F

end LeftSymbols
end BerryTabor.Canonical.Unity
