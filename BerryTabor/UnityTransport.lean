module

public import BerryTabor.UnityPartial

@[expose] public section


/-! # Exact chart transport for the constructed channels -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

namespace Rack
variable {P : CotangentAtlas m d X I} [Fintype J] (R : Rack P J)

namespace Cut
variable {R} {i j : J} (C : R.Cut i) (D : R.Cut j) [BorelSpace M]


variable [CompactSpace M] (F : R.Extension i j)

theorem near {x : E d} (hx : x ∈ tsupport (C.weight D)) :
    F.f =ᶠ[𝓝 x] R.transition i j := by
  obtain ⟨ht,hu⟩ := C.position D hx
  simpa only [(R.chart i).e.right_inv ht] using F.agrees _ hu

theorem compatible : Compatible C.source.physical D.source.physical F.f (C.weight D) := by
  intro x hx ξ
  have he := C.near D F hx
  have hs : x ∈ (R.transition i j).source := (F.along C D hx).1
  unfold covector
  rw [he.fderiv_eq (𝕜 := ℝ),he.eq_of_nhds]
  exact P.covariant (R.cover.label i) (R.cover.label j) x hs ξ

def measure : D.source.Transition C.channel C.source.physical where
  f := F.f
  c := C.weight D
  smooth := F.smooth
  regular := C.regular D
  compact := C.compact D
  compatible := C.compatible D F
  density := .of_forall fun _ => rfl
  agrees := .of_forall fun _ hx => (C.near D F (subset_closure hx)).eq_of_nhds.symm

theorem chain {k : J} (G : R.Cut k) (U : R.Extension k i) (V : R.Extension k j)
    {x : E d} (hx : x ∈ tsupport (G.weight C) ∩ tsupport (G.weight D)) :
    V.f x = F.f (U.f x) := by
  obtain ⟨ht,hu⟩ := G.position C hx.1
  have hv := (G.position D hx.2).2
  have ha := U.at_point hu
  have hb := V.at_point hv
  rw [(R.chart k).e.right_inv ht] at ha hb
  rw [ha,hb,F.at_point ⟨hu.2,hv.2⟩]

end Cut

variable [BorelSpace M]

def partition : Cross.Partition m J d X where
  chart i := (R.test i).channel
  square := R.pair.sum
  physical i := P.physical (R.cover.label i)

end Rack
end BerryTabor.Canonical.Unity
