module

public import BerryTabor.CanonicalGram

@[expose] public section


/-! # A common chart for columns before and after a local operator -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} (W : Window F)


namespace Window

def enlarge : Window F where
  chart := W.chart
  U := {u | ∃ x, (u.1,x,u.2.2) ∈ W.U}
  near := mem_of_superset W.near (fun u hu => ⟨u.2.1,hu⟩)
  inside u hu := by
    obtain ⟨x,hx⟩ := hu
    exact W.inside (u.1,x,u.2.2) hx
  common := by
    rintro ⟨u,v⟩ ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have hm := W.common (show ((u.1,x,u.2.2),v.1,y,v.2.2) ∈ W.U ×ˢ W.U from ⟨hx,hy⟩)
    exact hm

structure Column (W : Window F) where
  a : Input m → ℂ
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  inside : tsupport a ⊆ W.enlarge.U

namespace Column

variable {W : Window F} (C D : W.Column)

def trace (u : E m × E m) := C.a (focus q p t u)

def normalized : Prop := ∀ᶠ u in 𝓝 r,
  W.chart.density ((0,u.2,u.2),u.1) • (conj (C.trace u) * C.trace u) = 1

def A (θ : Toroidal.Offset m) := operator F.smooth C.smooth C.compact t θ

end Column

theorem choose : ∃ C : W.Column, C.normalized := by
  obtain ⟨a,ha,ka,sa,he⟩ := W.unit_amplitude
  refine ⟨⟨a,ha,ka,fun u hu => ⟨u.2.1,sa hu⟩⟩,?_⟩
  unfold Column.normalized
  have hc := F.target.self_of_nhds.1.2.1
  rw [F.source.self_of_nhds] at hc
  have hp := (hc.derivative t).continuousAt
  have hi : ContinuousAt (focus q p t) r :=
    continuousAt_const.prodMk_nhds (hc.1.continuousAt.prodMk_nhds hp)
  filter_upwards [hi.eventually he,
    hp.eventually (F.opened.eventually_mem F.center),F.source] with u hu hd hz
  have heq : W.di (focus q p t u) = ((0,u.2,u.2),u.1) := by
    change W.chart.e (marker (project q p t u)) = _
    rw [W.chart.eqn,Fiber.total,angle_first (F.good _ hd),hz]
    rfl
  rw [heq] at hu
  exact hu

end Window
end BerryTabor.Canonical