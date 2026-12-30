module

public import BerryTabor.CanonicalColumns

@[expose] public section


/-! # Exact two-column matrix with an explicit principal amplitude -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} {W : Window F}

open Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

namespace Window.Column
variable (C D : W.Column)

structure Product (C D : W.Column) where
  b : Actions m → ℂ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  pair : ∀ h : ℝ, 0 < h → ∀ I J, pairing F.S t C.a D.a h I J =
    ((t:ℂ)*h)^m * angularIntegral b h I J
  leading : ∀ᶠ u in 𝓝 r, b ((0,u.2,u.2),u.1) =
    W.chart.density ((0,u.2,u.2),u.1) • (conj (C.trace u) * D.trace u)

theorem product : Nonempty (Product C D) := by
  obtain ⟨b,hb,kb,hf,hg⟩ :=
    W.enlarge.transform C.smooth D.smooth C.compact D.compact C.inside D.inside
  refine ⟨b,hb,kb,hf,?_⟩
  have hc := F.target.self_of_nhds.1.2.1
  rw [F.source.self_of_nhds] at hc
  have hp := (hc.derivative t).continuousAt
  have hi : ContinuousAt (focus q p t) r :=
    continuousAt_const.prodMk_nhds (hc.1.continuousAt.prodMk_nhds hp)
  filter_upwards [hi.preimage_mem_nhds W.near,
    hp.eventually (F.opened.eventually_mem F.center),F.source] with u hx hd hz
  have hm : marker (project q p t u) ∈ W.chart.domain :=
    W.common (show (focus q p t u,focus q p t u) ∈ W.U ×ˢ W.U from ⟨hx,hx⟩)
  have hb' := hg _ hd hm
  rw [hz] at hb'
  exact hb'

end Window.Column
end BerryTabor.Canonical