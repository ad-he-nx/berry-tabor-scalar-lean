module

public import BerryTabor.CanonicalUnitAmplitude

@[expose] public section


/-! # A normalized graph amplitude at every point of a local symplectic change -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} (W : Window F)


theorem Patch.normalized (F : Patch q p r t) :
    ∃ (a : Input m → ℂ) (b : Actions m → ℂ),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ u ∈ tsupport a, u.2.2 ∈ F.D) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ h : ℝ, 0 < h → ∀ I J, pairing F.S t a a h I J =
        ((t:ℂ)*h)^m * angularIntegral b h I J) ∧
      (∀ᶠ u in 𝓝 r, b ((0,u.2,u.2),u.1) = 1) := by
  obtain ⟨W⟩ := F.window
  obtain ⟨a,ha,ka,sa,he⟩ := W.unit_amplitude
  obtain ⟨b,hb,kb,hf,hg⟩ := W.transform ha ha ka ka sa sa
  refine ⟨a,b,ha,ka,fun _ hu => W.inside _ (sa hu),hb,kb,hf,?_⟩
  have hc := F.target.self_of_nhds.1.2.1
  rw [F.source.self_of_nhds] at hc
  have hp := (hc.derivative t).continuousAt
  have hi : ContinuousAt (focus q p t) r :=
    continuousAt_const.prodMk_nhds (hc.1.continuousAt.prodMk_nhds hp)
  filter_upwards [hi.eventually he, hi.preimage_mem_nhds W.near,
    hp.eventually (F.opened.eventually_mem F.center),F.source] with u hu hx hd hz
  have hm : marker (project q p t u) ∈ W.chart.domain :=
    W.common (show (focus q p t u,focus q p t u) ∈ W.U ×ˢ W.U from ⟨hx,hx⟩)
  have heq : W.di (focus q p t u) = ((0,u.2,u.2),u.1) := by
    change W.chart.e (marker (project q p t u)) = _
    rw [W.chart.eqn,Fiber.total,angle_first (F.good _ hd),hz]
    rfl
  have hb' := hg _ hd hm
  rw [hz] at hb'
  rw [heq] at hu
  exact hb'.trans hu

end BerryTabor.Canonical
