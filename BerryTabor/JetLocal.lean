module

public import BerryTabor.JetExposure

@[expose] public section


/-! # Exact equality at a retained site, including the full lower symbol -/
noncomputable section
namespace BerryTabor.Jet
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (point active I Q Ready lo side)
open Cube (proposed weight redraw)

variable {d : ℕ} (T : Rule d) (H : Point d → ℝ) (N : ℕ) {h : ℝ}

lemma germ (r : Ready h) (ξ : Draw d) (q : Q d h) {x : Point d}
    (hx : x ∈ core (lo q) (side h)) :
    proposed H N ξ =ᶠ[𝓝 x] change
      (proposed H N (freeze (selected d {0} (dyadicScale h)) (rest _ ξ)))
      (Rare.Scale.A (weight d N) h) q.val.2.center (vec (ξ q.val)) := by
  have hc : (Cube.atlas d).IsolatedCore q x := by
    refine ⟨Rare.Box.UnitGrid.chart_core r.pos (C := Cube.chart d)
      (fun _ hx => Cube.one hx) (fun _ hx => Cube.coord hx) q x hx,?_⟩
    intro w hw
    exact (hw ((Rare.Box.UnitGrid.chart w).trans (Rare.Box.UnitGrid.chart q).symm)).elim
  have he := (Cube.atlas d).local_affine N (dyadic_pos N) (le_trans (by decide : 2 ≤ 4) r.scale)
    hc ξ
  filter_upwards [he,Cube.one (Rare.Box.UnitGrid.subset r.pos q hx)] with y hy hb
  have hi (i : Fin d) : (Cube.chart d).coord i y = y i := by
    change (Cube.chart d).ψ y * y i = y i
    rw [hb,one_mul]
  unfold proposed Atlas.probe change Rare.Scale.A Cube.weight
  rw [hy,← add_assoc, Rare.Box.UnitGrid.chart q]
  simp only [Cube.atlas,Chart.affine,affine,vec,hi]


lemma at_site (r : Ready h) (ξ : Draw d) (q : Q d h) {x : Point d}
    (hx : x ∈ core (lo q) (side h)) :
    T.symbol (proposed H N ξ) h x = level T H N ξ h q x (ξ q.val) := by
  unfold Rule.symbol level Rq cut
  rw [Cube.on_core H N r ξ q hx,indicator_of_mem (Rare.Box.UnitGrid.subset r.pos q hx),
    T.germ (germ H N r ξ q hx)]
  rfl

lemma redraw_level (ξ : Draw d) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ q : Q d h, ∀ x ∈ core (lo q) (side h), ∀ v,
    T.symbol (proposed H N (redraw h ξ v)) h x = level T H N ξ h q x (v q) := by
  filter_upwards [Rare.Box.UnitGrid.eventually_ready] with h r
  intro q x hx v
  rw [at_site T H N r _ _ hx,Cube.redraw_apply]
  unfold level Rq
  rw [Cube.rest_redraw]

end BerryTabor.Jet

