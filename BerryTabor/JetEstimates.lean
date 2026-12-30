module

public import BerryTabor.JetLocal
public import BerryTabor.RareJetData
public import BerryTabor.MatchingJet

@[expose] public section


/-! # Uniform C² bounds for all draws, redraws, sizes and centers -/
noncomputable section
namespace BerryTabor.Jet
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (Q)
open Cube (proposed weight)

variable {d n : ℕ}

theorem estimates (T : Rule d) (H : Point d → ℝ) (N : ℕ) (hs : ContDiff ℝ ∞ H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ξ, ∀ q : Q d h, Bounds (Rq T H N ξ h q) D := by
  let Z := Draw d × unitInterval × unitInterval × ↥(Metric.closedBall (0 : Point d) 1)
  let f := fun z : Z => response T H N z.1 z.2.1.val z.2.2.1.val z.2.2.2.val
  have hf : Cube.Family f := response_family T N hs (ξ := fun z : Z => z.1)
    (t := fun z => z.2.1.val) (A := fun z => z.2.2.1.val) (c := fun z => z.2.2.2.val)
    continuous_fst (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨D,hD,hb⟩ := bounds hf.smooth hf.joint
  refine ⟨D,hD,?_⟩
  filter_upwards [Rare.Box.UnitGrid.eventually_valid (Cube.weight_pos d N) D,
    Rare.Scale.band] with h r hh
  intro ξ q
  have hc : q.val.2.center ∈ Metric.closedBall (0 : Point d) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (q.val.2.bounds i).2.2
  have ha : 0 < Rare.Scale.A (weight d N) h :=
    mul_pos (Cube.weight_pos d N) (amplitude_pos _)
  exact hb (freeze (selected d {0} (dyadicScale h)) (rest _ ξ),
    ⟨h,hh.1.le,hh.2.1⟩,⟨_,ha.le,r.amp⟩,⟨_,hc⟩)

end BerryTabor.Jet
