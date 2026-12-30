module

public import BerryTabor.JetResponse

@[expose] public section


/-! # Exact conditional exposure for a local lower symbol -/
noncomputable section
namespace BerryTabor.Jet
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (point active I Q)
open Cube (Other)

variable {d : ℕ} (T : Rule d) (H : Point d → ℝ) (N : ℕ) {h : ℝ}

def eval (z : Other d h) (q : Q d h) (x : Point d) (v : CoeffVector d) :=
  Cube.affineLevel H N z q x v + h *
    cut (response T H N (freeze _ z) h (Rare.Scale.A (Cube.weight d N) h)
      q.val.2.center) x (vec v)

lemma measurable_eval (hs : ContDiff ℝ ∞ H) (q : Q d h) (x : Point d) :
    Measurable fun w : Other d h × CoeffVector d => eval T H N w.1 q x w.2 := by
  let A := Rare.Scale.A (Cube.weight d N) h
  have hr := response_family T N hs (t := fun _ => h) (A := fun _ => A)
    (c := fun _ => q.val.2.center) (continuous_freeze (selected d {0} (dyadicScale h)))
    continuous_const continuous_const continuous_const
  have hc : Continuous fun w : Other d h × CoeffVector d => (w.1,x,vec w.2) :=
    continuous_fst.prodMk (continuous_const.prodMk (vec_continuous.comp continuous_snd))
  have hm := (hr.continuous.comp hc).measurable
  unfold eval cut
  by_cases hx : x ∈ core 0 1
  · simp only [indicator_of_mem hx]
    exact (Cube.affineLevel_measurable H N q x).add (hm.const_mul h)
  · simp only [indicator_of_notMem hx,mul_zero,add_zero]
    exact Cube.affineLevel_measurable H N q x


def exposure (hH : ContDiff ℝ ∞ H) (h : ℝ) (u : Shift d) : Exposure (draws d) :=
  expose (V := fun _ : Index d => CoeffVector d) (fun _ => vectorLaw d)
    (selected d {0} (dyadicScale h)) (fun _ => active h u)
    (by intro q i; by_cases hi : i ∈ active h u q <;> simp [hi])
    (fun z q i => eval T H N z q (point h u i))
    (fun q i => measurable_eval T H N hH q (point h u i))

abbrev model (hH : ContDiff ℝ ∞ H) (ξ : Draw d) (h : ℝ) (u : Shift d) :=
  (exposure T H N hH h u).realized ξ

lemma model_level (hH : ContDiff ℝ ∞ H) (ξ : Draw d) (u : Shift d) (q : Q d h)
    (i : I d h) (v : CoeffVector d) :
    (model T H N hH ξ h u).level q i v = level T H N ξ h q (point h u i) v := rfl

end BerryTabor.Jet

