module

public import BerryTabor.CubePrincipal
public import BerryTabor.ConcentrationUnitGeometry

@[expose] public section


/-! # The exposed variables of the unit cube

The same infinite draw underlies every h and every lattice shift.
Within each retained cell the energy is the frozen background plus
the affine summand of that cell.
-/
noncomputable section
namespace BerryTabor.Cube
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (Q I point active Ready lo side)

variable {d : ℕ} (H : Point d → ℝ) (N : ℕ) {h : ℝ}

def weight (d N : ℕ) : ℝ := (atlas d).weight N (dyadic N) 0

lemma weight_pos (d N : ℕ) : 0 < weight d N := (atlas d).weight_pos N (dyadic_pos N) 0

abbrev Other (d : ℕ) (h : ℝ) := Rest (selected d {0} (dyadicScale h))

def affineLevel (z : Other d h) (q : Q d h) (x : Point d) (v : CoeffVector d) : ℝ :=
  proposed H N (freeze _ z) x +
    Rare.Scale.A (weight d N) h * (chart d).affine q.val.2 v x

lemma affineLevel_measurable (q : Q d h) (x : Point d) :
    Measurable fun w : Other d h × CoeffVector d => affineLevel H N w.1 q x w.2 := by
  have ha : Continuous fun w : Other d h × CoeffVector d =>
      (chart d).affine q.val.2 w.2 x := by
    unfold Chart.affine
    fun_prop
  have hb : Continuous fun w : Other d h × CoeffVector d =>
      proposed H N (freeze _ w.1) x :=
    by
      have hj := ((atlas d).series N (dyadic_pos N)).joint_eval
      have hk : Continuous (fun w : Other d h × CoeffVector d => (freeze _ w.1,x)) :=
        ((continuous_freeze (selected d {0} (dyadicScale h))).comp continuous_fst).prodMk
          continuous_const
      have hl := (hj.comp hk).const_add (H x)
      simp only [Function.comp_def] at hl
      unfold proposed Atlas.probe
      exact hl
  have hc := (hb.add (ha.const_mul (Rare.Scale.A (weight d N) h))).measurable
  exact hc

def exposure (h : ℝ) (u : Shift d) : Exposure (draws d) :=
  expose (V := fun _ : Index d => CoeffVector d) (fun _ => vectorLaw d)
    (selected d {0} (dyadicScale h)) (fun _ => active h u)
    (by intro q i; by_cases hi : i ∈ active h u q <;> simp [hi])
    (fun z q i => affineLevel H N z q (point h u i))
    (fun q i => affineLevel_measurable H N q (point h u i))


lemma on_core (r : Ready h) (ξ : Draw d) (q : Q d h) {x : Point d}
    (hx : x ∈ core (lo q) (side h)) :
    proposed H N ξ x = affineLevel H N (rest _ ξ) q x (ξ q.val) := by
  have hc : (atlas d).IsolatedCore q x := by
    refine ⟨Rare.Box.UnitGrid.chart_core r.pos (C := chart d)
      (fun _ hx => one hx) (fun _ hx => coord hx) q x hx,?_⟩
    intro w hw
    exact (hw ((Rare.Box.UnitGrid.chart w).trans (Rare.Box.UnitGrid.chart q).symm)).elim
  have he := ((atlas d).local_affine N (dyadic_pos N) (le_trans (by decide : 2 ≤ 4) r.scale)
    hc ξ).eq_of_nhds
  unfold affineLevel proposed Atlas.probe Rare.Scale.A weight
  rw [he,← add_assoc, Rare.Box.UnitGrid.chart q]
  rfl

def kept (f : Point d → ℝ) (h : ℝ) (u : Shift d) : Spectrum where
  Label := Σ q, { i // i ∈ active h u q }
  finite := inferInstance
  level x := f (point h u x.2.val)

lemma sample (r : Ready h) (ξ : Draw d) (u : Shift d) :
    (exposure H N h u).sample ξ = kept (proposed H N ξ) h u := by
  let L := Σ q, { i // i ∈ active h u q }
  have he : (fun x : L =>
      affineLevel H N (rest _ ξ) x.1 (point h u x.2.val) (ξ x.1.val)) =
      (fun x : L => proposed H N ξ (point h u x.2.val)) := by
    funext x
    exact (on_core H N r ξ x.1 (Rare.Box.UnitGrid.mem_active.mp x.2.property)).symm
  exact congrArg (fun f => Spectrum.mk L inferInstance f) he

end BerryTabor.Cube

