module

public import BerryTabor.LocalCalibrationJoin
public import BerryTabor.LocalProductTest

@[expose] public section


/-!
# Measured products of calibrated configuration charts

Equality of physical covectors on two source patches recovers the
translation of angle lifts by injectivity of the action chart.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Transport Transport.Integral MeasureTheory
open scoped ContDiff

variable {d n : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
    {M X J : Type} [MeasurableSpace M] {m : Measure M} [Fintype J]
    {B : Cross.Partition m J d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {tube : Set (E d) → Set X} {phaseSpace : Base D → X}

structure Inserted {C : Configurations D ι} (c : C.Choice) (S : C.Primitive)
    (B : Cross.Partition m J d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (tube : Set (E d) → Set X) (phaseSpace : Base D → X) where
  chart : Chart c S
  W : Window chart.piece.patch
  amplitude : W.Column
  U : Source m d X
  move : ∀ j, U.Transition (B.chart j) (B.physical j)
  dom : U.domain P
  represents : ∀ x : Cover D, projectBase x ∈ C.U chart.i →
    U.physical (C.q chart.i x.val,C.p chart.i x.val) = phaseSpace (projectBase x)
  tubes : ∀ x : Cover D, ∀ L ⊆ D, IsCompact L → x.val.2 ∈ L → phaseSpace (projectBase x) ∈ tube L

namespace Inserted
variable (U V : Inserted c S B P tube phaseSpace)

def atom : Atom B P D tube where
  U := U.U
  move := U.move
  dom := U.dom
  q := C.q U.chart.i
  p := C.p U.chart.i
  r := U.chart.a.val
  t := U.chart.t
  G := U.chart.piece.patch
  W := U.W
  C := U.amplitude
  geometric L hl hc := by
    intro w hw hi
    obtain ⟨x,hx,hU⟩ := U.chart.piece.inside w hw
    rw [hx,U.represents x hU]
    have he := (U.chart.piece.patch.good w hw).1.2.2.1
    rw [hx] at he
    exact U.tubes x L hl hc (by rw [← he] at hi; exact hi)

def common (j : J) := tsupport (U.move j).c ∩ tsupport (V.move j).c

structure Transition (j : J) where
  e : OpenPartialHomeomorph (E d) (E d)
  equals : (e : E d → E d) = (U.move j).f
  inverse : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y
  covers : U.common V j ⊆ e.source
  F : E d → E d
  smooth : ContDiff ℝ ∞ F
  agrees : ∀ x ∈ U.common V j, (V.move j).f x = F ((U.move j).f x)
  identifies : ∀ x y : Cover D, projectBase x ∈ C.U U.chart.i → projectBase y ∈ C.U V.chart.i →
    F (C.q U.chart.i x.val) = C.q V.chart.i y.val →
    covector F (C.q U.chart.i x.val) (C.p V.chart.i y.val) = C.p U.chart.i x.val →
    V.U.physical (C.q V.chart.i y.val,C.p V.chart.i y.val) =
      U.U.physical (C.q U.chart.i x.val,C.p U.chart.i x.val)
  compatible : ∀ x : Cover D, projectBase x ∈ C.U U.chart.i → projectBase x ∈ C.U V.chart.i →
    F (C.q U.chart.i x.val) = C.q V.chart.i x.val →
    Change (C.q U.chart.i) (C.p U.chart.i) (C.q V.chart.i) (C.p V.chart.i) x.val F

set_option maxHeartbeats 550000 in
theorem geometry (A : Fin n → Inserted c S B P tube phaseSpace)
    (hi : Function.Injective phaseSpace)
    (hs : ∀ j i k, Nonempty ((A i).Transition (A k) j)) :
    Atom.Geometry (fun i => (A i).atom) c.offset := by
  intro j i k
  obtain ⟨T⟩ := hs j i k
  obtain ⟨ch,hch⟩ := Integral.base_chart ((A i).move j).smooth T.e T.equals T.inverse
  refine ⟨⟨ch,fun l x hx => hch l x (T.covers hx),T.F,T.smooth,T.agrees,S.S,
    (A i).chart.piece.aligned,(A k).chart.piece.aligned,
    Piece.joined (A i).chart.piece (A k).chart.piece ?_ T.compatible⟩⟩
  intro x y hx hy hq hp
  apply hi
  rw [← (A k).represents y hy,← (A i).represents x hx]
  exact T.identifies x y hx hy hq hp

end Inserted
end BerryTabor.Canonical.Calibration.Configurations
