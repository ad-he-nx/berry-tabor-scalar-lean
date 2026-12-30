module

public import BerryTabor.UnitySources

@[expose] public section


/-!
# From source data to the two uses of a localized column

The same column enters both the mixed Gram integral in the chart of
the left insertion and the common square-partition localization used
by the global matrix theorem.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}
open MeasureTheory UnitAddTorus Angular
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {U V : Source m d X}
variable {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {tube : Set (E d) → Set X}
    {H : X → ℝ} {K O : Set (E d)}
namespace Sources
variable (A : Sources C B tube)

theorem common {x : E d × E d} (hx : L.both R x) :
    ∃ y : Cover D, y.val = x ∧ projectBase y ∈ C.U L.chart.i ∧ projectBase y ∈ C.U R.chart.i := by
  obtain ⟨hl,k,hr⟩ := hx
  let y : Cover D := ⟨x,L.inside hl⟩
  have hh := R.chart.piece.domain (x := shift k y) hr
  rw [projectBase_shift] at hh
  exact ⟨y,rfl,L.chart.piece.domain hl,hh⟩

def connection (L R : Site c S) : Connection L R where
  F := (A.read L.chart.i R.chart.i).f
  smooth := (A.read L.chart.i R.chart.i).smooth
  same x hx y hy hq hp := by
    let x' : Cover D := ⟨x,L.inside hx⟩
    let y' : Cover D := ⟨y,R.inside hy⟩
    have hl := L.chart.piece.domain (x := x') hx
    have hr := R.chart.piece.domain (x := y') hy
    have he := A.identifies hl hr hq hp
    rw [A.represents _ _ hl,A.represents _ _ hr] at he
    exact congrArg Subtype.val (A.injective he)
  change x hx := by
    obtain ⟨y,rfl,hl,hr⟩ := common hx
    exact A.change hl hr

def channel (L R : Site c S) :
    Channel L R (A.src L.chart.i) (A.src R.chart.i) where
  conn := A.connection L R
  base := A.base L.chart.i
  covers := A.covers L.chart.i
  left := A.read L.chart.i L.chart.i
  right := A.read L.chart.i R.chart.i
  identity := A.identity _
  coord := rfl
  jac x hx := by
    obtain ⟨y,rfl,hl,hr⟩ := common hx
    change conj ((A.read _ _).c (C.q L.chart.i y.val)) *
      (A.read _ _).c (C.q L.chart.i y.val) = _
    rw [A.left_unit hl,map_one,one_mul,A.half _ _ y hl hr]
    rfl

variable (hd : ∀ i, (A.src i).domain P)

def inserted (p : Panel c S) (hd : ∀ i, (A.src i).domain P) :
    Inserted c S B P tube A.phaseSpace where
  chart := p.site.chart
  W := p.site.W
  amplitude := p.amplitude
  U := A.src p.site.chart.i
  move := A.move p.site.chart.i
  dom := hd _
  represents := A.represents _
  tubes := A.tubes

theorem transitions (p q : Panel c S) (k : J) :
    Nonempty ((A.inserted p hd).Transition (A.inserted q hd) k) := by
  obtain ⟨e,he,hs,hc⟩ := A.inverse p.site.chart.i k
  exact ⟨⟨e,he,hs,fun _ h => hc h.1,(A.read p.site.chart.i q.site.chart.i).f,
    (A.read _ _).smooth,A.cocycle _ _ _,fun _ _ hi hj hq hp => A.identifies hi hj hq hp,
    fun _ hi hj _ => A.change hi hj⟩⟩

variable {n : ℕ}

theorem geometry (f : Fin n → Panel c S) :
    Atom.Geometry (fun i => (A.inserted (f i) hd).atom) c.offset :=
  Inserted.geometry (fun i => A.inserted (f i) hd) A.injective
    (fun j i k => A.transitions hd (f i) (f k) j)

end Sources
end BerryTabor.Canonical.Unity
