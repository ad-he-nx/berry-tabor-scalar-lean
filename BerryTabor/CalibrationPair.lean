module

public import BerryTabor.CalibrationPiece

@[expose] public section


/-!
# Intersections of independently centered pieces

An intersection modulo the angle lattice supplies a nonlinear physical
change and a genuine Transport.Overlap with the same primitive. The
constant factors chosen before localization give the correct comparison
on every such intersection.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Transport Transport.Inertia
open PhaseBridge (recenterAt)
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate RealInnerProductSpace

variable {d : ℕ} {D : Set (E d)} {J : Type*} {C : Configurations D J}

def Choice.sampled (c : C.Choice) (I : E d) (h : ℝ) : Prop :=
  ∃ z : Label d, I = h • ((integerAction d z : E d) + twistVector c.lift.index)

theorem Choice.cancel (c : C.Choice) (k : Label d) {I : E d} {h : ℝ} (hh : 0 < h)
    (hi : c.sampled I h) :
    PhaseBridge.oscillation h (⟪I,latticeMap d k⟫ + 0) * (c.lift.holonomy k : ℂ) = 1 := by
  obtain ⟨z,rfl⟩ := hi
  simpa only [add_zero,zero_add,Complex.ofReal_zero,mul_zero,zero_div,Complex.exp_zero]
    using! cancels c.lift h hh.ne' z k 0

variable {c : C.Choice} {S : C.Primitive} {i j : J} {a b : Cover D} {t s : ℝ}
    (L : Piece c S i a t) (R : Piece c S j b s)

structure Pair where
  x : Cover D
  k : Label d
  u : E d × E d
  v : E d × E d
  hu : u ∈ L.patch.D
  hv : v ∈ R.patch.D
  hl : L.patch.z u = x.val
  hr : R.patch.z v = (shift k x).val
  F : E d → E d
  change : Change (C.q i) (C.p i) (C.q j) (C.p j) x.val F

theorem pair_at {x : Cover D} {k : Label d} (hl : x.val ∈ L.source)
    (hr : (shift k x).val ∈ R.source) : ∃ T : Pair L R, T.x = x ∧ T.k = k := by
  have hj := R.domain hr
  rw [projectBase_shift] at hj
  obtain ⟨F,hF⟩ := C.change i j x (L.domain hl) hj
  obtain ⟨u,hu,hx⟩ := hl
  obtain ⟨v,hv,hy⟩ := hr
  exact ⟨⟨x,k,u,v,hu,hv,hx,hy,F,hF⟩,rfl,rfl⟩

namespace Pair
variable {L R} (T : Pair L R)

theorem right_domain : projectBase T.x ∈ C.U j := by
  rw [← projectBase_shift T.k]
  exact R.domain ⟨_,T.hv,T.hr⟩

def left := recenterAt L.patch T.hu T.hl

def right := recenterAt R.patch T.hv T.hr

theorem matching :
    PhaseBridge.Match (C.q j) (C.p j) (C.q j) (C.p j) T.x.val (latticeMap d T.k) :=
  C.lifted_match T.right_domain T.k

def lifted := PhaseBridge.liftGenerator T.right T.matching 0

def overlap : Transport.Overlap d where
  q := C.q i
  p := C.p i
  Q := C.q j
  P := C.p j
  a := T.x.val
  t := t
  s := s
  G := T.left
  H := T.lifted
  F := T.F
  change := T.change
  smooth := L.patch.smooth
  smooth' := PhaseBridge.lift_smooth T.right T.matching 0 R.patch.smooth
  agree := align C.opened S.periodic T.left T.right T.matching
    (fixed_at L.patch T.hu T.hl L.aligned) (fixed_at R.patch T.hv T.hr R.aligned)

theorem weight_identity :
    conj (L.unit : ℂ) * (R.unit : ℂ) =
      T.overlap.multiplier (c.common T.x) * (c.lift.holonomy T.k : ℂ) := by
  have hl := L.phase_eq (x := T.x) ⟨T.u,T.hu,T.hl⟩
  have hr := R.phase_eq (x := shift T.k T.x) ⟨T.v,T.hv,T.hr⟩
  rw [← hl,← hr,c.deck T.right_domain T.lifted,c.corrected_eq,c.corrected_eq,
    Circle.coe_mul,← mul_assoc]
  rfl

def weighted (A : Data d → ℂ) (h : ℝ) (I J : E d) :=
  conj (L.unit : ℂ) * (R.unit : ℂ) *
    original (δ := latticeMap d T.k) T.left T.right T.F A h I J

theorem weighted_eq (A : Data d → ℂ) {h : ℝ} (hh : 0 < h) (I J : E d)
    (hj : c.sampled J h) :
    T.weighted A h I J = T.overlap.multiplier (c.common T.x) *
      Transport.mixed T.left T.lifted T.F A h I J := by
  have he : original (δ := latticeMap d T.k) T.left T.right T.F A h I J =
      Transport.mixed T.left T.lifted T.F A h I J *
        PhaseBridge.oscillation h (⟪J,latticeMap d T.k⟫ + 0) :=
    original_factor T.left T.right T.F T.matching A h I J
  rw [weighted,T.weight_identity,he]
  calc
    _ = (T.overlap.multiplier (c.common T.x) * Transport.mixed T.left T.lifted T.F A h I J) *
      (PhaseBridge.oscillation h (⟪J,latticeMap d T.k⟫ + 0) * (c.lift.holonomy T.k : ℂ)) := by
        ac_rfl
    _ = _ := by rw [c.cancel T.k hh hj,mul_one]

end Pair
end BerryTabor.Canonical.Calibration.Configurations
