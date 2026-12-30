module

public import BerryTabor.UnityAngular

@[expose] public section


/-!
# An exact physical scalar product in the left configuration chart

A measuring channel only has to equal one on the support of the
left insertion cutoff. This leaves the global square partition for
cross-box estimates completely unrestricted.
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

structure Channel (L R : Site c S) (U V : Source m d X) where
  conn : Connection L R
  base : BaseChannel m (volume : Measure (E d))
  covers : ∀ u, U.cut.val u ≠ 0 → base.χ.val u = 1
  left : U.Transition base U.physical
  right : V.Transition base U.physical
  identity : left.f = id
  coord : right.f = conn.F
  jac : ∀ x, L.both R x → conj (left.c (L.q x)) * right.c (L.q x) = (conn.jacobian x:ℂ)

def Site.map (L : Site c S) (U : Source m d X) (a : L.W.Column) :
    Polar.Map (Angular.Physical d) (Lp ℂ 2 m) :=
  fun h => U.insert.comp (a.A c.offset h)

namespace Channel
variable (T : Channel L R U V)

theorem local_inner (u : PhysicalSpace d) (v : Lp ℂ 2 m) :
    inner ℂ (U.insert u) v =
    inner ℂ (T.base.channel (U.insert u)) (T.base.channel v) := by
  rw [BaseChannel.inner_channel,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [U.insert_apply u] with x hx
  by_cases hu : U.cut.val x = 0
  · rw [hx,hu]
    simp
  rw [T.covers x hu,one_pow,one_smul]

variable (a : L.W.Column) (b : R.W.Column)

def amplitude := Integral.product (movedAmplitude T.left.f T.left.c a.a)
  (movedAmplitude T.right.f T.right.c b.a) L.t R.t

theorem scalar (h : ℝ) (hh : 0 < h) (I J : E d) :
    inner ℂ (U.insert (vector L.G.smooth a.smooth a.compact L.t h I))
      (V.insert (vector R.G.smooth b.smooth b.compact R.t h J)) =
      Integral.value T.conn.φ (T.amplitude a b) h I J := by
  have hl : Cross.InTube U.physical L.G ∅ ∅ := fun _ _ he => he.elim
  have hr : Cross.InTube V.physical R.G ∅ ∅ := fun _ _ he => he.elim
  rw [T.local_inner,T.left.column a hl,T.right.column b hr,Packet.scalar _ _ hh]
  change Integral.value
    (delta (moved T.left.f L.G.S L.t) (moved T.right.f R.G.S R.t)) (T.amplitude a b) h I J = _
  rw [T.identity,T.coord]
  rfl

theorem amplitude_smooth : ContDiff ℝ ∞ (T.amplitude a b) := by
  apply product_smooth
  · have hc := T.left.regular
    have hf := T.left.smooth
    have ha := a.smooth
    unfold movedAmplitude Transport.change
    fun_prop
  · have hc := T.right.regular
    have hf := T.right.smooth
    have hb := b.smooth
    unfold movedAmplitude Transport.change
    fun_prop

theorem amplitude_compact : HasCompactSupport (T.amplitude a b) :=
  product_compact (Transport.amplitude_compact T.left.smooth.continuous T.left.compact a.compact)
    (Transport.amplitude_compact T.right.smooth.continuous T.right.compact b.compact) _ _

theorem supports (u : Arena d) (hu : u ∈ tsupport (T.amplitude a b)) :
    leftMixed u ∈ L.G.D ∧ rightMixed u ∈ R.G.D := by
  obtain ⟨hl,hr⟩ := product_supported hu
  exact ⟨onPatch_moved a T.left.smooth.continuous T.left.c _ hl,
    onPatch_moved b T.right.smooth.continuous T.right.c _ hr⟩

theorem graph (x : E d × E d) (hx : L.both R x) :
    T.amplitude a b (L.point R x) = T.conn.raw a b x := by
  have hf := (T.conn.change x hx).lifted.self_of_nhds.1
  change Integral.scale d L.t R.t *
    (conj (T.left.c (L.q x) * a.a (0,T.left.f (L.q x),L.proj x)) *
      (T.right.c (L.q x) * b.a (0,T.right.f (L.q x),R.proj x))) = _
  rw [T.identity,id_eq,T.coord,hf,map_mul,mul_mul_mul_comm,T.jac x hx,← mul_assoc]
  rfl

end Channel
end BerryTabor.Canonical.Unity
