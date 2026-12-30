module

public import BerryTabor.UnityAmplitude

@[expose] public section


/-!
# Comparing two source windows

The configuration changes are required only on the two windows. On the
stationary set, injectivity of the action chart fixes the deck shift.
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

namespace Site
variable (A B : Site c S)

def both (x : E d × E d) : Prop :=
  x ∈ A.chart.piece.source ∧ ∃ k : Label d,
    x + (latticeMap d k,0) ∈ B.chart.piece.source

def point (x : E d × E d) : Arena d :=
  ((0,x.2,x.2),(A.proj x).1,A.q x,(B.proj x).1)

def read (u : Arena d) := A.G.z (leftMixed u)

theorem read_point (x : E d × E d) (hx : x ∈ A.chart.piece.source) :
    A.read (A.point B x) = x := (A.inverse hx).2

theorem read_continuous {u : Arena d} (hu : leftMixed u ∈ A.G.D) : ContinuousAt A.read u :=
  (A.G.good _ hu).1.1.continuousAt.comp (show ContinuousAt (leftMixed (d := d)) u by
    unfold leftMixed
    fun_prop)

theorem both_open : IsOpen {x | A.both B x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hl,k,hk⟩
  filter_upwards [A.chart.piece.source_open.mem_nhds hl,
    (continuous_id.add continuous_const).continuousAt
      (B.chart.piece.source_open.mem_nhds hk)] with y hy hy'
  exact ⟨hy,k,hy'⟩

theorem periodic {x : E d × E d} {k : Label d}
    (hx : x + (latticeMap d k,0) ∈ A.chart.piece.source) :
    A.q (x + (latticeMap d k,0)) = A.q x ∧ A.p (x + (latticeMap d k,0)) = A.p x := by
  have hh := A.inside hx
  have hm : x ∈ univ ×ˢ D := ⟨mem_univ _,by simpa using hh.2⟩
  let y : Cover D := ⟨x,hm⟩
  have hi := A.chart.piece.domain (x := shift k y) hx
  rw [projectBase_shift] at hi
  exact C.periodic _ k y hi

theorem right_inverse {x : E d × E d} {k : Label d}
    (hx : x + (latticeMap d k,0) ∈ A.chart.piece.source) :
    A.proj x ∈ A.G.D ∧ A.G.z (A.proj x) = x + (latticeMap d k,0) := by
  have he : A.proj (x + (latticeMap d k,0)) = A.proj x := by
    simp only [proj,project,(A.periodic hx).1,(A.periodic hx).2,Prod.snd_add,add_zero]
  rw [← he]
  exact A.inverse hx

end Site

structure Connection (L R : Site c S) where
  F : E d → E d
  smooth : ContDiff ℝ ∞ F
  same : ∀ x ∈ L.chart.piece.source, ∀ y ∈ R.chart.piece.source, F (L.q x) = R.q y →
    covector F (L.q x) (R.p y) = L.p x → down y = down x
  change : ∀ x, L.both R x → Change L.q L.p R.q R.p x F

namespace Connection
variable (T : Connection L R)

def φ := delta (phase L.G.S L.t) (moved T.F R.G.S R.t)

theorem smooth_phase : ContDiff ℝ ∞ T.φ :=
  delta_smooth (moved_smooth (f := id) contDiff_id L.G.smooth L.t)
    (moved_smooth T.smooth R.G.smooth R.t)

theorem locate {u : Arena d} (hu : stationary T.φ u)
    (hl : leftMixed u ∈ L.G.D) (hr : rightMixed u ∈ R.G.D) :
    L.both R (L.read u) ∧ u = L.point R (L.read u) := by
  let x := L.G.z (leftMixed u)
  let y := R.G.z (rightMixed u)
  have hx : x ∈ L.chart.piece.source := ⟨_,hl,rfl⟩
  have hy : y ∈ R.chart.piece.source := ⟨_,hr,rfl⟩
  obtain ⟨he,hq,hp⟩ := graph_native L.G R.G T.smooth hu hl hr
  have hs := T.same x hx y hy hq hp
  obtain ⟨k,hk⟩ := projectBase_fiber (x := ⟨x,L.inside hx⟩) (y := ⟨y,R.inside hy⟩)
    (Subtype.ext hs)
  have hy' : y = x + (latticeMap d k,0) := congrArg Subtype.val hk
  rw [hy'] at hy
  have h₁ : L.proj x = leftMixed u := L.proj_z _ hl
  have h₂ : R.proj x = rightMixed u := by
    have he := R.proj_z _ hr
    change R.proj y = _ at he
    rw [hy'] at he
    simpa only [Site.proj,project,(R.periodic hy).1,(R.periodic hy).2,Prod.snd_add,add_zero] using he
  refine ⟨⟨hx,k,hy⟩,?_⟩
  have hi := congrArg Prod.snd h₁
  have hj := congrArg Prod.snd h₂
  have hi₁ := congrArg Prod.fst h₁.symm
  have hj₁ := congrArg Prod.fst h₂.symm
  exact Prod.ext (Prod.ext hu.1 (Prod.ext hi.symm hj.symm))
    (Prod.ext hi₁ (Prod.ext he hj₁))

def pair (x : E d × E d) (hx : L.both R x) :
    Calibration.Configurations.Pair L.chart.piece R.chart.piece where
  x := ⟨x,L.inside hx.1⟩
  k := hx.2.choose
  u := L.proj x
  v := R.proj x
  hu := (L.inverse hx.1).1
  hv := (R.right_inverse hx.2.choose_spec).1
  hl := (L.inverse hx.1).2
  hr := (R.right_inverse hx.2.choose_spec).2
  F := T.F
  change := T.change _ hx

end Connection
end BerryTabor.Canonical.Unity
