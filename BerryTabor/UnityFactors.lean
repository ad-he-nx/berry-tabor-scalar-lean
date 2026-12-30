module

public import BerryTabor.UnityPeriod

@[expose] public section


/-!
# Physical and geometric normalization of each pair

The two column scales remove the two factors involving powers of the
shears. The remaining factors consist of the calibrated phases, both
mixed Jacobians and the square root of the configuration Jacobian.
These cancel exactly against the stationary-phase denominator.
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

open Angular

structure Site.Profile (A : Site c S) (a : A.W.Column) (g : Angle d × E d → ℂ) : Prop where
  graph : ∀ x ∈ A.chart.piece.source,
    a.a (0,A.q x,A.proj x) = A.factor (A.proj x) * g (down x)
  active : ∀ x ∈ univ ×ˢ D, g (down x) ≠ 0 →
    ∃ k : Label d, x + (latticeMap d k,0) ∈ A.chart.piece.source

def Panel.angular (A : Panel c S) (x : Angle d × E d) := (A.weight.value x : ℂ)

theorem Panel.profile (A : Panel c S) {a : A.site.W.Column} (ha : A.Realizes a) :
    A.site.Profile a A.angular where
  graph x hx := by rw [A.graph ha hx,A.weight_cell (A.site.cell_origin hx)]; rfl
  active x hx hn := A.active hx (Complex.ofReal_ne_zero.mp hn)

namespace Connection
variable (T : Connection L R)

def jacobian (x : E d × E d) := Real.sqrt |(fderiv ℝ T.F (L.q x)).det|

theorem density_at {x : E d × E d} (hx : L.both R x) :
    T.density x =
      T.jacobian x * L.chart.piece.half (L.proj x) * R.chart.piece.half (R.proj x) := by
  let P := T.pair x hx
  exact P.density_near.self_of_nhds.symm.trans (P.on_diagonal x)

theorem factor_cancel {x : E d × E d} (hx : L.both R x) (g h : ℂ) :
    Integral.scale d L.t R.t * (T.jacobian x:ℂ) *
      (conj (L.factor (L.proj x) * g) * (R.factor (R.proj x) * h)) =
        T.denominator x * (conj g * h) := by
  have ht := L.G.pos
  have hs := R.G.pos
  have hl : (Real.sqrt (L.t^d):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (pow_pos ht d)).ne'
  have hr : (Real.sqrt (R.t^d):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (pow_pos hs d)).ne'
  rw [denominator,T.density_at hx]
  simp only [units,Site.factor,Integral.scale,Complex.ofReal_mul,Complex.ofReal_inv,
    map_mul,Complex.conj_ofReal]
  field_simp

def raw (a : L.W.Column) (b : R.W.Column) (x : E d × E d) :=
  Integral.scale d L.t R.t * (T.jacobian x:ℂ) *
    (conj (a.a (0,L.q x,L.proj x)) * b.a (0,R.q x,R.proj x))

variable {a : L.W.Column} {b : R.W.Column} {g h : Angle d × E d → ℂ}

theorem graph_product (hl : L.Profile a g) (hr : R.Profile b h)
    {x : E d × E d} (hx : L.both R x) :
    T.raw a b x = T.denominator x * (conj (g (down x)) * h (down x)) := by
  obtain ⟨hlx,k,hrx⟩ := hx
  have he : R.proj (x + (latticeMap d k,0)) = R.proj x := by
    simp only [Site.proj,project,(R.periodic hrx).1,(R.periodic hrx).2,Prod.snd_add,add_zero]
  have hb := hr.graph _ hrx
  rw [he,(R.periodic hrx).1,(down_eq (L.inside hlx) (R.inside hrx)).mpr ⟨k,rfl⟩] at hb
  rw [raw,hl.graph _ hlx,hb]
  exact T.factor_cancel ⟨hlx,k,hrx⟩ _ _

end Connection
end BerryTabor.Canonical.Unity
