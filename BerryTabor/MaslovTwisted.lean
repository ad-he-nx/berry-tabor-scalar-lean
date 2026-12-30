module

public import BerryTabor.MaslovSeries
public import BerryTabor.MaslovPeriodic

@[expose] public section


/-!
# Mixed expansion on the shifted action lattice

The two phases below are the original phases, with independent choices of
shears, centers and angle lifts. The scalar corrections use the computed
winding character. The local expansion is uniform over the right action
on the shifted lattice and over all left actions.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov.Geometry
open Stationary Filter Topology PhaseBridge Set IntegralActions Toroidal
open Rare.Box (Label)
open scoped Matrix ContDiff RealInnerProductSpace ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {q p : E d × E d → E d}
    {a b u v : E d × E d} {s t : ℝ}
    (C : Geometry D q p) (f : C.Branch)

def onLattice (I : E d) (h : ℝ) : Prop :=
  ∃ z : Label d, I = h • ((integerAction d z : E d) + twistVector f.index)

theorem lattice_cancellation (k : Label d) {I : E d} {h : ℝ} (hh : 0 < h)
    (hi : onLattice C f I h) :
    oscillation h (⟪I,latticeMap d k⟫ + 0) * (f.holonomy k : ℂ) = 1 := by
  obtain ⟨z,rfl⟩ := hi
  simpa only [add_zero,zero_add,Complex.ofReal_zero,mul_zero,zero_div,Complex.exp_zero]
    using! cancels f h hh.ne' z k 0

variable (x : Cover D) (k : Label d)
    (L : Generator q p x.val t) (R : Generator q p (shift k x).val s)

def weighted : Kernel d := fun A w I h =>
  let Y := project q p t x.val + w
  (conj (unitWeight L (f.arg x) : ℂ) * (unitWeight R (f.arg (shift k x)) : ℂ)) *
    PhaseBridge.raw L.S R.S t s A Y.1 I Y.2 h

theorem weighted_eq (A : E d × E d → ℂ) (w : E d × E d) (I : E d) (h : ℝ) (hh : 0 < h)
    (hi : onLattice C f (project q p t x.val + w).2 h) :
    let H := liftGenerator R (C.matchAt k x) 0
    weighted C f x k L R A w I h = (conj (unitWeight L (f.arg x) : ℂ) *
      (unitWeight H (f.arg x) : ℂ)) * physical L H A w I h := by
  intro H
  have he := cancelled L R (C.matchAt k x) 0 A w I h _ (C.lattice_cancellation f k hh hi)
  have hc := C.transfer f H k R
  dsimp only [weighted]
  rw [hc,Circle.coe_mul,← he]
  ring

variable (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem twisted (hs : ContDiff ℝ ∞ R.S)
    (ha : SamePrimitive L (liftGenerator R (C.matchAt k x) 0)) :
    Series L Z s (weighted C f x k L R) (onLattice C f) :=
  series L _ Z (lift_smooth R _ 0 hs) ha (f.arg x) _ _ (weighted_eq C f x k L R)

def PeriodicPrimitive (S : E d × E d → ℝ) (D : Set (E d)) : Prop :=
  ∀ k y J, J ∈ D → S (y + (integerAction d k : E d), J) = S (y,J)

theorem twisted_overlap (G : Patch q p a t) (H : Patch q p b s)
    (hu : u ∈ G.D) (hv : v ∈ H.D) (hx : G.z u = x.val) (hy : H.z v = (shift k x).val)
    {S : E d × E d → ℝ} (hS : PeriodicPrimitive S D)
    (hf : Deck.Aligned G S) (hg : Deck.Aligned H S) :
    Series (recenterAt G hu hx) Z s
      (weighted C f x k (recenterAt G hu hx) (recenterAt H hv hy)) (onLattice C f) := by
  apply twisted C f x k _ _ Z H.smooth
  have he : S (x.val + (latticeMap d k,0)) = S x.val := by
    change S ((x.val.1,x.val.2)+(latticeMap d k,0)) = _
    rw [Prod.mk_add_mk,add_zero]
    exact hS k _ _ x.property.2
  erw [primitive_iff,lift_action,aligned_action G hu hx hf,aligned_action H hv hy hg]
  change S _ + _ = S (x.val + (latticeMap d k,0)) +
    ⟪(x.val + (latticeMap d k,0)).1,(x.val + (latticeMap d k,0)).2⟫ - _ - _
  rw [he,Prod.fst_add,Prod.snd_add,add_zero,inner_add_left,real_inner_comm x.val.2 (latticeMap d k)]
  ring

end BerryTabor.Canonical.Maslov.Geometry
