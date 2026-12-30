module

public import BerryTabor.MaslovFrame
public import BerryTabor.CanonicalMixed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section


/-!
# From a canonical action-angle map to its geometric Maslov index

The angular derivatives of q and p give a real Lagrangian frame, without
an immersion hypothesis on q. On a convex action set the squared phase
lifts on the full angle cover. Its deck index and fourth-root law follow
from the canonical map itself, with no supplied lattice character.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Set Matrix Filter Topology
open scoped Matrix RealInnerProductSpace ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.equiv ι ℝ

/-- Matrix of the derivative restricted to tangent directions of the action fiber. -/
def angular (A : V × V →L[ℝ] V) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' ((e).toLinearEquiv.toLinearMap.comp
    (A.toLinearMap.comp ((ContinuousLinearMap.inl ℝ V V).toLinearMap.comp
      (e).symm.toLinearEquiv.toLinearMap)))

theorem angular_apply (A : V × V →L[ℝ] V) (x : ι → ℝ) :
    angular A *ᵥ x = e (A ((e).symm x,0)) := by
  rw [angular, LinearMap.toMatrix'_mulVec]
  rfl

theorem continuous_angular : Continuous (angular (ι := ι)) := by
  apply continuous_matrix
  intro i j
  simp only [angular, LinearMap.toMatrix'_apply]
  change Continuous fun A : V × V →L[ℝ] V => e (A ((e).symm (Pi.single j 1),0)) i
  exact (continuous_apply i).comp ((e).continuous.comp (continuous_id.clm_apply continuous_const))

theorem angular_lagrangian {A B : V × V →L[ℝ] V} (h : Symplectic A B) :
    Lagrangian (angular A) (angular B) := by
  constructor
  · intro x hx hy
    rw [angular_apply, map_eq_zero_iff _ (e).injective] at hx hy
    exact (map_eq_zero_iff _ (e).symm.injective).mp (h.immersion _ hx hy)
  · intro x y
    have hu : ⟪A ((e).symm x,0),B ((e).symm y,0)⟫ =
        ⟪B ((e).symm x,0),A ((e).symm y,0)⟫ :=
      sub_eq_zero.mp (by simpa using h ((e).symm x,0) ((e).symm y,0))
    simp only [angular_apply]
    simp only [PiLp.inner_apply, Real.inner_apply] at hu
    exact hu

variable {Λ : Type*} [AddCommGroup Λ]

/-- The universal cover of a torus of angles over an action domain D. -/
abbrev Cover (D : Set V) := ↥((univ : Set V) ×ˢ D)

def angleTranslations (D : Set V) (v : Λ →+ V) : Translations Λ (Cover D) where
  shift k x := ⟨x.val + (v k,0), by
    exact ⟨mem_univ _, by simpa using x.property.2⟩⟩
  continuous k := (continuous_subtype_val.add continuous_const).subtype_mk (fun x => ⟨mem_univ _, by simpa using x.property.2⟩)
  zero x := Subtype.ext (by simp)
  add k l x := Subtype.ext (by simp [add_comm,add_left_comm])

variable {D : Set (EuclideanSpace ℝ ι)} {q p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

def gauss (h : ∀ x : Cover D, CanonicalAt q p x.val) (x : Cover D) : Circle :=
  phase (angular_lagrangian (ι := ι) (h x).2.2)

theorem gauss_continuous (h : ∀ x : Cover D, CanonicalAt q p x.val) :
    Continuous (gauss h) := by
  have hc {f : V × V → V} (hf : ∀ x : Cover D, ContDiffAt ℝ ∞ f x.val) :
      Continuous (fun x : Cover D => angular (fderiv ℝ f x.val)) := by
    refine Continuous.comp (g := angular (ι := ι)) (f := fun x : Cover D => fderiv ℝ f x.val) continuous_angular ?_
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((hf x).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (continuous_subtype_val.continuousAt)
  exact continuous_phase (fun x : Cover D => angular_lagrangian (ι := ι) (h x).2.2)
    (hc fun x => (h x).1) (hc fun x => (h x).2.1)

/-- This version allows additive shifts in the coordinates q themselves.
Only the derivative must be invariant under each deck transformation. -/
theorem canonical_lift (v : Λ →+ V) (hc : Convex ℝ D) (hne : D.Nonempty)
    (h : ∀ x : Cover D, CanonicalAt q p x.val)
    (hq : ∀ k (x : Cover D), fderiv ℝ q (x.val + (v k,0)) = fderiv ℝ q x.val)
    (hp : ∀ k (x : Cover D), fderiv ℝ p (x.val + (v k,0)) = fderiv ℝ p x.val) :
    Nonempty (Lift (angleTranslations D v) (gauss h)) := by
  have : ContractibleSpace (Cover D) :=
    (convex_univ.prod hc).contractibleSpace (univ_nonempty.prod hne)
  have : LocallyPathConnectedSpace (Cover D) :=
    (convex_univ.prod hc).locallyPathConnectedSpace _
  apply has_lift _ (gauss_continuous h)
  intro k x
  apply Circle.ext
  simp only [gauss, phase, angleTranslations, hq, hp]

theorem periodic_lift (v : Λ →+ V) (hc : Convex ℝ D) (ho : IsOpen D) (hne : D.Nonempty)
    (h : ∀ x : Cover D, CanonicalAt q p x.val)
    (hq : ∀ k (x : V × V), x.2 ∈ D → q (x + (v k,0)) = q x)
    (hp : ∀ k (x : V × V), x.2 ∈ D → p (x + (v k,0)) = p x) :
    Nonempty (Lift (angleTranslations D v) (gauss h)) := by
  have he {f : V × V → V} (hf : ∀ k (x : V × V), x.2 ∈ D → f (x + (v k,0)) = f x)
      (k : Λ) (x : Cover D) : fderiv ℝ f (x.val + (v k,0)) = fderiv ℝ f x.val := by
    have hu : (fun y => f (y + (v k,0))) =ᶠ[𝓝 x.val] f := by
      filter_upwards [continuous_snd.continuousAt.eventually (ho.mem_nhds x.property.2)]
        with y hy
      exact hf k y hy
    rw [← fderiv_comp_add_right]
    exact hu.fderiv_eq
  exact canonical_lift v hc hne h (he hq) (he hp)

end BerryTabor.Canonical.Maslov
