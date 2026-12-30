module

public import BerryTabor.MaslovTwisted

@[expose] public section


/-!
# Scalar Maslov data and mixed stationary expansions on an action box

Start with a smooth periodic symplectic map in a common configuration
space and zero basic Liouville periods. The generating functions,
holonomy, action offset and local asymptotic expansions are constructed.
No regularity of the unsheared configuration projection is assumed.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov.Geometry
open Stationary Filter Topology PhaseBridge Set IntegralActions Toroidal
open Rare.Box (Label)
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Set (E d)} {q p : E d × E d → E d}
    (C : Geometry D q p)

/-- The single lift f fixes all phase factors in all mixed products. -/
structure Compatible (S : E d × E d → ℝ) (f : C.Branch) : Prop where
  primitive : ∀ x ∈ univ ×ˢ D, HasFDerivAt S (liouville q p x) x
  periodic : PeriodicPrimitive S D
  generators : ∀ x : Cover D, ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∃ G : Patch q p x.val t, Deck.Aligned G S
  offset : ∀ i, twistVector f.index i = -(f.index (Pi.basisFun ℤ (Fin d) i) : ℝ) / 4
  fourth : ∀ (x : Cover D) {t : ℝ} (G : Generator q p x.val t), unitWeight G (f.arg x) ^ 4 = 1
  constant_near : ∀ (x : Cover D) {t : ℝ} (G : Generator q p x.val t),
    ∀ᶠ y in 𝓝 x, ∀ H : Generator q p y.val t, unitWeight H (f.arg y) = unitWeight G (f.arg x)
  transfer : ∀ (x : Cover D) (k : Label d) {t : ℝ}
    (G : Generator q p x.val t) (H : Generator q p (shift k x).val t),
    unitWeight H (f.arg (shift k x)) = unitWeight G (f.arg x) * f.holonomy k
  cancellation : ∀ (k : Label d) {I : E d} {h : ℝ}, 0 < h → onLattice C f I h →
    oscillation h (⟪I,latticeMap d k⟫ + 0) * (f.holonomy k : ℂ) = 1
  expansion : ∀ (x : Cover D) (k : Label d)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {a b u v : E d × E d} {s t : ℝ} (G : Patch q p a t) (H : Patch q p b s)
    (hu : u ∈ G.D) (hv : v ∈ H.D) (hx : G.z u = x.val) (hy : H.z v = (shift k x).val),
    Deck.Aligned G S → Deck.Aligned H S →
      Series (recenterAt G hu hx) Z s
        (weighted C f x k (recenterAt G hu hx) (recenterAt H hv hy)) (onLattice C f)

theorem assemble (hc : Convex ℝ D) (x₀ J₀ : E d) (h₀ : J₀ ∈ D)
    (hz : ∀ i, cycleIntegral (liouville q p) x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = 0) :
    ∃ S f, C.Compatible S f := by
  obtain ⟨S,f,hS,hP,hθ,_⟩ := periodic_quantization_data hc C.opened C.canonical
    C.position C.momentum x₀ J₀ h₀ hz
  refine ⟨S,f,hS,hP,?_,hθ,?_,?_,?_,?_,?_⟩
  · intro x
    have hu := (isOpen_univ.prod C.opened).mem_nhds x.property
    exact Deck.aligned_patches (Filter.eventually_of_mem hu fun y hy => C.canonical ⟨y,hy⟩)
      (Filter.eventually_of_mem hu fun y hy => hS y hy)
  · intro x t G
    exact C.fourth f G
  · intro x t G
    exact C.constant_near f G
  · intro x k t G H
    exact C.transfer f G k H
  · exact C.lattice_cancellation f
  · intro x k Z _ _ _ a b u v s t G H hu hv hx hy hf hg
    exact C.twisted_overlap f x k Z G H hu hv hx hy hP hf hg

end BerryTabor.Canonical.Maslov.Geometry
