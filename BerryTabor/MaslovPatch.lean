module

public import BerryTabor.MaslovBox

@[expose] public section


/-!
# One amplitude and phase factor per patch

Shrink a mixed-projection patch once, before choosing its neighbors.
A single smooth half-density and one constant fourth root work at
every point of every overlap of the resulting patch.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov.Geometry
open Stationary Filter Topology PhaseBridge Set
open Rare.Box (Label)
open scoped ContDiff RealInnerProductSpace ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {q p : E d × E d → E d}
    {a b x : Cover D} {u v : E d × E d} {s t : ℝ} {C : Geometry D q p} {f : C.Branch}
    {S : E d × E d → ℝ}

/-- The center fixes the scalar multiplying the column throughout the chart. -/
structure Piece (C : Geometry D q p) (S : E d × E d → ℝ) (f : C.Branch)
    (a : Cover D) (t : ℝ) where
  patch : Patch q p a.val t
  aligned : Deck.Aligned patch S
  density : E d × E d → ℝ
  smooth : ContDiff ℝ ∞ density
  half_eq : ∀ u ∈ patch.D, density u = half patch.z u
  inside : ∀ u ∈ patch.D, (patch.z u).2 ∈ D
  phase_eq : ∀ u ∈ patch.D, ∀ x : Cover D, patch.z u = x.val →
    ∀ G : Generator q p x.val t, unitWeight G (f.arg x) =
      unitWeight patch.toGenerator (f.arg a)

theorem Compatible.pieces (data : C.Compatible S f) (a : Cover D) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Piece C S f a t) := by
  filter_upwards [data.generators a] with t ht
  obtain ⟨G,hG⟩ := ht
  obtain ⟨B,hB,hE⟩ := half_extension G.toGenerator
  obtain ⟨V,hV,hphase⟩ := (mem_nhds_subtype _ a _).mp
    (data.constant_near a G.toGenerator)
  have hz := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hz
  have hc := (isOpen_univ.prod C.opened).mem_nhds a.property
  have hh := ((G.opened.eventually_mem G.center).and hE).and
    (hz.eventually (show ∀ᶠ y in 𝓝 a.val, y ∈ univ ×ˢ D ∩ V from inter_mem hc hV))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hh
  let L : Patch q p a.val t :=
    ⟨G.toGenerator,G.smooth,U,ho,hu,fun _ hy => G.good _ (hU hy).1.1⟩
  refine ⟨⟨L,fun _ hy => hG _ (hU hy).1.1,B,hB,
    fun _ hy => (hU hy).1.2,fun _ hy => (hU hy).2.1.2,?_⟩⟩
  intro u hu x he H
  have hv : x.val ∈ V := by rw [← he]; exact (hU hu).2.2
  exact hphase (show x ∈ Subtype.val ⁻¹' V from hv) H

namespace Piece

variable (P : Piece C S f a t) (Q : Piece C S f b s)

def factor := unitWeight P.patch.toGenerator (f.arg a)

theorem halfAt (hu : u ∈ P.patch.D) (hx : P.patch.z u = x.val) :
    HalfAmplitude (recenterAt P.patch hu hx) P.density := by
  refine ⟨P.smooth,?_⟩
  have he : project q p t x.val = u := by rw [← hx]; exact (P.patch.good u hu).1.2.2.1
  rw [he]
  exact (P.patch.opened.eventually_mem hu).mono (fun y hy => P.half_eq y hy)

def pairAt (x : Cover D) : Kernel d := fun A w I h =>
  let Y := project q p t x.val + w
  (conj (P.factor : ℂ) * (Q.factor : ℂ)) *
    PhaseBridge.raw P.patch.S Q.patch.S t s A Y.1 I Y.2 h

theorem overlap (data : C.Compatible S f) (k : Label d)
    (hu : u ∈ P.patch.D) (hv : v ∈ Q.patch.D)
    (hx : P.patch.z u = x.val) (hy : Q.patch.z v = (shift k x).val)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] :
    Principal (recenterAt P.patch hu hx) s (P.pairAt Q x) (onLattice C f)
      P.density Q.density Z := by
  let L := recenterAt P.patch hu hx
  let R := recenterAt Q.patch hv hy
  have he : P.pairAt Q x = weighted C f x k L R := by
    funext A w I h
    dsimp only [pairAt,weighted,factor]
    rw [P.phase_eq u hu x hx L,Q.phase_eq v hv (shift k x) hy R]
    rfl
  rw [he]
  exact principal_series L (liftGenerator R (C.matchAt k x) 0) (P.halfAt hu hx)
    (half_lift R (C.matchAt k x) (Q.halfAt hv hy))
    (data.expansion x k Z P.patch Q.patch hu hv hx hy P.aligned Q.aligned)

end Piece
end BerryTabor.Canonical.Maslov.Geometry
