module

public import BerryTabor.PhaseBridgePhysical
public import BerryTabor.PhaseBridgePrimitive

@[expose] public section


/-!
# Local mixed-shear theorem from the symplectic germ alone

One family of phase functions works simultaneously for every ordered
pair of sufficiently small positive shears. No common shear, transversality
of the unsheared projection, or expansion hypothesis is needed.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem normalized_expansion (hs : ContDiff ℝ ∞ H.S) :
    PhysicalExpansion (normalize G) (normalize H) Z :=
  physical_expansion _ _ Z (hs.sub contDiff_const) (normalized G H)

theorem normalized_generators (h : ∀ᶠ u in 𝓝 a, CanonicalAt q p u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G : Generator q p a t, ContDiff ℝ ∞ G.S ∧ action G a = 0 := by
  filter_upwards [generators h] with t ⟨G⟩
  obtain ⟨S,hS,he⟩ := G.extend
  let G' : Generator q p a t := ⟨G.pos,G.z,S,G.source,he⟩
  exact ⟨normalize G',hS.sub contDiff_const,normalize_zero G'⟩

/-- A single simultaneous family. The support neighborhoods and error
constants are local to each ordered pair. Every auxiliary parameter
space of finite dimension is allowed after the phases have been chosen. -/
theorem local_mixed (h : ∀ᶠ u in 𝓝 a, CanonicalAt q p u) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : ∀ t : Ioo (0:ℝ) ε, Generator q p a t.val,
      (∀ t, ContDiff ℝ ∞ (F t).S ∧ action (F t) a = 0) ∧
      ∀ (t s : Ioo (0:ℝ) ε) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        [FiniteDimensional ℝ Z], PhysicalExpansion (F t) (F s) Z := by
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (normalized_generators h)
  have hp (t : Ioo (0:ℝ) ε) : ∃ G : Generator q p a t.val,
      ContDiff ℝ ∞ G.S ∧ action G a = 0 := he t.property
  choose F hF using hp
  refine ⟨ε,hε,F,hF,?_⟩
  intro t s Z _ _ _
  exact physical_expansion _ _ Z (hF s).1 ((primitive_iff _ _).mpr
    ((hF t).2.trans (hF s).2.symm))

end BerryTabor.Canonical.PhaseBridge
