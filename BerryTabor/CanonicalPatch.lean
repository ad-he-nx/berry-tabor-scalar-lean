module

public import BerryTabor.CanonicalRank
public import BerryTabor.RareCriticalGlobal

@[expose] public section


/-! # A regular oscillatory kernel patch with an exact division theorem

The projection to the configuration coordinates may have arbitrary
singularities. The dimension of the auxiliary variables is twice the
dimension of the configuration manifold. The kernel variables are
configuration position and input angle.
-/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Nonstationary (Variables)
open Critical (axis gradient Base)

variable {m : ℕ} (e : Variables m ≃L[ℝ] V × V)
variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}
variable {S : V × V → ℝ}

variable {x : V × V}

structure Patch (q p : V × V → V) (x : V × V) (t : ℝ) extends Generator q p x t where
  smooth : ContDiff ℝ ∞ S
  D : Set (V × V)
  opened : IsOpen D
  center : project q p t x ∈ D
  good : ∀ u ∈ D, GeneratedAt q p t z S u

theorem patches [FiniteDimensional ℝ V]
    (h : ∀ᶠ u in 𝓝 x, CanonicalAt q p u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Patch q p x t) := by
  filter_upwards [generators h] with t ⟨G⟩
  obtain ⟨S,hs,hh⟩ := G.extend
  obtain ⟨D,hD,ho,hx⟩ := _root_.mem_nhds_iff.mp hh
  exact ⟨⟨⟨G.pos,G.z,S,G.source,hh⟩,hs,D,ho,hx,fun _ hu => hD hu⟩⟩

namespace Patch
variable (F : Patch q p x t)
include F

def domain (F : Patch q p x t) : Set (Base m m) := {u | e u.2 ∈ F.D}

theorem isOpen : IsOpen (F.domain e) := F.opened.preimage (e.continuous.comp continuous_snd)

theorem regular : Critical.Regular (F.domain e) (packed e F.S t) :=
  fun _ hu _ => full_rank e F.smooth F.pos.ne' (F.good _ hu) _


theorem critical {u : Base m m} (hu : u ∈ F.domain e) :
    gradient (packed e F.S t) u = 0 ↔
      e u.1 = (q (F.z (e u.2)),(F.z (e u.2)).1) :=
  critical_iff e F.smooth F.pos.ne' (F.good _ hu) _

theorem graph_relation {u : Base m m} (hu : u ∈ F.domain e)
    (hz : gradient (packed e F.S t) u = 0) (v : Base m m) :
    fderiv ℝ (packed e F.S t) u v =
      ⟪p (F.z (e u.2)),(e v.1).1⟫ - ⟪(F.z (e u.2)).2,(e v.1).2⟫ := by
  have hh := F.good (e u.2) hu
  have he : (F.z (e u.2)).2 = (e u.2).2 := by exact (congrArg Prod.snd hh.1.2.2.1 : (project q p t (F.z (e u.2))).2 = _)
  rw [derivative_packed e F.smooth,(F.critical e hu).mp hz,he]
  exact hh.relation F.smooth F.pos.ne' _

theorem gain {a : Critical.Param m m → ℂ} (ha : Critical.Smooth (F.domain e) a)
    (hz : ∀ u ∈ F.domain e, e u.1 = (q (F.z (e u.2)),(F.z (e u.2)).1) → a (0,u) = 0) :
    Critical.Reduced (F.domain e) (packed e F.S t) a := by
  apply Critical.reduce (smooth_packed e F.smooth t) (F.isOpen e) (F.regular e) ha
  intro u hu
  obtain ⟨_,hK,_,hk⟩ := ha.compact
  by_cases h : u ∈ F.domain e
  · exact hz _ h ((F.critical e h).mp hu)
  · exact hk _ (fun he => h (hK he))

end Patch
end BerryTabor.Canonical

