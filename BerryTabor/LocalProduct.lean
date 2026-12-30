module

public import BerryTabor.LocalSymbolAction

@[expose] public section


/-!
# Compactly cut local products on arbitrary smooth test functions

If P composed with a phase-space cutoff has a local left symbol to finite
order, both amplitudes can be obtained by exact composition. The estimate
on the remainder concerns the original, uncut L² space and does not
involve any oscillatory test, torus, lattice, or choice of phase.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions PhaseShift Polar
open scoped ContDiff
open Rare.Box (Label)

local instance productMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance productProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {D : Set (E d)} {tube : Set (E d) → Set X}
    {B : Cross.Partition m J d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

/-- In a source chart U, P U Op(a) = U Op(b) + O(h^N) in L².
Only the values on smooth compactly supported test functions are needed. -/
structure ProductRule (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (N : ℕ) where
  a : Left.Data d → ℂ
  b : Left.Data d → ℂ
  smooth_a : ContDiff ℝ ∞ a
  smooth_b : ContDiff ℝ ∞ b
  compact_a : HasCompactSupport a
  compact_b : HasCompactSupport b
  action : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m, ‖R‖ ≤ K*h^N ∧
    ∀ u v w : E d → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∀ hu : MemLp u 2 volume, ∀ hv : MemLp v 2 volume, ∀ hw : MemLp w 2 volume,
    (∀ x, Left.action a h x u = v x) → (∀ x, Left.action b h x u = w x) →
    (U.insert (hv.toLp v), U.insert (hw.toLp w) + R (hu.toLp u)) ∈ (P h).graph

namespace Atom
variable (T : Atom B P D tube) (r : ProductRule T.U P N)

def input : T.W.Column := (T.C.image r.smooth_a r.compact_a).choose
def resultColumn : T.W.Column := (T.C.image r.smooth_b r.compact_b).choose

theorem input_image : T.C.Image (T.input r) r.a := (T.C.image r.smooth_a r.compact_a).choose_spec
theorem output_image : T.C.Image (T.resultColumn r) r.b :=
  (T.C.image r.smooth_b r.compact_b).choose_spec

theorem graph_apply
    {Q : Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {u v : PhysicalSpace d}
    {A : PhysicalSpace d →L[ℂ] Lp ℂ 2 m} {z : Lp ℂ 2 m}
    {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m} (hg : (A v,z+R u) ∈ Q.graph) (c : ℂ) :
    value Q (A (c • v)) - c • z = R (c • u) := by
  have he := Q.graph.smul_mem c hg
  change (c • A v,c • (z + R u)) ∈ Q.graph at he
  rw [← map_smul,smul_add,← map_smul] at he
  have hv : A (c • v) ∈ Q.domain := (LinearPMap.mem_domain_iff).mpr ⟨_,he⟩
  have h := (LinearPMap.image_iff hv).mpr he
  rw [value,dite_eq_left hv,← h,add_sub_cancel_left]

end Atom
end BerryTabor.Canonical.Transport
