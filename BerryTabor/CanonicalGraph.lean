module

public import BerryTabor.CanonicalImage

@[expose] public section


/-! # The physical graph on the operator synthesized from one patch -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} {W : Window F}

open Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

namespace Window.Column
variable (C D : W.Column)

open PhaseShift Toroidal.FourierLocal

def Realizes (P : ℝ → PhysicalSpace m →ₗ.[ℂ] PhysicalSpace m) (b : Left.Data m → ℂ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v : E m → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∀ hu : MemLp u 2 volume, ∀ hv : MemLp v 2 volume,
      (∀ x, Left.action b h x u = v x) → (hu.toLp u,hv.toLp v) ∈ (P h).graph

theorem regular (h : ℝ) (J : E m) :
    ContDiff ℝ ∞ (state F.S t C.a h J) ∧ HasCompactSupport (state F.S t C.a h J) := by
  rw [funext (state_eq F.smooth C.smooth t h J)]
  exact ⟨smooth_packet _ (smooth_phase F.smooth t) C.smooth C.compact h,
    (C.compact.image (continuous_fst.comp continuous_snd)).of_isClosed_subset
    (isClosed_tsupport _) (support_packet _ _ C.compact h)⟩

variable {C D}

theorem Image.graph {b : Left.Data m → ℂ} (hi : C.Image D b)
    {P : ℝ → PhysicalSpace m →ₗ.[ℂ] PhysicalSpace m} (hp : Realizes P b)
    (hc : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed) (θ : Offset m) :
    Polar.Graph P (C.A θ) (D.A θ) := by
  apply graph_of_columns hc
  filter_upwards [hp,self_mem_nhdsWithin] with h hh (h' : 0 < h)
  intro n
  rw [A,A,operator,operator,synth_apply (finite_vectors _ _ _ _ _ h'),
    synth_apply (finite_vectors _ _ _ _ _ h')]
  let J := point θ h n
  obtain ⟨hu,hu'⟩ := C.regular h J
  have he := hh _ _ hu hu' (state_mem F.smooth C.smooth C.compact t h J)
    (state_mem F.smooth D.smooth D.compact t h J) (hi.1 h h' J)
  exact (P h).graph.smul_mem (columnScale m t h) he

end Window.Column
end BerryTabor.Canonical
