module

public import BerryTabor.CanonicalFlip

@[expose] public section


/-! # Hermiticity of the local Weyl coefficients for a symmetric physical symbol -/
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

namespace Product
variable {C D}


def Hermitian (R : Product C D) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x w, R.series.value h x (-w) = conj (R.series.value h x w)

theorem self_hermitian (R : Product C C) : R.Hermitian := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact R.flip R hh

theorem hermitian_of_image (R : Product C D) {b : Left.Data m → ℂ} (hi : C.Image D b)
    {P : ℝ → PhysicalSpace m →ₗ.[ℂ] PhysicalSpace m} (hp : Realizes P b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsFormalAdjoint (P h)) : R.Hermitian := by
  obtain ⟨T⟩ := D.product C
  filter_upwards [hp,hs,self_mem_nhdsWithin] with h ha hS (hh : 0 < h)
  intro x w
  rw [R.flip T hh]
  obtain ⟨θ,rfl⟩ := center_twist hh x w
  rw [← T.entry θ hh,← R.entry θ hh]
  have hg (j : Label m) :
      ∃ hu : C.A θ h (mFourierLp 2 j) ∈ (P h).domain,
        P h ⟨_,hu⟩ = D.A θ h (mFourierLp 2 j) := by
    let J := Polar.actionPoint θ h j
    obtain ⟨hu,hu'⟩ := C.regular h J
    have he := ha _ _ hu hu' (state_mem F.smooth C.smooth C.compact t h J)
      (state_mem F.smooth D.smooth D.compact t h J) (hi.1 h hh J)
    have hg : (C.A θ h (mFourierLp 2 j),D.A θ h (mFourierLp 2 j)) ∈ (P h).graph := by
      rw [A,A,operator_column _ _ _ _ _ hh,operator_column _ _ _ _ _ hh]
      exact (P h).graph.smul_mem (columnScale m t h) he
    obtain ⟨u,hu,hv⟩ := (P h).mem_graph_iff.mp hg
    change (u : PhysicalSpace m) = C.A θ h (mFourierLp 2 j) at hu
    exact ⟨hu ▸ u.property,by simpa only [← hu] using hv⟩
  obtain ⟨hc,he⟩ := hg (0+w)
  obtain ⟨hd,hf⟩ := hg 0
  rw [← he,← hf]
  exact congrArg (starRingEnd ℂ) (hS ⟨_,hc⟩ ⟨_,hd⟩)

end Product
end Window.Column
end BerryTabor.Canonical
