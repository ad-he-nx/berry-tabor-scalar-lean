module

public import BerryTabor.CanonicalGraph
public import BerryTabor.CanonicalProductSeries

@[expose] public section


/-!
# Simultaneous construction of all three local compressions

The phase, density and input column can be chosen before the symbol,
order of truncation and twist. Every product carries an exact angular
amplitude and the summable estimate of Product.expansion.
-/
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


theorem bounded (θ : Offset m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖C.A θ h‖ ≤ K := by
  obtain ⟨R⟩ := C.product C
  obtain ⟨B,hB,hb⟩ := (R.matrices θ 0 0 (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).bound
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  exact ⟨B,hB,by simpa only [pow_zero,mul_one] using hb⟩

/-- All three matrices come from actual columns in the same patch. -/
theorem compressions (hu : C.normalized) {b : Left.Data m → ℂ}
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ (D : W.Column) (G : Product C C) (L : Product C D) (N : Product D D),
      C.Image D b ∧
      (∀ P, Realizes P b → (∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed) →
        ∀ θ, Polar.Graph P (C.A θ) (D.A θ)) ∧
      ∀ᶠ u in 𝓝 r, G.b ((0,u.2,u.2),u.1) = 1 ∧
        L.b ((0,u.2,u.2),u.1) = b (0,q u,p u) ∧
        N.b ((0,u.2,u.2),u.1) = conj (b (0,q u,p u)) * b (0,q u,p u) := by
  obtain ⟨D,hi⟩ := C.image hb hcb
  obtain ⟨G⟩ := C.product C
  obtain ⟨L⟩ := C.product D
  obtain ⟨N⟩ := D.product D
  refine ⟨D,G,L,N,hi,fun _ hp hcl => hi.graph hp hcl,?_⟩
  filter_upwards [G.leading,hu,hi.principal hu L,hi.square hu N] with u hg hh hl hn
  exact ⟨hg.trans hh,hl,hn⟩

end Window.Column

theorem local_quantization (h : ∀ᶠ u in 𝓝 r, CanonicalAt q p u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (F : Patch q p r t) (W : Window F) (C : W.Column),
      C.normalized ∧ ∀ θ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖C.A θ h‖ ≤ K := by
  filter_upwards [patches h] with t ⟨F⟩
  obtain ⟨W⟩ := F.window
  obtain ⟨C,hC⟩ := W.choose
  exact ⟨F,W,C,hC,C.bounded⟩

end BerryTabor.Canonical
