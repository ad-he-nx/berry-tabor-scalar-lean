module

public import BerryTabor.CanonicalProduct

@[expose] public section


/-! # Summable asymptotic expansions of arbitrary local column products -/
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
variable {C D} (R : Product C D)
def series := angularExpansion R.smooth R.compact

theorem entry (θ : Offset m) {h : ℝ} (hh : 0 < h) (z w : Label m) :
    inner ℂ (C.A θ h (mFourierLp 2 (z+w))) (D.A θ h (mFourierLp 2 z)) =
      R.series.value h (Stationary.midpoint θ h z w) w := by
  rw [A,A,operator_column _ _ _ _ _ hh,operator_column _ _ _ _ _ hh,series,
    angularExpansion_value _ _ _ hh]
  exact normalized_inner _ _ _ _ _ F.pos hh _ _ (R.pair h hh _ _)

theorem expansion (k : ℕ) :
    ∃ B : Label m → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
      ∀ θ : Offset m, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z w : Label m,
        ‖inner ℂ (C.A θ h (mFourierLp 2 (z+w))) (D.A θ h (mFourierLp 2 z)) -
          ∑ i ∈ Finset.range k, (h:ℂ)^i * R.series.coeff i (Stationary.midpoint θ h z w) w‖ ≤
            B w * h^k := by
  obtain ⟨B,hB,hb,he⟩ := R.series.error k
  refine ⟨B,hB,hb,fun θ h hh hh' z w => ?_⟩
  rw [R.entry θ hh]
  exact he h hh hh' _ w

local instance productCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance productProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem matrices (θ : Offset m) (k : ℕ) (s : Polar.Amplitudes m)
    (hs : ∀ i < k, ∀ x w, R.series.coeff i x w =
      mFourierCoeff (fun v => (s i x v : ℂ)) w) :
    Polar.Matrices k θ (Polar.pair (C.A θ) (D.A θ)) s := by
  refine Stationary.Compression.matrices ⟨R.series,hs,fun _ => 0,summable_zero,fun _ => le_rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  intro z w
  rw [R.entry θ hh,sub_self,norm_zero,zero_mul]


end Product
end Window.Column
end BerryTabor.Canonical