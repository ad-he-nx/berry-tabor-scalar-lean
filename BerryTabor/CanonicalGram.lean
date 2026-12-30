module

public import BerryTabor.CanonicalQuantized
public import BerryTabor.RarePolarTransfer

@[expose] public section


/-! # Local Gram matrix estimate and the uniform operator bound -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} (W : Window F)
open Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

namespace Quantized
variable (Q : Quantized F)

local instance quantizedCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance quantizedProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem matrices (θ : Offset m) (k : ℕ) (s : Polar.Amplitudes m)
    (hs : ∀ i < k, ∀ x w, Q.gram.coeff i x w =
      mFourierCoeff (fun v => (s i x v : ℂ)) w) :
    Polar.Matrices k θ (Polar.pair (Q.A θ) (Q.A θ)) s := by
  refine Stationary.Compression.matrices ⟨Q.gram,hs,fun _ => 0,summable_zero,fun _ => le_rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  intro z w
  rw [Q.entry θ hh,sub_self,norm_zero,zero_mul]

theorem bounded (θ : Offset m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖Q.A θ h‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := (Q.matrices θ 0 0 (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).bound
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  exact ⟨B,hB,by simpa only [pow_zero,mul_one] using hb⟩

end Quantized
end BerryTabor.Canonical
