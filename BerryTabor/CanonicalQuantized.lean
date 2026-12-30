module

public import BerryTabor.CanonicalOperator

@[expose] public section


/-! # An L² graph operator with a full summable Gram expansion -/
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

structure Quantized (F : Patch q p r t) where
  a : Input m → ℂ
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  inside : ∀ u ∈ tsupport a, u.2.2 ∈ F.D
  b : Actions m → ℂ
  smooth_b : ContDiff ℝ ∞ b
  compact_b : HasCompactSupport b
  pair : ∀ h : ℝ, 0 < h → ∀ I J, pairing F.S t a a h I J =
    ((t:ℂ)*h)^m * angularIntegral b h I J
  leading : ∀ᶠ u in 𝓝 r, b ((0,u.2,u.2),u.1) = 1

theorem quantize (h : ∀ᶠ u in 𝓝 r, CanonicalAt q p u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ F : Patch q p r t, Nonempty (Quantized F) := by
  filter_upwards [patches h] with t ⟨F⟩
  obtain ⟨a,b,ha,ka,hi,hb,kb,hf,hu⟩ := F.normalized
  exact ⟨F,⟨a,ha,ka,hi,b,hb,kb,hf,hu⟩⟩

namespace Quantized
variable (Q : Quantized F)

def A (θ : Offset m) := operator F.smooth Q.smooth Q.compact t θ

def gram := angularExpansion Q.smooth_b Q.compact_b

theorem entry (θ : Offset m) {h : ℝ} (hh : 0 < h) (z w : Label m) :
    inner ℂ (Q.A θ h (mFourierLp 2 (z+w))) (Q.A θ h (mFourierLp 2 z)) =
      Q.gram.value h (Stationary.midpoint θ h z w) w := by
  rw [A,operator_column _ _ _ _ _ hh,operator_column _ _ _ _ _ hh,gram,
    angularExpansion_value _ _ _ hh]
  exact normalized_inner _ _ _ _ _ F.pos hh _ _ (Q.pair h hh _ _)

theorem expansion (k : ℕ) :
    ∃ B : Label m → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
      ∀ θ : Offset m, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z w : Label m,
        ‖inner ℂ (Q.A θ h (mFourierLp 2 (z+w))) (Q.A θ h (mFourierLp 2 z)) -
          ∑ i ∈ Finset.range k, (h:ℂ)^i * Q.gram.coeff i (Stationary.midpoint θ h z w) w‖ ≤
            B w * h^k := by
  obtain ⟨B,hB,hb,he⟩ := Q.gram.error k
  refine ⟨B,hB,hb,fun θ h hh hh' z w => ?_⟩
  rw [Q.entry θ hh]
  exact he h hh hh' _ w

end Quantized
end BerryTabor.Canonical
