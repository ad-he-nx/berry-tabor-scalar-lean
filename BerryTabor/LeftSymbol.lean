module

public import BerryTabor.LeftPrincipal
public import BerryTabor.BilinearSymbol

@[expose] public section


/-! # Exact composition with a compact-momentum semiclassical left symbol -/
noncomputable section
namespace BerryTabor.Left
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {φ : E m × Z → ℝ} {a : Params m Z → ℂ} {b : Data m → ℂ}

variable [FiniteDimensional ℝ Z]

/-- The output retains the phase. Its new amplitude is smooth, compactly supported,
and has the usual principal symbol at zero. -/
theorem compose (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ c : Params m Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ h : ℝ, 0 < h → ∀ x z, action b h x (wave φ a h z) = wave φ c h z x) ∧
      (∀ x z ξ, (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) →
        c (0,x,z) = b (0,x,ξ) * a (0,x,z)) := by
  let τ := ContinuousLinearMap.fst ℝ ℝ (E m × Z)
  have hf := displaced_smooth hφ
  have hc := product_compact hca hcb
  have hs := product_smooth ha hb
  refine ⟨Bilinear.symbol hf hc hs τ,Bilinear.smooth_symbol hf hc hs τ,
    Bilinear.compact_symbol hf hc hs τ,?_,?_⟩
  · intro h hh x z
    rw [factor,wave,Bilinear.exact_symbol hf hc hs τ _ hh]
    rfl

  · intro x z ξ hξ
    rw [Bilinear.zero_symbol hf hc hs τ _ rfl]
    have he : Bilinear.mean (displaced φ) ((0,x,z),0) = ξ := by
      let g := Bilinear.mean (displaced φ) ((0,x,z),0)
      have hh : ⟪g-ξ,g-ξ⟫ = 0 := by
        rw [inner_sub_left,momentum hφ,hξ,sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
    simp only [product,he,add_zero]

end BerryTabor.Left

