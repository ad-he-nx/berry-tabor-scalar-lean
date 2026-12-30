module

public import BerryTabor.LeftAction

@[expose] public section


/-! # Exact phase factorization in the action of a left-quantized symbol -/
noncomputable section
namespace BerryTabor.Left
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {φ : E m × Z → ℝ} {a : Params m Z → ℂ} {b : Data m → ℂ}

theorem character (h s r : ℝ) :
    Bilinear.oscillation h (s+r) =
      Bilinear.oscillation h s * Bilinear.oscillation h r := by
  simp only [Bilinear.oscillation,Complex.ofReal_add,mul_add,add_div,Complex.exp_add]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem factor (φ : E m × Z → ℝ) (a : Params m Z → ℂ) (b : Data m → ℂ)
    (h : ℝ) (x : E m) (z : Z) :
    action b h x (wave φ a h z) =
      Bilinear.integral (displaced φ) (product a b) (h,x,z) h *
        Bilinear.oscillation h (φ (x,z)) := by
  rw [action,Bilinear.integral,div_mul_eq_mul_div,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  simp only [wave,displaced,product,add_zero,mul_assoc,← character]
  rw [show φ (x+r.1,z) - φ (x,z) - ⟪r.2,r.1⟫ + φ (x,z) =
    φ (x+r.1,z) + -⟪r.2,r.1⟫ by abel]


theorem momentum (hφ : ContDiff ℝ ∞ φ) (x : E m) (z : Z) (v : E m) (h : ℝ) :
    ⟪Bilinear.mean (displaced φ) ((h,x,z),0),v⟫ =
      fderiv ℝ φ (x,z) (v,0) := by
  let w : Params m Z := (h,x,z)
  change InnerProductSpace.toDual ℝ (E m) (Bilinear.mean (displaced φ) (w,0)) v = _
  rw [Bilinear.mean,LinearIsometryEquiv.apply_symm_apply,Bilinear.quotient_zero]
  let L : Params m Z × E m → E m × Z := fun r => (r.1.2.1 + r.2,r.1.2.2)
  have hs := hasFDerivAt_fst (𝕜 := ℝ) (p := (w,(0:E m)))
  have he := ((hφ.differentiable (by simp)) (L (w,0))).hasFDerivAt.comp (w,0)
    ((hs.snd.fst.add hasFDerivAt_snd).prodMk hs.snd.snd)
  rw [show fderiv ℝ (displaced φ) (w,0) = _ from he.fderiv]
  simp [L,w]

end BerryTabor.Left
