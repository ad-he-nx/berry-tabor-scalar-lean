module

public import BerryTabor.MatchingPatchAction
public import BerryTabor.MatchingPatchUnitary

@[expose] public section


/-!
# Local equality after short-mode truncation and the full comparison

Both angular truncations have an operator norm error of arbitrary order.
After applying a fixed cutoff, the relative error can be multiplied by
the now bounded principal weight.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.GrowingLower

open Set Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (lattice coord Space)
open scoped ContDiff

variable {d m : ℕ} {f : Point d → ℝ} (A : GrowingLower f) (θ : Offset d)
    (hf : ContDiff ℝ ∞ f) (a : TestCut (patch d m))

theorem short_local {h : ℝ} (hh : |h| ≤ 1) :
    A.localized θ hf a (A.shortCoupling θ) h =
      (A.cut m).shortOperator (croppedPrincipal m f) θ h * a.A θ h := by
  apply ext_basis
  rintro ⟨⟩ n
  let i : Index d := ((),n)
  let x := h • ((n:Space d)+θ h ())
  have he := (A.cut m).on_basis θ (cropped_smooth m hf) (cropped_support m f) h i
  change _ = (A.cut m).shortOperator _ θ h (a.A θ h (e () n))
  rw [a.on_mode,map_smul]
  change _ = (a.χ x:ℂ) • ((A.cut m).shortOperator _ θ h (basis Unit (lattice d) i))
  rw [he,localized,add_apply,mul_apply_eq_comp,TestCut.on_mode,TestCut.on_mode,map_smul]
  change (((f (coord d x) * a.χ x : ℝ) : ℂ) • e () n) +
      (((f (coord d x)+A.c : ℝ)*a.χ x : ℝ) : ℂ) • A.shortCoupling θ h (e () n) = _
  by_cases hx : x ∈ tsupport a.χ
  · have hd := a.inside hx
    have hu : ‖location θ h i‖ ≤ m := (show ‖coord d x‖ < (m:ℝ) from hd).le
    rw [A.short_weighted θ hh hu,show location θ h i = coord d x from rfl,crop_eq hd,
      Complex.ofReal_mul,Complex.ofReal_mul,smul_add,smul_smul,smul_smul,mul_comm,
      mul_comm _ (a.χ x:ℂ)]
    rfl
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem localized_error {R : ℝ → Operator d} (hr : Remainder (order d) (R-A.coupling θ)) :
    Remainder (order d)
      (A.localized θ hf a R - expand θ (order d) (A.cropped m) * a.A θ) := by
  have h₁ := ((hr.add (A.coupling_error θ (order d))).mul
    ((a.product (hf.add (contDiff_const (c := A.c)))).bound θ))
  rw [sub_add_sub_cancel,Nat.add_zero] at h₁
  have h₂ := ((A.cut m).short_error θ (croppedPrincipal m f) (order d)).mul (a.bound θ)
  rw [Nat.add_zero] at h₂
  obtain ⟨C,hC,h⟩ := h₁.add h₂
  refine ⟨C,hC,?_⟩
  filter_upwards [h,small] with t ht hu
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply] at ht ⊢
  refine (le_of_eq (congrArg norm ?_)).trans ht
  have he := A.short_local θ hf a hu
  rw [sub_mul,sub_mul,← he,localized,localized]
  change _ - ((A.cut m).operator _ θ t * a.A θ t) = _
  abel

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

include hf in
theorem estimate (U : ℝ → Y ≃ₗᵢ[ℂ] State d) {R : ℝ → Operator d}
    (hr : Remainder (order d) (R-A.coupling θ)) :
    MapEstimate d (fun h => transport (U h) (A.general θ R h))
      (expand θ (order d) (A.cropped m)) (a.A θ) (fun h => identify (U h).symm) :=
  MapEstimate.of_unitary U (fun h v => a.range_multiplier θ h v hf)
    (A.localized_apply θ hf a R) (A.localized_error θ hf a hr)

end BerryTabor.Toroidal.RapidModes.GrowingLower
