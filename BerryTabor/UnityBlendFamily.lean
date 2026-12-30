module

public import BerryTabor.UnityBlendBound
public import BerryTabor.UnityBlendSmooth

@[expose] public section


/-! # Uniform estimates on angular extensions with parameters -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

open Stationary
variable {q : ℝ → E d → E d → ℂ} {O V : Set (E d)} {o : Point d}

namespace EuclideanEstimates

namespace Frame

variable (W : Frame V O o)


theorem family {α : Type} {L : Filter ℝ}
    (u : ℝ → α → Point d → ℂ) (w : ℝ → α → ℝ)
    (hw : ∀ᶠ h in L, ∀ ξ, 0 ≤ w h ξ)
    (hs : ∀ᶠ h in L, ∀ ξ, ContDiff ℝ ∞ (u h ξ))
    (hu : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in L,
      ∀ ξ y, ‖iteratedFDeriv ℝ n (u h ξ) y‖ ≤ C * w h ξ)
    (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in L,
      ∀ ξ y, ‖iteratedFDeriv ℝ n (W.lift (u h ξ)) y‖ ≤ B * w h ξ := by
  obtain ⟨A,hA,ha⟩ := W.lift_bound n
  choose C hC hc using hu
  let D := ∑ j ∈ Finset.range (n+1), C j
  have hd : 0 ≤ D := Finset.sum_nonneg fun j _ => hC j
  refine ⟨A*D,mul_nonneg hA hd,?_⟩
  filter_upwards [hw,hs,(eventually_all_finite (finite_Iic n)).mpr (fun i _ => hc i)]
    with h hp hs' hh ξ y
  rw [mul_assoc]
  refine ha (u h ξ) _ (hs' _) (fun j hj z => ?_) _
  exact (hh j hj ξ z).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ => hC i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (hp ξ))

variable (ha : EuclideanBounds q r)

include ha

theorem smooth_slices : ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ ξ, ContDiff ℝ ∞ (inCoordinates q h ξ) := by
  filter_upwards [ha.smooth] with h hh ξ
  exact hh.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_periodic : ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ ξ, ContDiff ℝ ∞ (W.lift (inCoordinates q h ξ)) := by
  filter_upwards [ha.smooth] with h hh ξ
  exact (W.smooth_lift hh).comp (contDiff_const.prodMk contDiff_id)

theorem derivative (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
      ∀ y ξ, ‖iteratedFDeriv ℝ n (W.lift (inCoordinates q h ξ)) y‖ ≤ C * symbolWeight r ξ := by
  obtain ⟨C,hC,hc⟩ := W.family (inCoordinates q) (fun _ => symbolWeight r)
    (.of_forall fun _ ξ => (symbolWeight_pos _ _).le) (smooth_slices ha) ha.derivative n
  exact ⟨C,hC,hc.mono fun _ hh y ξ => hh ξ y⟩

theorem remainder (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ y ξ, ‖iteratedFDeriv ℝ n (W.lift (inCoordinates q h ξ)) y -
        iteratedFDeriv ℝ n (W.lift (inCoordinates q 0 ξ)) y‖ ≤ h * (C * symbolWeight r ξ) := by
  have hs := smooth_slices ha
  have hz := hs.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  let u := fun h ξ => inCoordinates q h ξ - inCoordinates q 0 ξ
  let w := fun h ξ => h * symbolWeight (d := d) r ξ
  have hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ξ, 0 ≤ w h ξ :=
    by
      filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h) ξ
      exact mul_nonneg hp.le (symbolWeight_pos _ _).le
  have hs' : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ξ, ContDiff ℝ ∞ (u h ξ) :=
    (hs.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).mono fun _ hh ξ =>
      (hh ξ).sub (hz ξ)
  have he (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ ξ y, ‖iteratedFDeriv ℝ j (u h ξ) y‖ ≤ C * w h ξ := by
    obtain ⟨C,hC,hc⟩ := ha.remainder j
    exact ⟨C,hC,hc.mono fun _ hh _ _ => (hh _ _).trans_eq (mul_left_comm _ _ _)⟩
  obtain ⟨C,hC,hc⟩ := W.family u w hw hs' he n
  have ht := W.smooth_periodic ha
  have ht' := ht.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,ht.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with h hh hh' y ξ
  rw [← iteratedFDeriv_sub_apply (((hh' ξ).of_le (by simp)).contDiffAt)
    (((ht' ξ).of_le (by simp)).contDiffAt),W.sub,mul_left_comm]
  exact hh ξ y

end Frame
end EuclideanEstimates
end BerryTabor.Toroidal.FourierLocal
