module

public import BerryTabor.RarePolarDifferences

@[expose] public section


/-!
# Disjoint physical tubes

We only test the matrix element of the original graph quantizers
at a pair of characters whose shifted actions are in the supports.
No operator estimate or pseudodifferential cutoff is part of that
entrywise hypothesis.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)
open RapidModes (TestCut)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d : ℕ} {S T D E : Set (Space d)} {θ η : Offset d}
    {A L : Map (Angular.Physical d) Y}

def Separated (θ η : Offset d) (A L : Map (Angular.Physical d) Y) (S T : Set (Space d)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
    actionPoint θ h z ∈ S → actionPoint η h w ∈ T →
    ‖inner ℂ (A h (mFourierLp 2 z)) (L h (mFourierLp 2 w))‖ ≤ C*h^(d+(d+1))

theorem overlap_character (θ η : Offset d) (A L : Map (Angular.Physical d) Y)
    (a : TestCut D) (b : TestCut E) (h : ℝ) (z w : Label d) :
    ‖inner ℂ (e () (integerAction d z))
      (Overlap (fourier A) (fourier L) (a.A θ) (b.A η) h (e () (integerAction d w)))‖ =
    ‖a.χ (actionPoint θ h z)‖ * (‖b.χ (actionPoint η h w)‖ *
      ‖inner ℂ (A h (mFourierLp 2 z)) (L h (mFourierLp 2 w))‖) := by
  rw [Overlap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    a.on_mode,b.on_mode,map_smul,map_smul,fourier_apply,fourier_apply,
    inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
    Complex.norm_real,Complex.norm_real]
  rfl

theorem Separated.overlap (a : TestCut D) (b : TestCut E)
    (ht : Separated θ η A L (tsupport a.χ) (tsupport b.χ)) :
    Remainder (d+1) (Overlap (fourier A) (fourier L) (a.A θ) (b.A η)) := by
  obtain ⟨C,hC,hc⟩ := ht
  obtain ⟨B,hb⟩ := a.compact.exists_bound_of_continuous a.smooth.continuous
  obtain ⟨F,hf⟩ := b.compact.exists_bound_of_continuous b.smooth.continuous
  have hB := (norm_nonneg _).trans (hb 0)
  have hF := (norm_nonneg _).trans (hf 0)
  obtain ⟨R,Λ,hR,hh⟩ := difference_count a.compact b.compact θ η
  refine ⟨R*(B*(F*C)),by positivity,?_⟩
  filter_upwards [hh,hc,self_mem_nhdsWithin] with h hh hc (hp : 0 < h)
  refine le_trans (schur_finite (Λ h) (C := B*(F*(C*h^(d+(d+1))))) (by positivity) ?_) ?_
  · intro z w
    rw [overlap_character]
    by_cases hz : actionPoint θ h (z+w) ∈ tsupport a.χ
    · by_cases hw : actionPoint η h z ∈ tsupport b.χ
      · rw [ite_eq_left (hh.2 z w hz hw)]
        exact mul_le_mul (hb _) (mul_le_mul (hf _) (hc _ _ hz hw) (norm_nonneg _) hF)
          (by positivity) hB
      · rw [image_eq_zero_of_notMem_tsupport hw,norm_zero,zero_mul,mul_zero]
        split <;> positivity
    rw [image_eq_zero_of_notMem_tsupport hz,norm_zero,zero_mul]
    split <;> positivity
  · rw [pow_add]
    calc
      _ = (h^d * ((Λ h).card : ℝ)) * (B*(F*C))*h^(d+1) := by ring
      _ ≤ _ := by gcongr; exact hh.1

end BerryTabor.Polar
