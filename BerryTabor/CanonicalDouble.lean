module

public import BerryTabor.CanonicalTransport

@[expose] public section


/-! # The phase difference for two modes in one canonical chart -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

def transverse (S : E m × E m → ℝ) (t : ℝ) (u : Input m × E m) :=
  S (u.1.2.1 - t • u.2,u.1.2.2.2) + ⟪u.1.2.1,u.2⟫ -
    (t / 2) * ⟪u.2,u.2⟫

def weight (a c : Input m → ℂ) (t : ℝ) (u : Input m × E m × E m) :=
  conj (a (u.1.1,u.2.2,u.1.2.1,u.1.2.2.1)) *
    c (u.1.1,u.2.2,u.1.2.1 - t • u.2.1,u.1.2.2.2)

theorem transverse_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) :
    ContDiff ℝ ∞ (transverse S t) := by
  apply ContDiff.sub
  · apply ContDiff.add
    · apply hs.comp
      fun_prop
    exact ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  exact contDiff_const.mul (ContDiff.inner ℝ contDiff_snd contDiff_snd)

theorem weight_smooth (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    ContDiff ℝ ∞ (weight a c t) := by
  unfold weight
  apply ContDiff.mul
  · exact Complex.conjCLE.contDiff.comp (ha.comp (by fun_prop))
  exact hc.comp (by fun_prop)


theorem difference (ht : t ≠ 0) (S : E m × E m → ℝ) (h : ℝ)
    (x η I J v : E m) :
    phase S t (x,η - t • v,J) - phase S t (x,η,I) =
    (transverse S t ((h,η,I,J),v) - transverse S t ((h,η,I,J),0) - ⟪x,v⟫)
      + (S (η,J) - S (η,I)) := by
  simp only [phase,transverse,smul_zero,sub_zero,inner_zero_right,mul_zero,add_zero,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x v,real_inner_comm η v]
  field_simp
  ring

theorem weight_compact (ha : HasCompactSupport a) (hc : HasCompactSupport c) (ht : t ≠ 0) :
    HasCompactSupport (weight a c t) := by
  let g (u : Input m × Input m) :=
    ((u.1.1,u.1.2.2.1,u.1.2.2.2,u.2.2.2.2),t⁻¹ • (u.1.2.2.1-u.2.2.2.1),u.1.2.1)
  have hg : Continuous g := by unfold g; fun_prop
  refine HasCompactSupport.of_support_subset_isCompact ((ha.prod hc).image hg) ?_
  rintro ⟨⟨h,η,I,J⟩,v,x⟩ hu
  have h₁ : a (h,x,η,I) ≠ 0 := fun h' => hu (by simp [weight,h'])
  have h₂ : c (h,x,η - t • v,J) ≠ 0 := right_ne_zero_of_mul hu
  exact ⟨((h,x,η,I),h,x,η-t • v,J),⟨subset_closure h₁,subset_closure h₂⟩,
    by simp [g,inv_smul_smul₀ ht]⟩

end BerryTabor.Canonical

