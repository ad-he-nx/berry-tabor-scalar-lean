module

public import BerryTabor.MatchingLocalFourierPacket

@[expose] public section


/-!
# Compact representatives of a local symbol near a Lagrangian state

The cutoff retains a fixed bounded frequency ball and the full leading
symbol on the support of the input amplitude.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular Stationary
open Rare.Box (Point Label)
open scoped ContDiff RealInnerProductSpace FourierTransform

variable {d : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ}

variable {b : Left.Data d → ℂ} {K : Set (E d)}

theorem leading_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport a) :
    ∃ B : ℝ, ∀ x z ξ, a (0,x,z) ≠ 0 →
      (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) → ‖ξ‖ ≤ B := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (((hφ.continuous_fderiv (by simp)).comp
      (continuous_snd : Continuous (Prod.snd (α := ℝ) (β := E d × Z)))).continuousOn)
  refine ⟨B,fun x z ξ hx hξ => ?_⟩
  have hb : ‖fderiv ℝ φ (x,z)‖ ≤ B := hB (0,x,z) (subset_closure hx)
  by_cases he : ξ = 0
  · rw [he,norm_zero]; exact (norm_nonneg _).trans hb
  have hu := (fderiv ℝ φ (x,z)).le_opNorm (ξ,0)
  rw [hξ,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),
    Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),sq] at hu
  exact (le_of_mul_le_mul_right hu (norm_pos_iff.mpr he)).trans hb

theorem crop (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hK : IsCompact K) (R : ℝ) :
    ∃ c : Left.Data d → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ h ∈ Icc (0:ℝ) 1, ∀ x ∈ K, ∀ ξ, ‖ξ‖ ≤ R → c (h,x,ξ) = b (h,x,ξ)) ∧
      (∀ x ∈ K, ∀ z ξ, (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) →
        c (0,x,ξ) * a (0,x,z) = b (0,x,ξ) * a (0,x,z)) ∧
      (∀ p, ‖b p - c p‖ ≤ ‖b p‖) := by
  obtain ⟨D,hD⟩ := leading_bound hφ hc
  let T := Icc (0:ℝ) 1 ×ˢ K ×ˢ Metric.closedBall (0:E d) (max R D)
  have ht : IsCompact T := isCompact_Icc.prod (hK.prod (isCompact_closedBall _ _))
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp ht.isBounded
  let M := max r 1
  let β : ContDiffBump (0 : Left.Data d) :=
    ⟨M,M+1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),lt_add_one _⟩
  let c (p) := (β p:ℂ) * b p
  have he (h) (hh : h ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ K) (ξ) (hξ : ‖ξ‖ ≤ max R D) :
      c (h,x,ξ) = b (h,x,ξ) := by
    have hu : (h,x,ξ) ∈ T := ⟨hh,hx,by simpa only [Metric.mem_closedBall,dist_zero_right]⟩
    have hv : (h,x,ξ) ∈ Metric.ball 0 β.rIn := Metric.ball_subset_ball (le_max_left _ _) (hr hu)
    unfold c
    rw [(β.eventuallyEq_one_of_mem_ball hv).eq_of_nhds,Pi.one_apply,Complex.ofReal_one,one_mul]
  have hs : ContDiff ℝ ∞ c := (Complex.ofRealCLM.contDiff.comp β.contDiff).mul hb
  have hcc : HasCompactSupport c :=
    (β.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  refine ⟨c,hs,hcc,fun h hh x hx ξ hξ => he h hh x hx ξ (hξ.trans (le_max_left _ _)),?_,?_⟩
  · intro x hx z ξ hξ
    by_cases hz : a (0,x,z) = 0
    · simp [hz]
    rw [he 0 (left_mem_Icc.mpr zero_le_one) x hx ξ ((hD x z ξ hz hξ).trans (le_max_right _ _))]
  intro p
  have hu : b p - c p = ((1-β p:ℝ):ℂ)*b p := by
    simp [c,sub_mul]
  rw [hu,norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr (show β p ≤ 1 from β.le_one))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (show 0 ≤ β p from β.nonneg))

end BerryTabor.Toroidal.FourierLocal
