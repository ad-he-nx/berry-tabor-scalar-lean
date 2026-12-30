module

public import BerryTabor.DivisionMomentCap

@[expose] public section


/-! # Spatial bounds for the left quantization of a polynomially bounded symbol -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

namespace Tail
variable {k : ℕ} {K : Set (E d)} {C h : ℝ} {a : E d × E d → ℂ}

structure Estimate (a : E d × E d → ℂ) (K : Set (E d)) (k : ℕ) (C : ℝ) : Prop where
  continuous : Continuous a
  foot : ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0
  major : ∀ x ξ, ‖a (x,ξ)‖ ≤ C * (1 + ‖ξ‖)^k

def term (a : E d × E d → ℂ) (h : ℝ) (u : Amp d) (x t : E d) :=
  (𝓕 u) t * (a (x,h • t) * Bilinear.oscillation 1 ⟪x,t⟫)

def action (a : E d × E d → ℂ) (h : ℝ) (u : Amp d) (x : E d) := ∫ t, term a h u x t

namespace Estimate
variable (ha : Estimate a K k C) (hh : ‖h‖ ≤ 1) (u : Amp d)
include ha

theorem point (h : ℝ) (x t : E d) :
    ‖term a h u x t‖ ≤ C * (‖(𝓕 u) t‖ * (1 + ‖h • t‖)^k) := by
  simp only [term,norm_mul,norm_osc,mul_one]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (ha.major x (h • t)) (norm_nonneg _)

theorem term_continuous (h : ℝ) (x : E d) :
    Continuous (term a h u x) := by
  have hc := ha.continuous
  have hf := (𝓕 u).continuous
  unfold term Bilinear.oscillation
  fun_prop

theorem action_zero (h : ℝ) {x : E d} (hx : x ∉ K) : action a h u x = 0 := by
  simp [action,term,ha.foot _ hx]

include hh

theorem term_integrable (x : E d) : Integrable (term a h u x) :=
  ((moment_integrable k u hh).const_mul C).mono' (ha.term_continuous u h x).aestronglyMeasurable
    (.of_forall (ha.point u h x))

theorem action_point (x : E d) :
    ‖action a h u x‖ ≤ C * moment k h u := by
  rw [action,moment,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (ha.term_integrable hh u x).norm ((moment_integrable k u hh).const_mul C)
      (ha.point u h x))

theorem action_continuous : Continuous (action a h u) := by
  refine continuous_of_dominated (F := term a h u)
    (fun x => (ha.term_continuous u h x).aestronglyMeasurable)
    (fun x => .of_forall (ha.point u h x)) ((moment_integrable k u hh).const_mul C) ?_
  have hc := ha.continuous
  filter_upwards with t
  unfold term Bilinear.oscillation
  fun_prop

theorem action_mem (hk : IsCompact K) : MemLp (action a h u) 2 volume :=
  (ha.action_continuous hh u).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hk fun _ hx =>
      Classical.byContradiction fun hn => hx (ha.action_zero u h hn))

theorem action_sub (v : Amp d) (x : E d) :
    action a h (u-v) x = action a h u x - action a h v x := by
  rw [action,action,action,← integral_sub (ha.term_integrable hh u x) (ha.term_integrable hh v x)]
  have he : 𝓕 (u - v) = 𝓕 u - 𝓕 v := by
    rw [sub_eq_add_neg,FourierTransform.fourier_add,FourierTransform.fourier_neg,← sub_eq_add_neg]
  simp [term,he,sub_mul]

end Estimate
end Tail
end BerryTabor.Canonical.Transport.Plane
