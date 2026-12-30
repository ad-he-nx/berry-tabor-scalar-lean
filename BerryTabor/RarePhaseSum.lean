module

public import BerryTabor.RarePhaseExp

@[expose] public section


/-!
# Rapid harmonics with linear translations

Rapid decay of all derivatives survives multiplication by the
phase increment and restriction to the slanted plane v = h k.
Consequently the translated sum is smooth, including at h = 0.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}

structure Fast (f : lattice d → E → ℂ) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (f k)
  bound : ∀ n N : ℕ, ∃ B : lattice d → ℝ, Summable B ∧ ∀ k x,
    ‖iteratedFDeriv ℝ n (f k) x‖ * (1+‖k‖)^N ≤ B k

namespace Fast

variable {f g : lattice d → E → ℂ}

theorem tsum (hf : Fast f) : ContDiff ℝ ∞ (fun x => ∑' k, f k x) := by
  choose B hB hb using fun n => hf.bound n 0
  simp only [pow_zero,mul_one] at hb
  exact contDiff_tsum (v := B) (N := ⊤) hf.smooth (fun n _ => hB n) (fun n k x _ => hb n k x)

theorem summable (hf : Fast f) (x : E) : Summable (fun k => f k x) := by
  obtain ⟨B,hB,hb⟩ := hf.bound 0 0
  exact hB.of_norm_bounded fun k => by simpa using hb k x

theorem mul (hf : Fast f) (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : lattice d) x,
      ‖iteratedFDeriv ℝ n (g k) x‖ ≤ C * (1+‖k‖)^n) :
    Fast (fun k x => g k x * f k x) where
  smooth k := (hg k).mul (hf.smooth k)
  bound n N := by
    choose C hC hc using hb
    choose B hB h using fun i => hf.bound (n-i) (i+N)
    let D (k : lattice d) := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * B i k
    refine ⟨D,summable_sum fun i _ => (hB i).mul_left _,fun k x => ?_⟩
    refine (mul_le_mul_of_nonneg_right
      (norm_iteratedFDeriv_mul_le (hg k) (hf.smooth k) x (by simp : (n : ℕ∞ω) ≤ ∞))
      (by positivity : 0 ≤ (1+‖k‖)^N)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i k x)
      (mul_nonneg (Nat.cast_nonneg _) (hC i)))
    rw [pow_add]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc i k x) (Nat.cast_nonneg _)) (norm_nonneg _))
      (by positivity : 0 ≤ (1+‖k‖)^N)).trans_eq ?_
    ring

theorem scalar (hf : Fast f) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Fast (fun k x => u x * f k x) := by
  apply hf.mul (fun _ => hu)
  intro n
  obtain ⟨B,hB,hb⟩ := derivative_bound hu hc n
  exact ⟨B,hB,fun k x => (hb n le_rfl x).trans
    (le_mul_of_one_le_right hB (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))⟩

theorem oscillate (hf : Fast f) {u : E → Space d →L[ℝ] ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Fast (fun k x => oscillation u k x * f k x) :=
  hf.mul (oscillation_smooth hu) (oscillation_bound hu hc)

theorem restrict (hf : Fast f) (g : lattice d → F →L[ℝ] E)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, ‖g k‖ ≤ C*(1+‖k‖)) :
    Fast (fun k x => f k (g k x)) where
  smooth k := (hf.smooth k).comp (g k).contDiff
  bound n N := by
    obtain ⟨B,hB,hb⟩ := hf.bound n (n+N)
    refine ⟨fun k => C^n * B k,hB.mul_left _,fun k x => ?_⟩
    have hh := (compose_bound (g k) (hf.smooth k) n x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg k) n) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (1+‖k‖)^N)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb k (g k x)) (by positivity))
    rw [mul_pow,pow_add]
    exact le_of_eq (by ring)

theorem comp (hf : Fast f) (g : F →L[ℝ] E) : Fast (fun k x => f k (g x)) :=
  hf.restrict (fun _ => g) (norm_nonneg g) (fun _ =>
    le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))

theorem factor {D : Set (Space d)} (b : Polar.Factor D) :
    Fast (fun k x => b.harmonics () x k) where
  smooth k := (b.rapid.good k).smooth ()
  bound n N := by
    obtain ⟨B,hB,_,hb⟩ := b.rapid.dominated n N
    exact ⟨B,hB,fun k => hb k ()⟩

end Fast
end BerryTabor.PhaseShift
