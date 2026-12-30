module

public import BerryTabor.RareEvents

@[expose] public section


/-!
# Passing from first and second moment estimates to a limiting mean

The cube and site sets, and even the probability spaces, may vary with
the limiting parameter. The estimates use the integrated first-moment
discrepancy and a uniform bound only on the *individual* cube masses.
-/

open Filter MeasureTheory Finset
open scoped Topology

noncomputable section

namespace BerryTabor.Rare.Experiment

variable {E : Type*} [MeasurableSpace E]
variable (X : Experiment E) (ν : Measure E) [IsFiniteMeasure ν]

/-- Joint integrability in the energy and the block variables for any two sites. -/
lemma site_pair_integrable (q : X.Q) (i j : X.I) :
    Integrable (fun z : E × X.Ω => X.g q i z.1 z.2 * X.g q j z.1 z.2) (ν.prod X.P) := by
  refine Integrable.of_mem_Icc 0 1 ((X.measurable q i).mul (X.measurable q j)).aemeasurable
    (ae_of_all _ ?_)
  intro z
  have hi := X.unit q i z.1 z.2
  have hj := X.unit q j z.1 z.2
  exact ⟨mul_nonneg hi.1 hj.1, (mul_le_of_le_one_right hi.1 hj.2).trans hi.2⟩

/-- Integrated collision contribution of a single ordered pair. -/
def collision (q : X.Q) (i j : X.I) : ℝ :=
  ∫ ω, ∫ e, X.g q i e ω * X.g q j e ω ∂ν ∂X.P

omit [IsFiniteMeasure ν] in
lemma collision_nonneg (q : X.Q) (i j : X.I) : 0 ≤ X.collision ν q i j :=
  integral_nonneg fun ω => integral_nonneg fun e =>
    mul_nonneg (X.unit q i e ω).1 (X.unit q j e ω).1

/-- This exposes the individual pair integrals for a subsequent dyadic count. -/
theorem pairError_eq : X.pairError ν =
    ∑ q, ∑ i, ∑ j ∈ univ.erase i, X.collision ν q i j := by
  unfold pairError
  rw [integral_finsetSum _ (fun q _ => pairs_integrable X.P ν X.g X.measurable X.unit q)]
  refine sum_congr rfl fun q _ => ?_
  have hi (i j : X.I) : Integrable (fun e => ∫ ω, X.g q i e ω * X.g q j e ω ∂X.P) ν :=
    (X.site_pair_integrable ν q i j).integral_prod_left
  have hj (i : X.I) : Integrable
      (fun e => ∑ j ∈ univ.erase i, ∫ ω, X.g q i e ω * X.g q j e ω ∂X.P) ν :=
    integrable_finsetSum _ fun j _ => hi i j
  unfold pairs
  rw [integral_finsetSum _ (fun i _ => hj i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact sum_congr rfl fun j _ => integral_integral_swap
    (f := fun e ω => X.g q i e ω * X.g q j e ω) (X.site_pair_integrable ν q i j)

/-- Uniform smallness of cube masses and L¹ control of their sum suffice
for the quadratic error term. -/
theorem quadraticError_le (target : E → ℝ) (hi : Integrable target ν)
    {b : ℝ} (hb : 0 ≤ b) (hm : ∀ e q, mass X.P X.g e q ≤ b) :
    X.quadraticError ν ≤ b * ((∫ e, target e ∂ν) + X.massError ν target) := by
  have htot := X.total_integrable ν
  calc
    _ ≤ ∫ e, b * (∑ q, mass X.P X.g e q) ∂ν := by
      refine integral_mono (X.total_sq_integrable ν) (htot.const_mul b) fun e => ?_
      dsimp only
      rw [mul_sum]
      exact sum_le_sum fun q _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hm e q) (mass_nonneg X.P X.g X.unit e q)
    _ = b * ∫ e, ∑ q, mass X.P X.g e q ∂ν := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hb
      have h := le_trans (le_abs_self _) (abs_integral_le_integral_abs
        (f := fun e => (∑ q, mass X.P X.g e q) - target e) (μ := ν))
      rw [integral_sub htot hi] at h
      unfold massError
      linarith only [h]

theorem error_le (target : E → ℝ) (hi : Integrable target ν)
    {b : ℝ} (hb : 0 ≤ b) (hm : ∀ e q, mass X.P X.g e q ≤ b) :
    X.error ν target ≤ X.pairError ν +
      b * ((∫ e, target e ∂ν) + X.massError ν target) + X.massError ν target := by
  rw [X.error_eq ν target hi]
  exact add_le_add (add_le_add le_rfl (X.quadraticError_le ν target hi hb hm)) le_rfl

section Limits

variable {α : Type*} {l : Filter α} (Y : α → Experiment E) (target : E → ℝ)
    {b : α → ℝ}

theorem error_tendsto (hi : Integrable target ν)
    (hp : Tendsto (fun a => (Y a).pairError ν) l (𝓝 0))
    (hm : Tendsto (fun a => (Y a).massError ν target) l (𝓝 0))
    (hb : Tendsto b l (𝓝 0))
    (hu : ∀ᶠ a in l, 0 ≤ b a ∧ ∀ e q, mass (Y a).P (Y a).g e q ≤ b a) :
    Tendsto (fun a => (Y a).error ν target) l (𝓝 0) := by
  have hsum := (hp.add (hb.mul (hm.const_add (∫ e, target e ∂ν)))).add hm
  simp only [zero_mul, zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun a => (Y a).error_nonneg ν target) ?_
  exact hu.mono fun a h => (Y a).error_le ν target hi h.1 h.2

theorem mean_tendsto_of_error (ht : ∀ e, 0 ≤ target e) (hi : Integrable target ν)
    (he : Tendsto (fun a => (Y a).error ν target) l (𝓝 0)) :
    Tendsto (fun a => (Y a).mean ν) l (𝓝 (∫ e, Real.exp (-target e) ∂ν)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => norm_nonneg _) fun a => by
      rw [Real.norm_eq_abs]
      exact (Y a).bound ν target ht hi

theorem mean_tendsto (ht : ∀ e, 0 ≤ target e) (hi : Integrable target ν)
    (hp : Tendsto (fun a => (Y a).pairError ν) l (𝓝 0))
    (hm : Tendsto (fun a => (Y a).massError ν target) l (𝓝 0))
    (hb : Tendsto b l (𝓝 0))
    (hu : ∀ᶠ a in l, 0 ≤ b a ∧ ∀ e q, mass (Y a).P (Y a).g e q ≤ b a) :
    Tendsto (fun a => (Y a).mean ν) l (𝓝 (∫ e, Real.exp (-target e) ∂ν)) :=
  mean_tendsto_of_error ν Y target ht hi (error_tendsto ν Y target hi hp hm hb hu)

end Limits
end BerryTabor.Rare.Experiment
