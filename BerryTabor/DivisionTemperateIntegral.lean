module

public import BerryTabor.DivisionTemperate

@[expose] public section


/-! # Smooth parameter integration against a Schwartz amplitude -/
noncomputable section
namespace BerryTabor.Canonical.Division.Temp
open Stationary MeasureTheory Set Topology Filter Function
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V F : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : V × E d → F}

variable [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

def avg (f : Amp d) (u : V × E d → F) (x : V) := ∫ t, f t • u (x,t)

omit [SMulCommClass ℝ ℂ F] in
theorem dominated (f : Amp d) (hu : HasTemperateGrowth u)
    {K : Set V} (hk : IsCompact K) :
    ∃ B : E d → ℝ, Integrable B ∧ ∀ t y, y ∈ K →
      ‖f t • u (y,t)‖ ≤ B t := by
  obtain ⟨k,C,hc,he⟩ := hu.norm_iteratedFDeriv_le_uniform 0
  obtain ⟨B,hB,hb⟩ := weighted f k hk
  refine ⟨fun t => C * B t,hB.const_mul _,fun t y hy => ?_⟩
  have hh := he 0 le_rfl (y,t)
  rw [norm_iteratedFDeriv_zero] at hh
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb t y hy) hc

omit [SMulCommClass ℝ ℂ F] in
theorem integrable (f : Amp d) (hu : HasTemperateGrowth u) (x : V) :
    Integrable (fun t => f t • u (x,t)) := by
  obtain ⟨B,hB,hb⟩ := dominated f hu (isCompact_singleton (x := x))
  exact hB.mono' (f.continuous.smul
    (hu.1.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (.of_forall fun t => hb t _ rfl)

theorem derivative [FiniteDimensional ℝ V] (f : Amp d) (hu : HasTemperateGrowth u) (x : V) :
    HasFDerivAt (avg f u) (avg f (dx u) x) x := by
  obtain ⟨B,hB,hb⟩ := dominated f (growth_dx hu) (isCompact_closedBall x 1)
  have hc : ∀ y, Continuous (fun t => f t • u (y,t)) :=
    fun y => f.continuous.smul (hu.1.continuous.comp (continuous_const.prodMk continuous_id))
  have hd : Continuous (fun t => f t • dx u (x,t)) :=
    f.continuous.smul ((growth_dx hu).1.continuous.comp (continuous_const.prodMk continuous_id))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f t • u (y,t)) (F' := fun y t => f t • dx u (y,t)) (bound := B)
    (Metric.closedBall_mem_nhds x one_pos)
    (.of_forall fun y => (hc y).aestronglyMeasurable) (integrable f hu x)
    hd.aestronglyMeasurable (.of_forall hb) hB ?_
  refine .of_forall fun t y _ => ?_
  have hi : HasFDerivAt (fun z : V => (z,t)) (ContinuousLinearMap.inl ℝ V (E d)) y :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact (((hu.1.differentiable (by simp) _).hasFDerivAt).comp y hi).const_smul _

theorem smooth [FiniteDimensional ℝ V] (f : Amp d) (hu : HasTemperateGrowth u) :
    ContDiff ℝ ∞ (avg f u) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    have hd : Differentiable ℝ (avg f u) :=
      fun x => (derivative f hu x).differentiableAt
    simpa using hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (growth_dx hu),derivative f hu⟩

theorem flat [FiniteDimensional ℝ V] (f : Amp d) (hu : HasTemperateGrowth u)
    {x : V} (hv : ∀ t, Flat n u (x,t)) : Flat n (avg f u) x := by
  induction n generalizing F with
  | zero => intro j hj; omega
  | succ n ih =>
    apply Flat.of_deriv
    · simp [avg,fun t => (hv t).at_zero (by omega)]
    rw [show fderiv ℝ (avg f u) = avg f (dx u) from funext fun y => (derivative f hu y).fderiv]
    exact ih (growth_dx hu) (fun t => ((hv t).deriv (Nat.lt_succ_self _)).post
      (growth_deriv hu).1 _)

end BerryTabor.Canonical.Division.Temp
