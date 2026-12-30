module

public import BerryTabor.RarePolarFactor
public import BerryTabor.RareHadamard

@[expose] public section


/-!
# Polynomial symbol estimates for a phase increment

After dividing the phase increment by h, the frequency appears
linearly in a unit-modulus exponential. Derivatives of each fixed
order have polynomial bounds in the translation frequency.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal

def cycle (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

theorem cycle_norm (x : ℝ) : ‖cycle x‖ = 1 := by
  simp [cycle,Complex.norm_exp]

theorem cycle_smooth : ContDiff ℝ ∞ cycle :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem cycle_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i cycle x‖ ≤ B := by
  obtain ⟨B,hB⟩ := Finite.exists_le fun i : Fin (n+1) => ‖iteratedFDeriv ℝ i.val cycle 0‖
  refine ⟨max B 0,le_max_right _ _,fun i hi x => ?_⟩
  have he : (fun t => cycle (t+x)) = cycle x • cycle := by
    funext t
    simp [cycle,mul_add,Complex.exp_add,mul_comm]
  have hs : ContDiffAt ℝ i cycle 0 := (cycle_smooth.of_le (by simp)).contDiffAt
  have hh := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := cycle) i x 0
  rw [zero_add,he,iteratedFDeriv_const_smul_apply hs] at hh
  rw [← hh,norm_smul,cycle_norm,one_mul]
  exact (hB ⟨i,by omega⟩).trans (le_max_left _ _)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {u : E → F}

theorem derivative_bound (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ B := by
  choose C hC using fun i : ℕ =>
    (hc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (hu.continuous_iteratedFDeriv (by simp))
  obtain ⟨B,hB⟩ := Finite.exists_le fun i : Fin (n+1) => C i.val
  exact ⟨max B 0,le_max_right _ _,fun i hi x =>
    (hC i x).trans ((hB ⟨i,by omega⟩).trans (le_max_left _ _))⟩

def oscillation (f : E → Space d →L[ℝ] ℝ) (k : lattice d) (x : E) :=
  cycle (f x k)

theorem oscillation_smooth {f : E → Space d →L[ℝ] ℝ} (hf : ContDiff ℝ ∞ f)
    (k : lattice d) : ContDiff ℝ ∞ (oscillation f k) :=
  cycle_smooth.comp (hf.clm_apply contDiff_const)

theorem oscillation_bound {f : E → Space d →L[ℝ] ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : lattice d) x, ‖iteratedFDeriv ℝ n (oscillation f k) x‖ ≤
      C * (1+‖k‖)^n := by
  obtain ⟨B,hB,hb⟩ := derivative_bound hf hc n
  obtain ⟨A,hA,ha⟩ := cycle_bound n
  refine ⟨↑n.factorial*A*(1+B)^n,by positivity,fun k x => ?_⟩
  have hw : 1 ≤ (1+B)*(1+‖k‖) := one_le_mul_of_one_le_of_one_le
    (by linarith) (le_add_of_nonneg_right (norm_nonneg _))
  have hh : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun x => f x k) x‖ ≤ ((1+B)*(1+‖k‖))^i := by
    intro i hi hin
    apply (norm_iteratedFDeriv_clm_apply_const (x := x) (c := (k : Space d))
      hf.contDiffAt (by simp : (i : ℕ∞ω) ≤ ∞)).trans
    refine le_trans ?_ (le_self_pow₀ hw (by omega))
    change ‖k‖ * _ ≤ _
    exact (mul_le_mul_of_nonneg_left (hb _ hin _) (norm_nonneg _)).trans (by
      nlinarith [norm_nonneg k])
  refine (norm_iteratedFDeriv_comp_le cycle_smooth (hf.clm_apply contDiff_const)
    (by simp : (n : ℕ∞ω) ≤ ∞) x (fun i hi => ha i hi _) hh).trans_eq ?_
  simp only [mul_pow,mul_assoc]

theorem compose_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : E → G}
    (g : F →L[ℝ] E) (hu : ContDiff ℝ ∞ u) (n : ℕ) (x : F) :
    ‖iteratedFDeriv ℝ n (u ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ n u (g x)‖ * ‖g‖^n := by
  rw [g.iteratedFDeriv_comp_right hu x (by simp : (n : ℕ∞ω) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
  simp

end BerryTabor.PhaseShift
