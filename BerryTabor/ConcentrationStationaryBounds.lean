module

public import BerryTabor.RarePhaseSum

@[expose] public section


/-!
# From directional estimates to rapid bounds in operator norm

Finite dimensionality is used only for the last argument of the
multilinear derivative. Each basis direction has its own summable
majorant, and the coordinate functionals account for the choice of norm.
-/
open scoped ContDiff
namespace BerryTabor.Stationary
open IntegralActions

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private lemma norm_via_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ P)
    (L : P →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * ‖L (b i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have he : L x = ∑ i, b.repr x i • L (b i) := by
    simpa only [map_sum,map_smul] using (congrArg L (b.sum_repr x)).symm
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_right_comm _ _ ‖x‖]
  exact mul_le_mul_of_nonneg_right ((b.coord i).toContinuousLinearMap.le_opNorm x)
    (norm_nonneg _)

private lemma norm_via_directions {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ P)
    {f : P → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ ∑ i, ‖(b.coord i).toContinuousLinearMap‖ *
      ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (b i)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
  rw [Finset.sum_mul]
  refine (norm_via_basis b _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← iteratedFDeriv_clm_apply_const_apply (hf.fderiv_right (m := ∞) (by simp))
    (by simp : (n : ℕ∞ω) ≤ ∞)]
  exact ContinuousMultilinearMap.le_opNorm _ u

theorem successor_bound {m : ℕ} {g : lattice m → P → ℂ}
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (n N : ℕ)
    (h : ∀ v : P, ∃ B : lattice m → ℝ, Summable B ∧ ∀ k x,
      ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ (g k) y v) x‖ * (1+‖k‖)^N ≤ B k) :
    ∃ B : lattice m → ℝ, Summable B ∧ ∀ k x,
      ‖iteratedFDeriv ℝ (n+1) (g k) x‖ * (1+‖k‖)^N ≤ B k := by
  let b := Module.finBasis ℝ P
  choose B hB hb using fun i => h (b i)
  refine ⟨fun k => ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * B i k,
    summable_sum fun i _ => (hB i).mul_left _,fun k x => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_via_directions b (hg k) n x)
    (by positivity : 0 ≤ (1+‖k‖)^N)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i k x) (norm_nonneg _)

end BerryTabor.Stationary
