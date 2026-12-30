module

public import BerryTabor.ConcentrationCutoff

@[expose] public section


/-!
# The polynomial and affine random terms

The initial scale carries a full random polynomial of degree at most two.
Each scale j ≥ 2 carries the constant and slope variables of the local
affine perturbation. All terms belong to one series converging uniformly
in every derivative, with the coefficient domain fixed in advance.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe.Chart

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : Chart d E)

def coarse : Axis d → E → ℝ
  | .inl none => fun _ => 1
  | .inl (some i) => C.coord i
  | .inr (i,j) => fun x => C.coord i x * C.coord j x

def fine : Axis d → Cell d → E → ℝ
  | .inl none => fun _ _ => 1
  | .inl (some i) => fun q x => C.coord i x - q.center i
  | .inr _ => fun _ _ => 0

def basis (s : Axis d) (q : Cell d) : E → ℝ :=
  if q.1 = 0 then fun x => C.ψ x * C.coarse s x
  else if q.1 = 1 then fun _ => 0
  else fun x => C.cutoff q x * C.fine s q x

lemma coarse_bound (s : Axis d) :
    Controlled Cell.rate (fun _ : Cell d => C.coarse s) := by
  rcases s with (_|i)|⟨i,j⟩
  · exact .const Cell.rate_ge 1
  · exact .of_compact Cell.rate_ge (C.coordSmooth i) (C.coordCompact i)
  · exact (Controlled.of_compact Cell.rate_ge (C.coordSmooth i) (C.coordCompact i)).mul
      (.of_compact Cell.rate_ge (C.coordSmooth j) (C.coordCompact j))

lemma fine_bound (s : Axis d) : Controlled Cell.rate (C.fine s) := by
  rcases s with (_|i)|⟨i,j⟩
  · exact .const Cell.rate_ge 1
  · exact (Controlled.of_compact Cell.rate_ge (C.coordSmooth i) (C.coordCompact i)).sub
      (.bounded_const Cell.rate_ge zero_le_one fun q => (q.bounds i).2.2)
  · exact .const Cell.rate_ge 0

lemma basis_bound (s : Axis d) : Controlled Cell.rate (C.basis s) :=
  ((Controlled.of_compact Cell.rate_ge C.ψsmooth C.ψcompact).mul (C.coarse_bound s)).branch
    ((Controlled.const Cell.rate_ge 0).branch (C.cutoff_controlled.mul (C.fine_bound s))
      (fun q => q.1 = 1)) (fun q => q.1 = 0)

def term (q : Cell d) (v : CoeffVector d) : E → ℝ :=
  amplitude q.1 • fun x => ∑ s, ((v s : ℝ) • C.basis s q) x

lemma term_smooth (q : Cell d) (v : CoeffVector d) : ContDiff ℝ ∞ (C.term q v) := by
  have hs : ContDiff ℝ ∞ (fun x => ∑ s, ((v s : ℝ) • C.basis s q) x) :=
    ContDiff.sum (f := fun s => (v s : ℝ) • C.basis s q) (fun s _ => ((C.basis_bound s).smooth q).const_smul (v s : ℝ))
  exact hs.const_smul (amplitude q.1)

lemma term_deriv (k : ℕ) (q : Cell d) (v : CoeffVector d) (x : E) :
    iteratedFDeriv ℝ k (C.term q v) x =
    amplitude q.1 • ∑ s, (v s : ℝ) • iteratedFDeriv ℝ k (C.basis s q) x := by
  have hs (s : Axis d) (_ : s ∈ Finset.univ) :
      ContDiff ℝ ∞ ((v s : ℝ) • C.basis s q) :=
    ((C.basis_bound s).smooth q).const_smul (v s : ℝ)
  rw [term, iteratedFDeriv_const_smul_apply ((ContDiff.sum hs).of_le (by simp)).contDiffAt,
    iteratedFDeriv_fun_sum_apply (f := fun s => (v s : ℝ) • C.basis s q) (fun s h => ((hs s h).of_le (by simp)).contDiffAt)]
  congr 1
  exact Finset.sum_congr rfl fun s _ =>
    iteratedFDeriv_const_smul_apply (((C.basis_bound s).smooth q).of_le (by simp)).contDiffAt

lemma term_joint (k : ℕ) (q : Cell d) :
    Continuous (fun z : CoeffVector d × E => iteratedFDeriv ℝ k (C.term q z.1) z.2) := by
  simp_rw [term_deriv]
  have h : Continuous (fun z : CoeffVector d × E =>
      ∑ s, (z.1 s : ℝ) • iteratedFDeriv ℝ k (C.basis s q) z.2) := by
    refine continuous_finsetSum _ (fun s _ => ?_)
    have hv : Continuous (fun z : CoeffVector d × E => (z.1 s : ℝ)) := by fun_prop
    exact hv.smul
      ((((C.basis_bound s).smooth q).continuous_iteratedFDeriv (by simp)).comp continuous_snd)
  exact (continuous_const (y := amplitude q.1)).smul h

def cost (k : ℕ) (s : Axis d) : ℝ := ((C.basis_bound s).estimate k).choose

lemma cost_spec (k : ℕ) (s : Axis d) : 0 ≤ C.cost k s ∧
    ∀ q x, ‖iteratedFDeriv ℝ k (C.basis s q) x‖ ≤ C.cost k s * q.rate^k :=
  ((C.basis_bound s).estimate k).choose_spec

def bound (k : ℕ) (q : Cell d) := (∑ s, C.cost k s) * q.rate^k * amplitude q.1

lemma bound_nonneg (k : ℕ) (q : Cell d) : 0 ≤ C.bound k q :=
  mul_nonneg (mul_nonneg (Finset.sum_nonneg fun s _ => (C.cost_spec k s).1)
    (pow_nonneg (zero_le_one.trans q.rate_ge) _)) (amplitude_pos _).le

lemma bound_term (k : ℕ) (q : Cell d) (v : CoeffVector d) (x : E) :
    ‖iteratedFDeriv ℝ k (C.term q v) x‖ ≤ C.bound k q := by
  rw [term_deriv, norm_smul,Real.norm_of_nonneg (amplitude_pos _).le, bound, mul_comm,
    Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (amplitude_pos _).le
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [norm_smul]
  have hv : ‖(v s : ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_le]; exact (v s).property
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans ((C.cost_spec k s).2 q x)

/-- Every term is explicit, including the initial quadratic polynomial. -/
def series : Series (fun _ : Cell d => CoeffVector d) E :=
  geometricSeries C.term C.term_smooth C.term_joint C.bound C.bound_nonneg C.bound_term
    (by
      intro k
      refine ⟨∑ s, C.cost k s, 3*k, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with j hj q
      rw [bound,Cell.rate_eq (show 0 < (⟨j,q⟩ : Cell d).1 from hj),pow_mul])

end BerryTabor.Probe.Chart
