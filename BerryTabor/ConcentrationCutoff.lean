module

public import BerryTabor.ConcentrationBounds

@[expose] public section


/-!
# Cube geometry and cutoffs for the probe

Use coordinates normalized to the unit cube in each action chart.
The chart functions are smooth compactly supported extensions. For every
scale j ≥ 2 the transition width is proportional to 1 / j³. We show that
on the core of one cube its own cutoff is one and all the other cutoffs
of the same chart at that scale vanish, as identities on neighborhoods.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cell

def rate (q : Cell d) : ℝ := max 1 ((q.1 : ℝ)^3)
def count (q : Cell d) : ℕ := if q.1 = 0 then 1 else q.1^2

lemma count_pos (q : Cell d) : 0 < q.count := by
  unfold count
  split
  · norm_num
  · positivity

lemma rate_ge (q : Cell d) : 1 ≤ q.rate := le_max_left _ _

lemma rate_eq {q : Cell d} (h : 0 < q.1) : q.rate = (q.1 : ℝ)^3 :=
  max_eq_right (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q.1 from h) : (1:ℝ) ≤ q.1))

def left (q : Cell d) (i : Fin d) : ℝ := ((q.2 i).val : ℝ) / q.count
def right (q : Cell d) (i : Fin d) : ℝ := ((q.2 i).val + 1 : ℝ) / q.count
def center (q : Cell d) (i : Fin d) : ℝ := (q.left i + q.right i) / 2

lemma left_nonneg (q : Cell d) (i : Fin d) : 0 ≤ q.left i := by unfold left; positivity

lemma left_le (q : Cell d) (i : Fin d) : q.left i ≤ q.right i :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma right_le (q : Cell d) (i : Fin d) : q.right i ≤ 1 := by
  have hc : (0 : ℝ) < q.count := by exact_mod_cast q.count_pos
  rw [right, div_le_iff₀ hc, one_mul]
  exact_mod_cast (q.2 i).isLt

lemma bounds (q : Cell d) (i : Fin d) :
    ‖q.left i‖ ≤ 1 ∧ ‖q.right i‖ ≤ 1 ∧ ‖q.center i‖ ≤ 1 := by
  have hl := q.left_nonneg i
  have hr := q.left_le i
  have hu := q.right_le i
  unfold center
  simp only [Real.norm_eq_abs, abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

lemma side_length {q : Cell d} (h : 0 < q.1) (i : Fin d) :
    q.right i - q.left i = 1 / (q.1 : ℝ)^2 := by
  rw [right, left, ← sub_div, add_sub_cancel_left, count, ite_eq_right h.ne', Nat.cast_pow]

/-- At the same scale distinct cells are separated by a coordinate face. -/
lemma separated {q r : Cell d} (hs : q.1 = r.1) (hr : q ≠ r) :
    ∃ i, q.right i ≤ r.left i ∨ r.right i ≤ q.left i := by
  rcases q with ⟨j,q⟩
  rcases r with ⟨k,r⟩
  change j = k at hs
  subst k
  obtain ⟨i,hi⟩ : ∃ i, q i ≠ r i := by
    by_contra! h
    exact hr (congrArg (Sigma.mk j) (funext h))
  refine ⟨i,?_⟩
  rcases lt_or_gt_of_ne hi with h|h
  · left
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (q i).val + 1 ≤ (r i).val from h))
      (Nat.cast_nonneg _)
  · right
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (r i).val + 1 ≤ (q i).val from h))
      (Nat.cast_nonneg _)

end Cell

/-- Smooth extensions of the normalized chart coordinates and the cutoff
for the initial polynomial, equal to one on the chart of interest. -/
structure Chart (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ψ : E → ℝ
  coord : Fin d → E → ℝ
  ψsmooth : ContDiff ℝ ∞ ψ
  ψcompact : HasCompactSupport ψ
  coordSmooth : ∀ i, ContDiff ℝ ∞ (coord i)
  coordCompact : ∀ i, HasCompactSupport (coord i)

namespace Chart

variable (C : Chart d E)

def strip (i : Fin d) (q : Cell d) (x : E) : ℝ :=
  step (q.rate * (C.coord i x - q.left i)) * step (q.rate * (q.right i - C.coord i x))

def cutoff (q : Cell d) (x : E) : ℝ := C.ψ x * ∏ i, C.strip i q x

lemma strip_controlled (i : Fin d) : Controlled Cell.rate (C.strip i) := by
  have hz : Controlled (fun _ : Cell d => 1) (fun _ => C.coord i) :=
    .of_compact (fun _ => le_rfl) (C.coordSmooth i) (C.coordCompact i)
  have hl : Controlled (fun _ => 1) (fun q : Cell d => fun _ : E => q.left i) :=
    .bounded_const (fun _ => le_rfl) zero_le_one fun q => (q.bounds i).1
  have hr : Controlled (fun _ => 1) (fun q : Cell d => fun _ : E => q.right i) :=
    .bounded_const (fun _ => le_rfl) zero_le_one fun q => (q.bounds i).2.1
  exact (Controlled.transition Cell.rate_ge (hz.sub hl)).mul
    (Controlled.transition Cell.rate_ge (hr.sub hz))

lemma cutoff_controlled : Controlled Cell.rate C.cutoff :=
  (Controlled.of_compact Cell.rate_ge C.ψsmooth C.ψcompact).mul
    (Controlled.prod _ Cell.rate_ge C.strip_controlled)

def Inside (q : Cell d) (x : E) : Prop :=
  ∀ i, q.left i < C.coord i x ∧ C.coord i x < q.right i

def Core (q : Cell d) (x : E) : Prop :=
  (C.ψ =ᶠ[𝓝 x] fun _ => 1) ∧ ∀ i,
    1 ≤ q.rate * (C.coord i x - q.left i) ∧ 1 ≤ q.rate * (q.right i - C.coord i x)

variable {C} {q r : Cell d} {x : E}

lemma Core.inside (h : C.Core q x) : C.Inside q x := by
  intro i
  obtain ⟨hl,hr⟩ := h.2 i
  have hp := q.rate_ge
  constructor <;> by_contra! ht
  · nlinarith
  · nlinarith

lemma Core.one (h : C.Core q x) : C.cutoff q =ᶠ[𝓝 x] fun _ => 1 := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ i, C.strip i q y = 1 := by
    rw [eventually_all]
    intro i
    have hl : Continuous (fun y => q.rate * (C.coord i y - q.left i)) :=
      continuous_const.mul ((C.coordSmooth i).continuous.sub continuous_const)
    have hr : Continuous (fun y => q.rate * (q.right i - C.coord i y)) :=
      continuous_const.mul (continuous_const.sub (C.coordSmooth i).continuous)
    filter_upwards [hl.continuousAt.eventually (lt_mem_nhds
        (show 1/2 < q.rate * (C.coord i x - q.left i) by linarith [(h.2 i).1])),
      hr.continuousAt.eventually (lt_mem_nhds
        (show 1/2 < q.rate * (q.right i - C.coord i x) by linarith [(h.2 i).2]))] with y h1 h2
    exact (congrArg₂ (· * ·) (step_one h1.le) (step_one h2.le)).trans (one_mul _)
  filter_upwards [hs, h.1] with y hy hψ
  simp only [cutoff,hψ,hy,Finset.prod_const_one,one_mul]

lemma outside (h : ¬ C.Inside q x) : C.cutoff q =ᶠ[𝓝 x] fun _ => 0 := by
  unfold Inside at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hp := q.rate_ge
  have hs : C.strip i q =ᶠ[𝓝 x] fun _ => 0 := by
    by_cases hl : q.left i < C.coord i x
    · have hr := hi hl
      have hh : Continuous (fun y => q.rate * (q.right i - C.coord i y)) :=
        continuous_const.mul (continuous_const.sub (C.coordSmooth i).continuous)
      filter_upwards [hh.continuousAt.eventually (gt_mem_nhds
        (show q.rate * (q.right i - C.coord i x) < 1/4 by nlinarith))] with y hy
      rw [strip,step_zero hy.le,mul_zero]
    · have hh : Continuous (fun y => q.rate * (C.coord i y - q.left i)) :=
        continuous_const.mul ((C.coordSmooth i).continuous.sub continuous_const)
      filter_upwards [hh.continuousAt.eventually (gt_mem_nhds
        (show q.rate * (C.coord i x - q.left i) < 1/4 by nlinarith))] with y hy
      rw [strip,step_zero hy.le,zero_mul]
  filter_upwards [hs] with y hy
  rw [cutoff,Finset.prod_eq_zero (Finset.mem_univ i) hy,mul_zero]

lemma Core.other (h : C.Core q x) (hs : q.1 = r.1) (ne : q ≠ r) :
    C.cutoff r =ᶠ[𝓝 x] fun _ => 0 := by
  apply outside
  intro hr
  obtain ⟨i,hi⟩ := Cell.separated hs ne
  obtain ⟨h1,h2⟩ := h.inside i
  obtain ⟨h3,h4⟩ := hr i
  rcases hi with hi|hi <;> linarith

end Chart

end BerryTabor.Probe
