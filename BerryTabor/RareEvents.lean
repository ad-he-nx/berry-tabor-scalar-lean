module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# A quantitative law of rare events for the local Laplace test

At one fixed scale and for each fixed background, the only randomness in `P`
is that of the exposed block. The variables within a cube can be dependent.
The cube factors are independent for each fixed energy.

The common finite site index can include unused labels, with their tests set
to zero. Pairs in the error term are ordered distinct pairs. A finite energy
measure can absorb a nonnegative reference density. In the application,
`g` is one minus the exponential of the negative site test and `target`
is the product of the integrated test and the limiting energy density.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace BerryTabor.Rare

variable {Q I : Type*}

section Algebra

/-- A sum over all ordered pairs of distinct indices in a finite set. -/
def ordered [DecidableEq I] (s : Finset I) (x : I → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j

lemma ordered_insert [DecidableEq I] (s : Finset I) (x : I → ℝ) {a : I} (ha : a ∉ s) :
    ordered (insert a s) x = 2 * x a * (∑ i ∈ s, x i) + ordered s x := by
  unfold ordered
  rw [sum_insert ha, erase_insert ha]
  have h : (∑ i ∈ s, ∑ j ∈ (insert a s).erase i, x i * x j) =
      ∑ i ∈ s, (x i * x a + ∑ j ∈ s.erase i, x i * x j) := by
    refine sum_congr rfl fun i hi => ?_
    have hai : a ≠ i := fun e => ha (e.symm ▸ hi)
    rw [erase_insert_of_ne hai, sum_insert (show a ∉ s.erase i from
      fun ha' => ha (erase_subset _ _ ha'))]
  rw [h, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- The first two Bonferroni inequalities. The proof uses no independence. -/
theorem bonferroni [DecidableEq I] (s : Finset I) (x : I → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∏ i ∈ s, (1 - x i)) - (1 - ∑ i ∈ s, x i) ∧
    (∏ i ∈ s, (1 - x i)) - (1 - ∑ i ∈ s, x i) ≤ ordered s x / 2 := by
  induction s using Finset.induction_on with
  | empty => simp [ordered]
  | @insert a s ha ih =>
    obtain ⟨hl, hu⟩ := ih
    have hs := sum_nonneg (s := s) (f := x) (fun i _ => (hx i).1)
    have h₁ := mul_nonneg (sub_nonneg.mpr (hx a).2) hl
    have h₂ := mul_nonneg (hx a).1 hl
    have h₃ := mul_nonneg (hx a).1 hs
    rw [prod_insert ha, sum_insert ha, ordered_insert s x ha]
    constructor <;> linarith only [h₁, h₂, h₃, hu]

lemma prod_unit (s : Finset Q) (p : Q → ℝ) (hp : ∀ q, p q ∈ Set.Icc (0 : ℝ) 1) :
    (∏ q ∈ s, p q) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg (fun q _ => (hp q).1),
    prod_le_one₀ (fun q _ => (hp q).1) (fun q _ => (hp q).2)⟩

/-- Telescoping products of numbers in the unit interval. -/
theorem prod_distance (s : Finset Q) (p r : Q → ℝ)
    (hp : ∀ q, p q ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ q, r q ∈ Set.Icc (0 : ℝ) 1) :
    |(∏ q ∈ s, p q) - ∏ q ∈ s, r q| ≤ ∑ q ∈ s, |p q - r q| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have hP := prod_unit s p hp
    calc
      _ = |(p a - r a) * (∏ q ∈ s, p q) +
            r a * ((∏ q ∈ s, p q) - ∏ q ∈ s, r q)| := by congr 1; ring
      _ ≤ |(p a - r a) * (∏ q ∈ s, p q)| +
            |r a * ((∏ q ∈ s, p q) - ∏ q ∈ s, r q)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hP.1, abs_of_nonneg (hr a).1]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hP.2)
          ((mul_le_of_le_one_left (abs_nonneg _) (hr a).2).trans ih)

lemma exp_neg_unit {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

/-- Global quadratic estimate, valid even when a cube mass exceeds one. -/
lemma exp_neg_remainder {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 := by
  have h₁ := Real.one_sub_le_exp_neg x
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂
  exact ⟨sub_nonneg.mpr h₁, by linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hx]⟩

private lemma exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-x) - Real.exp (-y) ≤ y - x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (y - x)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x + -(y - x) = -y by ring] at h
  linarith only [h, mul_le_of_le_one_left (sub_nonneg.mpr hxy) (exp_neg_unit hx).2]

lemma exp_neg_distance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact exp_neg_sub_le hx h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_neg_sub_le hy h

/-- A deterministic comparison for cube avoidance probabilities. -/
theorem rare_bound [Fintype Q] (p m b : Q → ℝ) (t : ℝ)
    (hp : ∀ q, p q ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ q, 0 ≤ m q) (ht : 0 ≤ t)
    (h : ∀ q, 0 ≤ p q - (1 - m q) ∧ p q - (1 - m q) ≤ b q) :
    |(∏ q, p q) - Real.exp (-t)| ≤
      (∑ q, (b q + (m q) ^ 2)) + |(∑ q, m q) - t| := by
  have hq (q : Q) : |p q - Real.exp (-(m q))| ≤ b q + (m q) ^ 2 := by
    obtain ⟨hl, hu⟩ := h q
    obtain ⟨h₁, h₂⟩ := exp_neg_remainder (hm q)
    rw [abs_le]
    constructor <;> linarith
  refine (abs_sub_le _ (Real.exp (-(∑ q, m q))) _).trans (add_le_add ?_ ?_)
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact (prod_distance univ p (fun q => Real.exp (-(m q))) hp
      (fun q => exp_neg_unit (hm q))).trans (sum_le_sum fun q _ => hq q)
  · exact exp_neg_distance (sum_nonneg fun q _ => hm q) ht

end Algebra

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable [Fintype I] [DecidableEq I] [Fintype Q]

/-- The probability of avoidance after adding independent Bernoulli marks
of parameters given by the site tests, with the original randomness held fixed. -/
def avoid (g : Q → I → E → Ω → ℝ) (e : E) (q : Q) (ω : Ω) : ℝ :=
  ∏ i, (1 - g q i e ω)

/-- The expected test mass of a cube. -/
def mass (P : Measure Ω) (g : Q → I → E → Ω → ℝ) (e : E) (q : Q) : ℝ :=
  ∑ i, ∫ ω, g q i e ω ∂P

/-- The expected test mass of ordered pairs in the same cube. -/
def pairs (P : Measure Ω) (g : Q → I → E → Ω → ℝ) (e : E) (q : Q) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ∫ ω, g q i e ω * g q j e ω ∂P

section Expectation

variable (P : Measure Ω) [IsProbabilityMeasure P] (g : Q → I → E → Ω → ℝ)

private lemma one_sub_unit {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

private lemma mul_unit {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x * y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

private lemma integrable_unit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hu : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 <| ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu a).1]
    exact (hu a).2

private lemma integral_unit {f : Ω → ℝ} (hf : Measurable f)
    (hu : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, f ω ∂P) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun ω => (hu ω).1), ?_⟩
  have h := integral_mono (μ := P) (integrable_unit hf hu) (integrable_const (1 : ℝ))
    (fun ω => (hu ω).2)
  simpa using h

omit [MeasurableSpace Ω] [MeasurableSpace E] [DecidableEq I] [Fintype Q] in
lemma avoid_unit (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (e : E) (q : Q) (ω : Ω) :
    avoid g e q ω ∈ Set.Icc (0 : ℝ) 1 :=
  prod_unit univ _ (fun i => one_sub_unit (h q i e ω))

omit [DecidableEq I] [Fintype Q] in
lemma avoid_measurable (hg : ∀ q i, Measurable (Function.uncurry (g q i))) (e : E) (q : Q) :
    Measurable (avoid g e q) :=
  Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (hg q i).of_uncurry_left

omit [MeasurableSpace E] [DecidableEq I] [Fintype Q] [IsProbabilityMeasure P] in
/-- Independence of cube vectors suffices. No independence of sites is used. -/
lemma avoid_indep (e : E)
    (h : iIndepFun (fun q ω i => g q i e ω) P) : iIndepFun (avoid g e) P := by
  exact h.comp (fun _ x => ∏ i, (1 - x i)) fun _ =>
    Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (measurable_pi_apply i)

omit [MeasurableSpace E] [DecidableEq I] [Fintype Q] [IsProbabilityMeasure P] in
lemma mass_nonneg (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (e : E) (q : Q) :
    0 ≤ mass P g e q :=
  sum_nonneg fun i _ => integral_nonneg fun ω => (h q i e ω).1

omit [MeasurableSpace E] [Fintype Q] [IsProbabilityMeasure P] in
lemma pairs_nonneg (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (e : E) (q : Q) :
    0 ≤ pairs P g e q :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    integral_nonneg fun ω => mul_nonneg (h q i e ω).1 (h q j e ω).1

omit [Fintype Q] in
/-- Integrating the two Bonferroni inequalities within one cube. -/
theorem cube_bound (hg : ∀ q i, Measurable (Function.uncurry (g q i)))
    (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (e : E) (q : Q) :
    0 ≤ (∫ ω, avoid g e q ω ∂P) - (1 - mass P g e q) ∧
    (∫ ω, avoid g e q ω ∂P) - (1 - mass P g e q) ≤ pairs P g e q := by
  have hi (i : I) : Integrable (g q i e) P :=
    integrable_unit (hg q i).of_uncurry_left (h q i e)
  have hij (i j : I) : Integrable (fun ω => g q i e ω * g q j e ω) P :=
    integrable_unit ((hg q i).of_uncurry_left.mul (hg q j).of_uncurry_left)
      fun ω => mul_unit (h q i e ω) (h q j e ω)
  let r (ω : Ω) := avoid g e q ω - (1 - ∑ i, g q i e ω)
  let b (ω : Ω) := ordered univ (fun i => g q i e ω)
  have hu (ω : Ω) : 0 ≤ r ω ∧ r ω ≤ b ω := by
    obtain ⟨hl, hr⟩ := bonferroni univ (fun i => g q i e ω) (fun i => h q i e ω)
    exact ⟨hl, by dsimp [r, b, avoid]; linarith only [hl, hr]⟩
  have hr : (∫ ω, r ω ∂P) = (∫ ω, avoid g e q ω ∂P) - (1 - mass P g e q) := by
    have hs : Integrable (fun ω => ∑ i, g q i e ω) P := integrable_finsetSum _ (fun i _ => hi i)
    have hbase : Integrable (fun ω => (1 : ℝ) - ∑ i, g q i e ω) P :=
      (integrable_const _).sub hs
    unfold r mass
    rw [integral_sub (integrable_unit (avoid_measurable g hg e q) (avoid_unit g h e q))
      hbase, integral_sub (integrable_const (1 : ℝ)) hs,
      integral_finsetSum _ (fun i _ => hi i)]
    simp
  have hb (i : I) : Integrable (fun ω => ∑ j ∈ univ.erase i, g q i e ω * g q j e ω) P :=
    integrable_finsetSum _ (fun j _ => hij i j)
  have hbi : Integrable b P := integrable_finsetSum _ (fun i _ => hb i)
  have hbe : (∫ ω, b ω ∂P) = pairs P g e q := by
    unfold b ordered pairs
    rw [integral_finsetSum _ (fun i _ => hb i)]
    exact sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hij i j)
  rw [← hr, ← hbe]
  exact ⟨integral_nonneg fun ω => (hu ω).1,
    integral_mono_of_nonneg (ae_of_all _ fun ω => (hu ω).1) hbi (ae_of_all _ fun ω => (hu ω).2)⟩

/-- Pointwise in energy, compare the expected Laplace test to a Poisson test. -/
theorem laplace_bound (hg : ∀ q i, Measurable (Function.uncurry (g q i)))
    (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (e : E)
    (hind : iIndepFun (avoid g e) P) (t : ℝ) (ht : 0 ≤ t) :
    |(∫ ω, ∏ q, avoid g e q ω ∂P) - Real.exp (-t)| ≤
      (∑ q, (pairs P g e q + (mass P g e q) ^ 2)) + |(∑ q, mass P g e q) - t| := by
  rw [hind.integral_fun_prod_eq_prod_integral
    (fun q => (avoid_measurable g hg e q).aestronglyMeasurable)]
  exact rare_bound (fun q => ∫ ω, avoid g e q ω ∂P) (mass P g e) (pairs P g e) t
    (fun q => integral_unit P (avoid_measurable g hg e q) (avoid_unit g h e q))
    (mass_nonneg P g h e) ht (cube_bound P g hg h e)

end Expectation

section Energy

variable (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (g : Q → I → E → Ω → ℝ)

omit [DecidableEq I] [Fintype Q] in
lemma mass_integrable (hg : ∀ q i, Measurable (Function.uncurry (g q i)))
    (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (q : Q) :
    Integrable (fun e => mass P g e q) ν := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hi : Integrable (Function.uncurry (g q i)) (ν.prod P) :=
    integrable_unit (hg q i) fun x => h q i x.1 x.2
  exact hi.integral_prod_left

omit [DecidableEq I] [Fintype Q] in
lemma mass_sq_integrable (hg : ∀ q i, Measurable (Function.uncurry (g q i)))
    (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (q : Q) :
    Integrable (fun e => (mass P g e q) ^ 2) ν := by
  have hi := mass_integrable P ν g hg h q
  simp_rw [sq]
  refine hi.mul_bdd hi.aestronglyMeasurable (c := (Fintype.card I : ℝ)) (ae_of_all _ ?_)
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg P g h e q)]
  calc
    mass P g e q ≤ ∑ _ : I, (1 : ℝ) :=
      sum_le_sum fun i _ => (integral_unit P (hg q i).of_uncurry_left (h q i e)).2
    _ = _ := by simp

omit [Fintype Q] in
lemma pairs_integrable (hg : ∀ q i, Measurable (Function.uncurry (g q i)))
    (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) (q : Q) :
    Integrable (fun e => pairs P g e q) ν := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hij : Integrable (fun x : E × Ω => g q i x.1 x.2 * g q j x.1 x.2) (ν.prod P) :=
    integrable_unit ((hg q i).mul (hg q j)) fun x =>
      mul_unit (h q i x.1 x.2) (h q j x.1 x.2)
  exact hij.integral_prod_left

omit [DecidableEq I] in
lemma test_integrable (hg : ∀ q i, Measurable (Function.uncurry (g q i)))
    (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : E × Ω => ∏ q, avoid g x.1 q x.2) (ν.prod P) := by
  refine integrable_unit ?_ (fun x => prod_unit univ _ (fun q => avoid_unit g h x.1 q x.2))
  exact Finset.measurable_fun_prod _ fun q _ =>
    Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (hg q i)

lemma exp_target_integrable (target : E → ℝ)
    (ht : ∀ e, 0 ≤ target e) (hi : Integrable target ν) :
    Integrable (fun e => Real.exp (-target e)) ν := by
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
    hi.aestronglyMeasurable.neg) 1 (ae_of_all _ ?_)
  intro e
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  exact (exp_neg_unit (ht e)).2

/-- The expected energy-averaged Laplace functional is close to the Poisson one.
The three error terms use only within-cube pairs, squared cube masses, and
the first-moment density discrepancy. -/
theorem integrated_laplace_bound (target : E → ℝ)
    (hg : ∀ q i, Measurable (Function.uncurry (g q i)))
    (h : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ e, iIndepFun (avoid g e) P) (ht : ∀ e, 0 ≤ target e) (hi : Integrable target ν) :
    |(∫ ω, ∫ e, ∏ q, avoid g e q ω ∂ν ∂P) - ∫ e, Real.exp (-target e) ∂ν| ≤
      ∫ e, (∑ q, (pairs P g e q + (mass P g e q) ^ 2)) +
        |(∑ q, mass P g e q) - target e| ∂ν := by
  have htest := test_integrable P ν g hg h
  have htotal : Integrable (fun e => ∑ q, mass P g e q) ν :=
    integrable_finsetSum _ fun q _ => mass_integrable P ν g hg h q
  have herror : Integrable (fun e => ∑ q, (pairs P g e q + (mass P g e q) ^ 2)) ν :=
    integrable_finsetSum _ fun q _ =>
      (pairs_integrable P ν g hg h q).add (mass_sq_integrable P ν g hg h q)
  have he := exp_target_integrable ν target ht hi
  rw [← integral_integral_swap (f := fun e ω => ∏ q, avoid g e q ω) htest,
      ← integral_sub htest.integral_prod_left he]
  exact abs_integral_le_integral_abs.trans <| integral_mono
    (htest.integral_prod_left.sub he).abs (herror.add (htotal.sub hi).abs)
    (fun e => laplace_bound P g hg h e (hind e) (target e) (ht e))

end Energy

/-- Data at one scale, with a fixed background. Both finite index types and
the law of the exposed block may change with the scale and the background. -/
structure Experiment (E : Type*) [MeasurableSpace E] where
  Ω : Type
  Q : Type
  I : Type
  [mΩ : MeasurableSpace Ω]
  [fQ : Fintype Q]
  [fI : Fintype I]
  [decI : DecidableEq I]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  g : Q → I → E → Ω → ℝ
  measurable : ∀ q i, Measurable (Function.uncurry (g q i))
  unit : ∀ q i e ω, g q i e ω ∈ Set.Icc (0 : ℝ) 1
  indep : ∀ e, iIndepFun (avoid g e) P

attribute [instance] Experiment.mΩ Experiment.fQ Experiment.fI Experiment.decI Experiment.prob

namespace Experiment

variable (X : Experiment E) (ν : Measure E)

/-- The energy average for a given realization of the exposed variables. -/
def stat (ω : X.Ω) : ℝ :=
  ∫ e, ∏ q, avoid X.g e q ω ∂ν

/-- The expected energy average. -/
def mean : ℝ := ∫ ω, X.stat ν ω ∂X.P

def pairError : ℝ := ∫ e, ∑ q, pairs X.P X.g e q ∂ν

def quadraticError : ℝ := ∫ e, ∑ q, (mass X.P X.g e q) ^ 2 ∂ν

def massError (target : E → ℝ) : ℝ :=
  ∫ e, |(∑ q, mass X.P X.g e q) - target e| ∂ν

def error (target : E → ℝ) : ℝ :=
  ∫ e, (∑ q, (pairs X.P X.g e q + (mass X.P X.g e q) ^ 2)) +
    |(∑ q, mass X.P X.g e q) - target e| ∂ν

lemma pairError_nonneg : 0 ≤ X.pairError ν :=
  integral_nonneg fun e => sum_nonneg fun q _ => pairs_nonneg X.P X.g X.unit e q

lemma quadraticError_nonneg : 0 ≤ X.quadraticError ν :=
  integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _

lemma massError_nonneg (target : E → ℝ) : 0 ≤ X.massError ν target :=
  integral_nonneg fun _ => abs_nonneg _

lemma error_nonneg (target : E → ℝ) : 0 ≤ X.error ν target :=
  integral_nonneg fun e => add_nonneg
    (sum_nonneg fun q _ => add_nonneg (pairs_nonneg X.P X.g X.unit e q) (sq_nonneg _))
    (abs_nonneg _)

variable [IsFiniteMeasure ν]

lemma stat_integrable : Integrable (X.stat ν) X.P :=
  (test_integrable X.P ν X.g X.measurable X.unit).integral_prod_right

lemma total_integrable : Integrable (fun e => ∑ q, mass X.P X.g e q) ν :=
  integrable_finsetSum _ fun q _ => mass_integrable X.P ν X.g X.measurable X.unit q

lemma total_sq_integrable : Integrable (fun e => ∑ q, (mass X.P X.g e q) ^ 2) ν :=
  integrable_finsetSum _ fun q _ => mass_sq_integrable X.P ν X.g X.measurable X.unit q

lemma total_pairs_integrable : Integrable (fun e => ∑ q, pairs X.P X.g e q) ν :=
  integrable_finsetSum _ fun q _ => pairs_integrable X.P ν X.g X.measurable X.unit q

theorem error_eq (target : E → ℝ) (hi : Integrable target ν) :
    X.error ν target = X.pairError ν + X.quadraticError ν + X.massError ν target := by
  unfold error pairError quadraticError massError
  simp_rw [sum_add_distrib]
  rw [← integral_add (X.total_pairs_integrable ν) (X.total_sq_integrable ν)]
  exact integral_add ((X.total_pairs_integrable ν).add (X.total_sq_integrable ν))
    ((X.total_integrable ν).sub hi).abs

theorem bound (target : E → ℝ) (ht : ∀ e, 0 ≤ target e) (hi : Integrable target ν) :
    |X.mean ν - ∫ e, Real.exp (-target e) ∂ν| ≤ X.error ν target :=
  integrated_laplace_bound X.P ν X.g target X.measurable X.unit X.indep ht hi

end Experiment

end BerryTabor.Rare
