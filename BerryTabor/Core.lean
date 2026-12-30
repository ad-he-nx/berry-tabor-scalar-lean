module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section


/-!
# Scalar point-process observables

Work with indexed families, so coincident energies retain their multiplicities.
The uniform random variable in the definition of the law is the unscaled Weyl
coordinate u. Thus the origin in unfolded units is u / ε.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace BerryTabor

/-- All Laplace tests of the vague topology. -/
structure Test where
  f : ℝ → ℝ
  cont : Continuous f
  nonneg : ∀ t, 0 ≤ f t
  compact : HasCompactSupport f

namespace Test

def factor (p : Test) (t : ℝ) : ℝ := Real.exp (-p.f t)
def mass (p : Test) : ℝ := ∫ t : ℝ, 1 - p.factor t
def poisson (p : Test) : ℝ := Real.exp (-p.mass)

variable (p : Test)

lemma factor_mem (t : ℝ) : p.factor t ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.nonneg t))⟩

lemma factor_cont : Continuous p.factor := p.cont.neg.rexp

lemma mass_nonneg : 0 ≤ p.mass :=
  integral_nonneg (fun t => sub_nonneg.mpr (p.factor_mem t).2)

lemma factor_support : HasCompactSupport (fun t => 1 - p.factor t) := by
  refine p.compact.mono ?_
  intro t ht
  simp only [Function.mem_support] at ht ⊢
  contrapose! ht
  simp [factor, ht]

lemma integrable_mass : Integrable (fun t => 1 - p.factor t) volume :=
  (continuous_const.sub p.factor_cont).integrable_of_hasCompactSupport p.factor_support

lemma factor_uniform : UniformContinuous p.factor := by
  have h := p.factor_support.uniformContinuous_of_continuous
    (continuous_const.sub p.factor_cont)
  simpa using (uniformContinuous_const (b := (1 : ℝ))).sub h

lemma exists_radius : ∃ R : ℝ, 0 < R ∧ ∀ t, R < |t| → p.factor t = 1 := by
  obtain ⟨R, hR⟩ := p.compact.isCompact.bddAbove
  obtain ⟨L, hL⟩ := p.compact.isCompact.bddBelow
  refine ⟨max 1 (max R (-L)), by positivity, fun t ht => ?_⟩
  have hft : p.f t = 0 := by
    by_contra hn
    have hm : t ∈ tsupport p.f := subset_tsupport _ hn
    exact ht.not_ge (abs_le.mpr ⟨by have := hL hm; grind, by have := hR hm; grind⟩)
  simp [factor, hft]
end Test

/-- One compact band of levels. The label type may depend on the Hamiltonian and h. -/
structure Spectrum where
  Label : Type
  finite : Fintype Label
  level : Label → ℝ

attribute [instance] Spectrum.finite

def Spectrum.size (s : Spectrum) : ℝ := (Fintype.card s.Label : ℝ)

lemma Spectrum.size_nonneg (s : Spectrum) : 0 ≤ s.size := by unfold size; positivity

/-- Uniform law in the unscaled Weyl coordinate, for a < b. -/
def uniformBand (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b-a)⁻¹) • (volume.restrict (Icc a b))

/-- The properties used of the physical energy law and the Weyl function.
The numbers lo and hi are the endpoints of F(J). -/
structure Band where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  F : ℝ → ℝ
  mono : Monotone F
  ρ : ℝ → ℝ
  measurable : Measurable ρ
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  uniform : Measure.map F μ = uniformBand lo hi
  regular : ∀ᵐ e ∂μ, 0 < ρ e ∧ HasDerivAt F (ρ e) e

attribute [instance] Band.prob

/-- Finite product version of the Laplace test of the translated spectrum. -/
def unfoldedTest (p : Test) (s : Spectrum) (F : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  ∏ i, p.factor ((F (s.level i) - u) / ε)

def unfoldedAverage (B : Band) (p : Test) (s : Spectrum) (ε : ℝ) : ℝ :=
  ∫ u, unfoldedTest p s B.F ε u ∂uniformBand B.lo B.hi

def modelTest (B : Band) (p : Test) (s : Spectrum) (ε e : ℝ) : ℝ :=
  ∏ i, p.factor ((s.level i - e) * B.ρ e / ε)

def modelAverage (B : Band) (p : Test) (s : Spectrum) (ε : ℝ) : ℝ :=
  ∫ e, modelTest B p s ε e ∂B.μ

/-- Unit Poisson law in terms of all nonnegative continuous, compactly supported
Laplace tests, through the full one-sided real filter. -/
def PoissonLimit (B : Band) (d : ℕ) (s : ℝ → Spectrum) : Prop :=
  ∀ p : Test, Tendsto (fun h => unfoldedAverage B p (s h) (h ^ d))
    (𝓝[>] (0 : ℝ)) (𝓝 p.poisson)

theorem unfoldedTest_eq_exp (p : Test) (s : Spectrum) (F : ℝ → ℝ) (ε u : ℝ) :
    unfoldedTest p s F ε u =
      Real.exp (-(∑ i, p.f (F (s.level i) / ε - u / ε))) := by
  simp only [unfoldedTest, Test.factor, sub_div, ← Real.exp_sum, Finset.sum_neg_distrib]

lemma modelTest_mem (B : Band) (p : Test) (s : Spectrum) (ε e : ℝ) :
    modelTest B p s ε e ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (p.factor_mem _).1),
   Finset.prod_le_one₀ (fun _ _ => (p.factor_mem _).1) (fun _ _ => (p.factor_mem _).2)⟩

lemma unfoldedTest_mem (p : Test) (s : Spectrum) (F : ℝ → ℝ) (ε u : ℝ) :
    unfoldedTest p s F ε u ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (p.factor_mem _).1),
   Finset.prod_le_one₀ (fun _ _ => (p.factor_mem _).1) (fun _ _ => (p.factor_mem _).2)⟩

lemma modelTest_measurable (B : Band) (p : Test) (s : Spectrum) (ε : ℝ) :
    Measurable (modelTest B p s ε) := by
  unfold modelTest
  exact Finset.measurable_fun_prod _ fun i _ =>
    p.factor_cont.measurable.comp
      (((measurable_const.sub measurable_id).mul B.measurable).div_const ε)

lemma unfoldedTest_cont (p : Test) (s : Spectrum) (F : ℝ → ℝ) (ε : ℝ) :
    Continuous (unfoldedTest p s F ε) :=
  continuous_finsetProd _ fun _ _ =>
    p.factor_cont.comp ((continuous_const.sub continuous_id).div_const ε)

lemma unfoldedAverage_eq (B : Band) (p : Test) (s : Spectrum) (ε : ℝ) :
    unfoldedAverage B p s ε = ∫ e, unfoldedTest p s B.F ε (B.F e) ∂B.μ := by
  unfold unfoldedAverage
  rw [← B.uniform, integral_map B.mono.measurable.aemeasurable
    (unfoldedTest_cont _ _ _ _).aestronglyMeasurable]

end BerryTabor
