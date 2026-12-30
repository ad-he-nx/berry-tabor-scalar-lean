module

public import BerryTabor.Core
public import BerryTabor.RareLimits

@[expose] public section


/-!
# Independent cube variables and the spectrum test

A fixed background determines the labelled sites, which sites are retained,
and how their energies depend on the coefficient vector of each cube.
The law of the vectors is a product. Independence in the law of rare events
is deduced from this product law. No site independence within a cube is assumed.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

noncomputable section

namespace BerryTabor.Rare

/-- Finite exposed block after freezing all the other coefficients.
The space of one coefficient vector is allowed to vary across cubes. -/
structure Model where
  Q : Type
  I : Type
  U : Q → Type
  [mU : ∀ q, MeasurableSpace (U q)]
  [fQ : Fintype Q]
  [fI : Fintype I]
  [decI : DecidableEq I]
  law : ∀ q, Measure (U q)
  [prob : ∀ q, IsProbabilityMeasure (law q)]
  active : Q → Finset I
  level : ∀ q, I → U q → ℝ
  measurable : ∀ q i, Measurable (level q i)

attribute [instance] Model.mU Model.fQ Model.fI Model.decI Model.prob

namespace Model

variable (M : Model) (B : Band) (p : Test) (ε : ℝ)

/-- Only retained sites appear in the spectrum. -/
def spectrum (ω : ∀ q, M.U q) : Spectrum where
  Label := Σ q, { i // i ∈ M.active q }
  finite := inferInstance
  level x := M.level x.1 x.2.1 (ω x.1)

/-- Site test as a function of its own cube's coefficient vector. -/
def site (q : M.Q) (i : M.I) (e : ℝ) (u : M.U q) : ℝ :=
  if i ∈ M.active q then 1 - p.factor ((M.level q i u - e) * B.ρ e / ε) else 0

lemma site_unit (q : M.Q) (i : M.I) (e : ℝ) (u : M.U q) :
    M.site B p ε q i e u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold site
  split
  · exact ⟨sub_nonneg.mpr (p.factor_mem _).2, sub_le_self _ (p.factor_mem _).1⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma site_measurable (q : M.Q) (i : M.I) :
    Measurable (Function.uncurry (M.site B p ε q i)) := by
  change Measurable (fun z : ℝ × M.U q => M.site B p ε q i z.1 z.2)
  by_cases hi : i ∈ M.active q
  · simp only [site, hi, ↓reduceIte]
    exact measurable_const.sub <| p.factor_cont.measurable.comp <|
      ((((M.measurable q i).comp measurable_snd).sub measurable_fst).mul
        (B.measurable.comp measurable_fst)).div_const ε
  · simp only [site, hi, ↓reduceIte]
    exact measurable_const

lemma measurable_site_eval (q : M.Q) (i : M.I) :
    Measurable (fun z : ℝ × (∀ k, M.U k) => M.site B p ε q i z.1 (z.2 q)) := by
  have hh : Measurable (fun z : ℝ × (∀ k, M.U k) => (z.1, z.2 q)) := by fun_prop
  have hh' := (M.site_measurable B p ε q i).comp hh
  exact hh' 

lemma indep_site_prod (e : ℝ) :
    iIndepFun (fun q (ω : ∀ k, M.U k) => ∏ i, (1 - M.site B p ε q i e (ω q)))
      (Measure.pi M.law) := by
  refine iIndepFun_pi (μ := M.law) (X := fun q u => ∏ i, (1 - M.site B p ε q i e u)) ?_
  intro q
  apply Measurable.aemeasurable
  exact Finset.measurable_fun_prod _ fun i _ =>
    measurable_const.sub (M.site_measurable B p ε q i).of_uncurry_left

/-- The probability data supplied by a product of the exposed coefficients. -/
abbrev experiment : Experiment ℝ where
  Ω := ∀ q, M.U q
  Q := M.Q
  I := M.I
  mΩ := inferInstanceAs (MeasurableSpace (∀ q, M.U q))
  fQ := M.fQ
  fI := M.fI
  decI := M.decI
  P := Measure.pi M.law
  prob := inferInstanceAs (IsProbabilityMeasure (Measure.pi M.law))
  g q i e ω := M.site B p ε q i e (ω q)
  measurable := M.measurable_site_eval B p ε
  unit q i e ω := M.site_unit B p ε q i e (ω q)
  indep := M.indep_site_prod B p ε

lemma avoid_eq (e : ℝ) (q : M.Q) (ω : ∀ q, M.U q) :
    avoid (M.experiment B p ε).g e q ω =
      ∏ i ∈ M.active q, p.factor ((M.level q i (ω q) - e) * B.ρ e / ε) := by
  change (∏ i : M.I, (1 - M.site B p ε q i e (ω q))) = _
  have hs : univ.filter (fun i => i ∈ M.active q) = M.active q := by ext; simp
  conv_rhs => rw [← hs, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ M.active q <;> simp [site, hi]

/-- Every active label appears once, including labels with equal energies. -/
theorem prod_avoid_eq (e : ℝ) (ω : ∀ q, M.U q) :
    (∏ q, avoid (M.experiment B p ε).g e q ω) =
      modelTest B p (M.spectrum ω) ε e := by
  unfold modelTest
  change _ = ∏ z : Σ q, { i // i ∈ M.active q },
    p.factor ((M.level z.1 z.2.1 (ω z.1) - e) * B.ρ e / ε)
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun q _ => ?_
  rw [M.avoid_eq]
  exact prod_subtype _ (fun _ => Iff.rfl) _

/-- Exact equality to the energy-averaged test used in the spectral transfer. -/
theorem stat_eq (ω : ∀ q, M.U q) :
    (M.experiment B p ε).stat B.μ ω = modelAverage B p (M.spectrum ω) ε := by
  unfold Experiment.stat modelAverage
  exact integral_congr_ae (ae_of_all _ fun e => M.prod_avoid_eq B p ε e ω)

theorem mean_eq :
    (M.experiment B p ε).mean B.μ =
      ∫ ω, modelAverage B p (M.spectrum ω) ε ∂Measure.pi M.law := by
  unfold Experiment.mean
  exact integral_congr_ae (ae_of_all _ fun ω => M.stat_eq B p ε ω)

/-- Site expectations and pair expectations depend only on the indicated
cube vector. This lemma removes every other vector from the integrals. -/
theorem eval_integral (q : M.Q) (f : M.U q → ℝ) (hf : Measurable f) :
    (∫ ω, f (ω q) ∂Measure.pi M.law) = ∫ u, f u ∂M.law q := by
  classical
  have he : (Measure.pi M.law).map (Function.eval q) = M.law q := by
    rw [Measure.pi_map_eval]
    simp
  have h := integral_map (μ := Measure.pi M.law) (φ := Function.eval q)
    (measurable_pi_apply q).aemeasurable hf.aestronglyMeasurable
  rw [he] at h
  exact h.symm

theorem mass_eq (e : ℝ) (q : M.Q) :
    mass (M.experiment B p ε).P (M.experiment B p ε).g e q =
      ∑ i ∈ M.active q, ∫ u, M.site B p ε q i e u ∂M.law q := by
  change (∑ i : M.I, ∫ ω, M.site B p ε q i e (ω q) ∂Measure.pi M.law) = _
  rw [← sum_subset (subset_univ (M.active q)) (by
    intro i _ hi
    simp [site, hi])]
  exact sum_congr rfl fun i _ => M.eval_integral q _
    (M.site_measurable B p ε q i).of_uncurry_left

theorem collision_eq (q : M.Q) (i j : M.I) :
    (M.experiment B p ε).collision B.μ q i j =
      ∫ e, ∫ u, M.site B p ε q i e u * M.site B p ε q j e u ∂M.law q ∂B.μ := by
  let X := M.experiment B p ε
  have h := integral_integral_swap
    (f := fun e ω => X.g q i e ω * X.g q j e ω)
    (X.site_pair_integrable B.μ q i j)
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun e => ?_))
  exact M.eval_integral q (fun u => M.site B p ε q i e u * M.site B p ε q j e u)
    ((M.site_measurable B p ε q i).of_uncurry_left.mul
      (M.site_measurable B p ε q j).of_uncurry_left)

theorem bound :
    |(∫ ω, modelAverage B p (M.spectrum ω) ε ∂Measure.pi M.law) - p.poisson| ≤
      (M.experiment B p ε).error B.μ (fun _ => p.mass) := by
  have h := (M.experiment B p ε).bound B.μ (fun _ => p.mass) (fun _ => p.mass_nonneg)
    (integrable_const _)
  rw [M.mean_eq] at h
  simpa [Test.poisson] using h

end Model
end BerryTabor.Rare
