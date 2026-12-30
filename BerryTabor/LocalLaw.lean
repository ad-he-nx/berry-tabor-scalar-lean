module

public import BerryTabor.ConcentrationModel
public import BerryTabor.Dense

@[expose] public section


/-!
# Local laws on energy intervals

An exposed experiment is a finite product over cubes with arbitrary measurable
levels in each cube. Its error bounds can depend on the frozen background.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

/-- The density of the projection of a fixed finite collection of rectangles. -/
structure Profile where
  r : ℝ → ℝ
  measurable : Measurable r
  nonneg : ∀ e, 0 ≤ r e
  bounded : ∃ K : ℝ, ∀ e, r e ≤ K

def Profile.target (r : Profile) (p : Test) (e : ℝ) : ℝ := p.mass * r.r e
def Profile.laplace (r : Profile) (p : Test) (e : ℝ) : ℝ :=
  Real.exp (-r.target p e)

lemma Profile.target_nonneg (r : Profile) (p : Test) (e : ℝ) : 0 ≤ r.target p e :=
  mul_nonneg p.mass_nonneg (r.nonneg e)

lemma Profile.target_integrable (r : Profile) (p : Test) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (r.target p) ν := by
  obtain ⟨K,hK⟩ := r.bounded
  refine (integrable_const (p.mass*K)).mono'
    (measurable_const.mul r.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (r.target_nonneg p x)]
  exact mul_le_mul_of_nonneg_left (hK x) p.mass_nonneg

lemma Profile.laplace_mem (r : Profile) (p : Test) (e : ℝ) :
    r.laplace p e ∈ Icc (0 : ℝ) 1 :=
  Rare.exp_neg_unit (r.target_nonneg p e)

lemma Profile.laplace_measurable (r : Profile) (p : Test) : Measurable (r.laplace p) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul r.measurable).neg

def physicalTest (p : Test) (X : Spectrum) (ε e : ℝ) :=
  unfoldedTest p X id ε e

lemma physical_eq {a b : ℝ} (hab : a < b) (p : Test) (X : Spectrum) (ε : ℝ) :
    modelAverage (Band.physical hab) p X ε =
      ∫ e, physicalTest p X ε e ∂uniformBand a b := by
  simp only [modelAverage, Band.physical, physicalTest, modelTest, unfoldedTest,
    mul_one, id_eq]

def IntervalLaw (d : ℕ) (X : ℝ → Spectrum) (r : Profile) (p : Test) (a b : ℝ) : Prop :=
  Tendsto (fun h => ∫ e, physicalTest p (X h) (h^d) e ∂uniformBand a b)
    (𝓝[>] (0 : ℝ)) (𝓝 (∫ e, r.laplace p e ∂uniformBand a b))

def RationalLaw (d : ℕ) (X : ℝ → Spectrum) (r : Profile) : Prop :=
  ∀ (a b : ℚ), a < b → ∀ p : Test, IntervalLaw d X r p a b

/-- Estimate data for an exposed scale. The full energy average itself is
not an input to these three estimates. -/
structure SmallBlocks (B : Band) (r : Profile) (p : Test) (d : ℕ)
    (M : ℝ → Rare.Model) : Prop where
  pair : Tendsto (fun h => ((M h).experiment B p (h^d)).pairError B.μ)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  first : Tendsto (fun h => ((M h).experiment B p (h^d)).massError B.μ (r.target p))
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  small : ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ b h ∧ ∀ e q,
      Rare.mass ((M h).experiment B p (h^d)).P ((M h).experiment B p (h^d)).g e q ≤ b h

def conditionalAverage (B : Band) (p : Test) (d : ℕ) (M : ℝ → Rare.Model) (h : ℝ) : ℝ :=
  ((M h).experiment B p (h^d)).mean B.μ

theorem SmallBlocks.limit {B : Band} {r : Profile} {p : Test} {d : ℕ}
    {M : ℝ → Rare.Model} (hs : SmallBlocks B r p d M) :
    Tendsto (conditionalAverage B p d M)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e, r.laplace p e ∂B.μ)) := by
  obtain ⟨b,hb,hu⟩ := hs.small
  exact Rare.Experiment.mean_tendsto B.μ (fun h => (M h).experiment B p (h^d))
    (r.target p) (r.target_nonneg p) (r.target_integrable p _) hs.pair hs.first hb hu

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At each positive h the exposed block may be different. The realization ω
and lattice family are fixed across all scales. The conditional centering
uses data with the other blocks frozen. -/
def Trial (μ : Measure Ω) (good : Ω → Prop) (d : ℕ) (X : Ω → ℝ → Spectrum)
    (r : Ω → Profile) (p : Test) {a b : ℝ} (hab : a < b) : Prop :=
  ∃ (M : Ω → ℝ → Rare.Model) (stat : Ω → ℝ → ℝ),
    MeshConcentration μ stat (fun ω => conditionalAverage (Band.physical hab) p d (M ω)) ∧
    ∀ᵐ ω ∂μ, good ω →
      SmallBlocks (Band.physical hab) (r ω) p d (M ω) ∧
      Tendsto (fun h => modelAverage (Band.physical hab) p (X ω h) (h^d) - stat ω h)
        (𝓝[>] (0 : ℝ)) (𝓝 0)

theorem Trial.ae_limit {μ : Measure Ω} {good : Ω → Prop} {d : ℕ}
    {X : Ω → ℝ → Spectrum} {r : Ω → Profile} {p : Test} {a b : ℝ} {hab : a < b}
    (ht : Trial μ good d X r p hab) :
    ∀ᵐ ω ∂μ, good ω → IntervalLaw d (X ω) (r ω) p a b := by
  obtain ⟨M, stat, hc, he⟩ := ht
  filter_upwards [hc.ae_tendsto, he] with ω hω hx
  intro hg
  obtain ⟨hs, hc'⟩ := hx hg
  have H := hc'.add (hω.add hs.limit)
  simp only [sub_add_cancel, zero_add, physical_eq] at H
  exact H

end BerryTabor
