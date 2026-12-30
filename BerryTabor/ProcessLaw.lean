module

public import BerryTabor.PoissonProcess
public import BerryTabor.Exhaustion

@[expose] public section


/-! # The translated, unfolded counting measure converges weakly -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

def Band.origins (B : Band) : ProbabilityMeasure ℝ :=
  ⟨uniformBand B.lo B.hi, by rw [← B.uniform]; infer_instance⟩

/-- Only the origin is sampled here. The spectrum and the unfolding are fixed. -/
def unfoldedLaw (B : Band) (s : Spectrum) (ε : ℝ) : ProbabilityMeasure Counting :=
  B.origins.map (Counting.translate s B.F ε)

theorem unfoldedLaw_functional (B : Band) (s : Spectrum) (ε : ℝ) (p : Test) :
    Counting.W (unfoldedLaw B s ε) (Counting.coord p) = unfoldedAverage B p s ε := by
  change (∫ m, m.lap p ∂(B.origins.map (Counting.translate s B.F ε) : Measure Counting)) = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (Counting.continuous_translate s B.F ε).measurable.aemeasurable
    (Counting.continuous_lap p).aestronglyMeasurable]
  simp_rw [Counting.translate_lap]
  rfl

/-- Weak convergence for the vague topology on locally finite counting measures. -/
def WeakPoisson (B : Band) (d : ℕ) (Y : ℝ → Spectrum) : Prop :=
  Tendsto (fun h => unfoldedLaw B (Y h) (h^d)) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem PoissonLimit.weak {B : Band} {d : ℕ} {Y : ℝ → Spectrum}
    (H : PoissonLimit B d Y) : WeakPoisson B d Y := by
  have := Poisson.law_inner
  apply Counting.Converges.weak Poisson.law Poisson.process_continuous
  intro p
  simp_rw [unfoldedLaw_functional, ← show Poisson.unitLaw = Poisson.law.map Poisson.process from rfl, Poisson.functional]
  exact H p


theorem Candidates.weak {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (D : Candidates Ω) (hd : 0 < d) (ht : D.Trials μ d) :
    ∀ᵐ ω ∂μ, ∀ (B : Band) (a b : ℝ) (S : ℝ → SpectralBand),
      Physical B a b → Weyl d (fun h => (S h).read) B.mass →
      D.Exhausts d ω B a b S → WeakPoisson B d (fun h => (S h).read) := by
  filter_upwards [D.ae_transfer hd ht] with ω hω
  exact fun B a b S P hw hx => (hω B a b S P hw hx).weak

end BerryTabor
