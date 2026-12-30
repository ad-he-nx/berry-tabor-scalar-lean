module

public import BerryTabor.Comparison

@[expose] public section


/-! # Transfer through approximate spectra and exhaustion -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

theorem integrable_unit {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : Measurable f) (hu : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]
    exact (hu x).2)

lemma unfolded_integrable (B : Band) (p : Test) (Y : Spectrum) (ε : ℝ) :
    Integrable (fun e => unfoldedTest p Y B.F ε (B.F e)) B.μ :=
  integrable_unit ((unfoldedTest_cont _ _ _ _).measurable.comp B.mono.measurable)
    (fun _ => unfoldedTest_mem _ _ _ _ _)

lemma model_integrable (B : Band) (p : Test) (X : Spectrum) (ε : ℝ) :
    Integrable (modelTest B p X ε) B.μ :=
  integrable_unit (modelTest_measurable _ _ _ _) (modelTest_mem _ _ _ _)

theorem comparison_average (B : Band) (p : Test) {d : ℕ} (hd : 0 < d)
    {R t : ℝ} (hR : 0 < R) (hout : ∀ z, R < |z| → p.factor z = 1) (ht : 0 < t)
    {X Y : ℝ → Spectrum} (m : ∀ h, Coupling (X h) (Y h))
    (hm : ∀ᶠ h : ℝ in 𝓝[>] 0, (m h).Close (h^(d+1)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      |modelAverage B p (X h) (h^d) - unfoldedAverage B p (Y h) (h^d)| ≤
        B.rate (R+1) * (h^d * (m h).defect + t*(h^d * (m h).size)) + δ := by
  let f := fun h e => modelTest B p (X h) (h^d) e -
    unfoldedTest p (Y h) B.F (h^d) (B.F e)
  let g := fun h => (m h).charge B (R+1) t (h^d)
  have he : ∀ᵐ e ∂B.μ, ∀ᶠ h in 𝓝[>] (0 : ℝ), |f h e| ≤ g h e := by
    filter_upwards [B.comparison p hd hR hout ht] with e hcomp
    filter_upwards [hcomp, hm] with h hh hmh
    exact hh _ _ _ hmh
  have hf : ∀ h, Integrable (f h) B.μ :=
    fun h => (model_integrable B p (X h) _).sub (unfolded_integrable B p (Y h) _)
  have hu : ∀ h e, |f h e| ≤ 1 := by
    intro h e
    obtain ⟨hl, hh⟩ := modelTest_mem B p (X h) (h^d) e
    obtain ⟨hl', hh'⟩ := unfoldedTest_mem p (Y h) B.F (h^d) (B.F e)
    unfold f
    rw [abs_le]
    constructor <;> linarith
  have h := integral_excess hf (fun h => (m h).charge_integrable _ _ _ _)
    hu (fun h => (m h).charge_nonneg _ _ ht.le _) he δ hδ
  filter_upwards [h, self_mem_nhdsWithin] with h hh hpos
  change 0 < h at hpos
  rw [unfoldedAverage_eq, modelAverage, ← integral_sub
    (model_integrable _ _ _ _) (unfolded_integrable _ _ _ _)]
  exact hh.trans (add_le_add ((m h).integral_charge B (by linarith) ht.le
    (pow_nonneg hpos.le d)) le_rfl)

/-- A finite family of charts, at one tolerance. No assumption of exact
spectral coverage. -/
def Approximation (B : Band) (p : Test) (d : ℕ) (Y : ℝ → Spectrum) (δ : ℝ) : Prop :=
  ∃ (X : ℝ → Spectrum) (m : ∀ h, Coupling (X h) (Y h)) (l : ℝ),
    (∀ᶠ h : ℝ in 𝓝[>] 0, (m h).Close (h^(d+1)) ∧ h^d * (m h).defect ≤ δ) ∧
    Tendsto (fun h => modelAverage B p (X h) (h^d)) (𝓝[>] (0 : ℝ)) (𝓝 l) ∧
    |l - p.poisson| ≤ δ

/-- Weyl's upper bound in this band, with an explicit positive constant. -/
def BoundedMass (d : ℕ) (Y : ℝ → Spectrum) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * (Y h).size ≤ M

theorem limit_of_approximations (B : Band) (p : Test) {d : ℕ} (hd : 0 < d)
    {Y : ℝ → Spectrum} (hY : BoundedMass d Y)
    (happrox : ∀ δ : ℝ, 0 < δ → Approximation B p d Y δ) :
    Tendsto (fun h => unfoldedAverage B p (Y h) (h^d)) (𝓝[>] (0 : ℝ)) (𝓝 p.poisson) := by
  obtain ⟨R, hR, hout⟩ := p.exists_radius
  obtain ⟨M, hM, hb⟩ := hY
  have hr := B.rate_nonneg (show 0 ≤ R+1 by linarith)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K := B.rate (R+1)*(1+M) + 4
  have hK : 0 < K := by unfold K; positivity
  let t := ε / K
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨X, m, l, hm, hl, hpo⟩ := happrox t ht
  have hc := comparison_average B p hd hR hout ht m (hm.mono fun _ h => h.1) ht
  filter_upwards [hc, hb, hm, (Metric.tendsto_nhds.mp hl) t ht,
    self_mem_nhdsWithin] with h hh hmass hmh hdiff hpos
  change 0 < h at hpos
  rw [Real.dist_eq] at hdiff ⊢
  have hmb := (mul_le_mul_of_nonneg_left (m h).size_le_right (pow_nonneg hpos.le d)).trans hmass
  have hh' := hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hmh.2 (mul_le_mul_of_nonneg_left hmb ht.le)) hr) le_rfl)
  have hεt : ε = t * (B.rate (R+1)*(1+M)+4) := (div_mul_cancel₀ ε hK.ne').symm
  let A := modelAverage B p (X h) (h^d)
  let D := unfoldedAverage B p (Y h) (h^d)
  linarith only [abs_sub_le D A p.poisson, abs_sub_le A l p.poisson, abs_sub_comm D A,
    hh', hdiff, hpo, hεt, ht]

theorem poissonLimit_of_approximations (B : Band) {d : ℕ} (hd : 0 < d)
    {Y : ℝ → Spectrum} (hY : BoundedMass d Y)
    (ha : ∀ p : Test, ∀ δ : ℝ, 0 < δ → Approximation B p d Y δ) :
    PoissonLimit B d Y :=
  fun p => limit_of_approximations B p hd hY (ha p)

end BerryTabor
