module

public import BerryTabor.ConcentrationModel

@[expose] public section


/-!
# Conditionally independent cubes

The probability space can be split differently at every scale. One split
identifies a background, which is held fixed, and a finite product of fresh
coordinate laws. The active labels and level functions may both depend on
the background. No independence of sites in the same cube is used.
-/

open Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology

noncomputable section

namespace BerryTabor

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : ℝ}

/-- The coordinates exposed at one mesh point. The splitting map is required
to have the indicated product law. -/
structure Exposure (μ : Measure Ω) where
  A : Type
  [mA : MeasurableSpace A]
  bg : Measure A
  [probBg : IsProbabilityMeasure bg]
  Q : Type
  [fQ : Fintype Q]
  U : Q → Type
  [mU : ∀ q, MeasurableSpace (U q)]
  law : ∀ q, Measure (U q)
  [prob : ∀ q, IsProbabilityMeasure (law q)]
  split : Ω → A × (∀ q, U q)
  preserving : MeasurePreserving split μ (bg.prod (Measure.pi law))
  I : Type
  [fI : Fintype I]
  [decI : DecidableEq I]
  active : A → Q → Finset I
  activeMeas : ∀ q i, MeasurableSet {z | i ∈ active z q}
  level : A → ∀ q, I → U q → ℝ
  levelMeas : ∀ q i, Measurable (fun z : A × U q => level z.1 q i z.2)

attribute [instance] Exposure.mA Exposure.probBg Exposure.fQ Exposure.mU Exposure.prob
  Exposure.fI Exposure.decI

namespace Exposure

variable (M : Exposure μ)

/-- The finite model obtained by freezing the background. -/
abbrev frozen (z : M.A) : Rare.Model where
  Q := M.Q
  I := M.I
  U := M.U
  law := M.law
  active := M.active z
  level := M.level z
  measurable q i := (M.levelMeas q i).comp (measurable_const.prodMk measurable_id)

def sample (ω : Ω) : Spectrum :=
  (M.frozen (M.split ω).1).spectrum (M.split ω).2

def statistic (B : Band) (p : Test) (ε : ℝ) (z : M.A × (∀ q, M.U q)) : ℝ :=
  modelAverage B p ((M.frozen z.1).spectrum z.2) ε

def mean (B : Band) (p : Test) (ε : ℝ) (ω : Ω) : ℝ :=
  (((M.frozen (M.split ω).1).experiment B p ε).mean B.μ)

def deviation (B : Band) (p : Test) (ε : ℝ) (ω : Ω) : ℝ :=
  modelAverage B p (M.sample ω) ε - M.mean B p ε ω

/-- Joint measurability is needed to integrate conditional tail bounds. -/
theorem measurable_statistic (B : Band) (p : Test) (ε : ℝ) :
    Measurable (M.statistic B p ε) := by
  let Z := M.A × (∀ q, M.U q)
  have he : Measurable (fun w : Z × ℝ =>
      modelTest B p ((M.frozen w.1.1).spectrum w.1.2) ε w.2) := by
    have hh : (fun w : Z × ℝ =>
        modelTest B p ((M.frozen w.1.1).spectrum w.1.2) ε w.2) =
        (fun w => ∏ q : M.Q, ∏ i : M.I, if i ∈ M.active w.1.1 q then
          p.factor ((M.level w.1.1 q i (w.1.2 q) - w.2) * B.ρ w.2 / ε) else 1) := by
      funext w
      rw [← (M.frozen w.1.1).prod_avoid_eq]
      refine prod_congr rfl fun q _ => ?_
      rw [(M.frozen w.1.1).avoid_eq]
      change (∏ i ∈ M.active w.1.1 q,
        p.factor ((M.level w.1.1 q i (w.1.2 q) - w.2) * B.ρ w.2 / ε)) = _
      rw [← prod_filter]
      simp
    rw [hh]
    refine Finset.measurable_fun_prod _ fun q _ => Finset.measurable_fun_prod _ fun i _ => ?_
    have hact : MeasurableSet {w : Z × ℝ | i ∈ M.active w.1.1 q} :=
      (M.activeMeas q i).preimage (measurable_fst.comp measurable_fst)
    refine Measurable.ite hact (p.factor_cont.measurable.comp ?_) measurable_const
    have hl : Measurable fun w : Z × ℝ => M.level w.1.1 q i (w.1.2 q) :=
      (M.levelMeas q i).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_pi_apply q).comp (measurable_snd.comp measurable_fst)))
    exact ((hl.sub measurable_snd).mul (B.measurable.comp measurable_snd)).div_const ε
  exact he.stronglyMeasurable.integral_prod_right'.measurable

theorem deviation_eq (B : Band) (p : Test) (ε : ℝ) (ω : Ω) :
    M.deviation B p ε ω = blockDeviation M.law (M.statistic B p ε) (M.split ω) := by
  rw [deviation, mean, Rare.Model.mean_eq]
  rfl

/-- Geometric inputs for the concentration estimate. -/
def Sizes (j k : ℕ) (C K ε : ℝ) : Prop :=
  (Fintype.card M.Q : ℝ) ≤ C * (j : ℝ)^k ∧
  ∀ᵐ z ∂M.bg, ∀ q, (M.active z q).card * ε ≤ K / (j : ℝ)^k

/-- After averaging the frozen estimate over the background, the same
two-sided tail bound holds with the conditional mean. -/
theorem physical_tail (hab : a < b) (p : Test) {R ε C K t : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hs : ∀ u, R < |u| → p.factor u = 1)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hsizes : M.Sizes j k C K ε) (ht : 0 ≤ t) :
    μ {ω | t ≤ |M.deviation (Band.physical hab) p ε ω|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-(2 * t^2 / (C * (2 * (Band.physical hab).rate R * K)^2)) * (j : ℝ)^2)) := by
  let B := Band.physical hab
  let E := {z | t ≤ |blockDeviation M.law (M.statistic B p ε) z|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      (measurable_blockDeviation M.law (M.measurable_statistic B p ε)))
  have heq : {ω | t ≤ |M.deviation B p ε ω|} = M.split ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, M.deviation_eq, E]
  rw [heq, ← Measure.map_apply M.preserving.measurable hE, M.preserving.map_eq,
    Measure.prod_apply hE]
  apply le_trans (b := ∫⁻ _ : M.A, ENNReal.ofReal (2 * Real.exp
      (-(2 * t^2 / (C * (2 * B.rate R * K)^2)) * (j : ℝ)^2)) ∂M.bg)
  · apply lintegral_mono_ae
    filter_upwards [hsizes.2] with z hz
    have h := (M.frozen z).physical_concentration_at_scale p hab hR hε hs hj hk hC hsizes.1 hz ht
    rw [Rare.Model.mean_eq] at h
    exact h
  · simp [B]

end Exposure

/-- At every mesh point, the deviation may come from its own splitting map
and even from different finite coordinate and label spaces. -/
theorem MeshTail.of_exposures {mesh : ℕ → Finset α} {X : ℕ → α → Ω → ℝ}
    (hab : a < b) (p : Test) {C K : ℝ} {k : ℕ}
    (hC : 0 < C) (hK : 0 < K) (hk : 2 ≤ k)
    (hdata : ∀ᶠ j in atTop, ∀ x ∈ mesh j, ∃ (M : Exposure μ) (ε : ℝ),
      0 < ε ∧ M.Sizes j k C K ε ∧ X j x =ᵐ[μ] M.deviation (Band.physical hab) p ε) :
    MeshTail μ mesh X := by
  obtain ⟨R, hR, hs⟩ := p.exists_radius
  intro t ht
  have hr : 0 < (Band.physical hab).rate R := by
    have hab' := sub_pos.mpr hab
    change 0 < (b-a)⁻¹ * (2 * R)
    positivity
  refine ⟨2 * t^2 / (C * (2 * (Band.physical hab).rate R * K)^2), by positivity, ?_⟩
  filter_upwards [hdata, eventually_ge_atTop 1] with j hj hj1
  intro x hx
  obtain ⟨M, ε, hε, hsize, heq⟩ := hj x hx
  have hset : {ω | t ≤ |X j x ω|} =ᵐ[μ]
      {ω | t ≤ |M.deviation (Band.physical hab) p ε ω|} := by
    filter_upwards [heq] with ω hω
    simp only [hω]
  rw [measure_congr hset]
  exact M.physical_tail hab p hR.le hε hs hj1 hk hC.le hsize ht.le

end BerryTabor
