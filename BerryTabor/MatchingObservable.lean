module

public import BerryTabor.MatchingProfile
public import BerryTabor.BorelMesh

@[expose] public section


/-!
# Measurable observables for principal projection profiles

The bounded versions of the densities need not be selected measurably.
Instead the integrated Laplace test agrees on every regular Hamiltonian
with a Borel function of the projected measure. Construct that Borel
function by right difference quotients at the reciprocal integers.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped ENNReal Topology Function

def step (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)

/-- A version calculated from the measure itself. -/
def densityValue (ν : Measure ℝ) (x : ℝ) : ℝ :=
  liminf (fun j => (step j)⁻¹ * ν.real (Ioc x (x + step j))) atTop

/-- Almost everywhere on every interval the Borel version agrees with
any supplied bounded density of the same measure. -/
theorem densityValue_eq {ν : Measure ℝ} (r : Profile)
    (hν : ν = volume.withDensity fun x => ENNReal.ofReal (r.r x)) {a b : ℝ} (hab : a ≤ b) :
    densityValue ν =ᵐ[volume.restrict (Icc a b)] r.r := by
  have hint (l u : ℝ) : IntervalIntegrable r.r volume l u :=
    intervalIntegrable_iff.mpr ((show IntegrableOn r.r (Icc (min l u) (max l u)) volume
      from r.density_integrable _).mono_set Ioc_subset_Icc_self)
  have he := (hint a b).ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at he
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [he] with x hx hxs
  have hD := hx hxs a (left_mem_Icc.mpr hab)
  have ht : Tendsto step atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun j => show 0 < 1 / (j + 1 : ℝ) by positivity
  apply Tendsto.liminf_eq
  apply (hD.tendsto_slope_zero_right.comp ht).congr'
  apply Eventually.of_forall
  intro j
  have hj : 0 < step j := by unfold step; positivity
  simp only [Function.comp_apply, smul_eq_mul]
  rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hj.le), measureReal_def, hν,
    withDensity_apply _ measurableSet_Ioc,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall r.nonneg)
      r.measurable.aestronglyMeasurable]

variable {V Ω : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] (L : Submodule ℤ V) (μ : Measure V) [μ.IsAddHaarMeasure]
    {H : Ω → V → ℝ}

omit [BorelSpace V] in
/-- The right difference quotient construction is jointly measurable in
Hamiltonian and energy. -/
theorem measurable_densityValue (s : Set V) (hm : Measurable (Function.uncurry H)) :
    Measurable (fun z : Ω × ℝ => densityValue (actionProjection L μ (H z.1) s) z.2) := by
  apply Measurable.liminf
  intro j
  apply Measurable.const_mul
  apply Measurable.ennreal_toReal
  let T := {p : (Ω × ℝ) × V | H p.1.1 p.2 ∈ Ioc p.1.2 (p.1.2 + step j)}
  have hh : Measurable (fun p : (Ω × ℝ) × V => H p.1.1 p.2) :=
    hm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_fst.snd hh).inter
      (measurableSet_le hh (measurable_fst.snd.add_const _))
  have hi : Measurable (T.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hT
  have hli := hi.lintegral_prod_right' (ν := μ.restrict s)
  have ha (u : Ω) : Measurable (H u) := hm.comp measurable_prodMk_left
  have he (z : Ω × ℝ) :
      actionProjection L μ (H z.1) s (Ioc z.2 (z.2 + step j)) =
        ENNReal.ofReal (ZLattice.covolume L μ)⁻¹ *
        ∫⁻ y, T.indicator (fun _ => (1 : ℝ≥0∞)) (z, y) ∂μ.restrict s := by
    have hm' := ha z.1 (measurableSet_Ioc (a := z.2) (b := z.2 + step j))
    rw [actionProjection, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (ha z.1) measurableSet_Ioc]
    congr 1
    have hfun : (fun y => T.indicator (fun _ => (1 : ℝ≥0∞)) (z, y)) =
        (H z.1 ⁻¹' Ioc z.2 (z.2 + step j)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      simp only [Set.indicator, T, mem_ofPred_eq, mem_preimage]
    rw [hfun, lintegral_indicator hm', setLIntegral_const, one_mul]
  simp_rw [he]
  exact hli.const_mul _

def observableProfile (s : Set V) (H : Ω → V → ℝ) (p : Test) (a b : ℝ) (ω : Ω) :=
  ∫ x, Real.exp (-(p.mass * densityValue (actionProjection L μ (H ω) s) x)) ∂uniformBand a b

omit [BorelSpace V] in
theorem measurable_observableProfile (s : Set V) (hm : Measurable (Function.uncurry H))
    (p : Test) {a b : ℝ} (hab : a < b) :
    Measurable (observableProfile L μ s H p a b) := by
  have : IsProbabilityMeasure (uniformBand a b) := (Band.physical hab).prob
  have hh := measurable_densityValue L μ s hm
  have hi := (Real.continuous_exp.measurable.comp (hh.const_mul p.mass).neg).stronglyMeasurable
  exact (hi.integral_prod_right' (ν := uniformBand a b)).measurable

omit [MeasurableSpace Ω] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem observableProfile_eq (s : Set V) (H : Ω → V → ℝ) (ω : Ω) (r : Profile)
    (hp : Projects L μ (H ω) s r.r) (p : Test) {a b : ℝ} (hab : a < b) :
    observableProfile L μ s H p a b ω = ∫ x, r.laplace p x ∂uniformBand a b := by
  have he := densityValue_eq r hp hab.le
  apply integral_congr_ae
  have ha : uniformBand a b ≪ volume.restrict (Icc a b) := Measure.smul_absolutelyContinuous
  filter_upwards [ha.ae_le he] with x hx
  rw [hx]
  rfl

end BerryTabor.Matching
