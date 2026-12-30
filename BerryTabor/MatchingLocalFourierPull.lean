module

public import BerryTabor.MatchingLocalFourierUpper

@[expose] public section


/-!
# Pulling half-densities into a configuration chart

A chart inverse can be extended measurably beyond its domain, with zero
Jacobian amplitude there. The change-of-variables identity gives a linear
contraction on L² and an exact local integral formula.
-/

noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal

variable {M T : Type} [MeasurableSpace M] [MeasurableSpace T]
    {m : Measure M} {ν : Measure T}

def ampSquare (w : T → ℝ) (t : T) : ℝ≥0 := ⟨(w t)^2,sq_nonneg _⟩

structure HalfDensityMap (m : Measure M) (ν : Measure T) where
  domain : Set T
  image : Set M
  image_measurable : MeasurableSet image
  fromChart : T → M
  amplitude : T → ℝ
  measurable : Measurable amplitude
  vanish : ∀ t ∉ domain, amplitude t = 0
  change : MeasurePreserving fromChart (ν.withDensity fun t => (ampSquare amplitude t : ℝ≥0∞))
    (m.restrict image)

theorem l2_sq (u : Lp ℂ 2 m) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂m := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  simp_rw [← norm_sq_eq_re_inner]

theorem l2_integrable (u : Lp ℂ 2 m) : Integrable (fun x => ‖u x‖^2) m :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

namespace HalfDensityMap

variable (A : HalfDensityMap m ν)

theorem measurable_sq : Measurable (ampSquare A.amplitude) :=
  measurable_coe_nnreal_real_iff.mp (A.measurable.pow_const (2 : ℕ))

theorem ae_local {p : M → Prop} (hp : ∀ᵐ x ∂m, p x) :
    ∀ᵐ t ∂ν, A.amplitude t ≠ 0 → p (A.fromChart t) := by
  have ha := A.change.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_restrict_of_ae (s := A.image) hp)
  filter_upwards [(ae_withDensity_iff A.measurable_sq.coe_nnreal_ennreal).mp ha] with t ht
  intro hn
  apply ht
  rw [Ne,ENNReal.coe_eq_zero]
  exact NNReal.coe_ne_zero.mp (pow_ne_zero 2 hn)

def raw (u : Lp ℂ 2 m) (t : T) := (A.amplitude t:ℂ) * u (A.fromChart t)

theorem raw_mem (u : Lp ℂ 2 m) : MemLp (A.raw u) 2 ν := by
  have hi := A.change.integrable_comp_of_integrable (l2_integrable u).integrableOn
  have hm : Measurable (A.raw u) :=
    (Complex.continuous_ofReal.measurable.comp A.measurable).mul
      ((Lp.stronglyMeasurable u).measurable.comp A.change.measurable)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ((integrable_withDensity_iff_integrable_smul A.measurable_sq).mp hi).congr ?_
  exact .of_forall fun t => by
    change (A.amplitude t)^2 * ‖u (A.fromChart t)‖^2 = ‖A.raw u t‖^2
    rw [raw,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

def lift (u : Lp ℂ 2 m) : Lp ℂ 2 ν := (A.raw_mem u).toLp (A.raw u)

theorem ae_lift (u : Lp ℂ 2 m) : ∀ᵐ t ∂ν,
    A.lift u t = (A.amplitude t:ℂ) * u (A.fromChart t) :=
  (A.raw_mem u).coeFn_toLp

theorem transfer {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : M → V} (hg : Integrable g m) :
    (∫ t, (A.amplitude t)^2 • g (A.fromChart t) ∂ν) = ∫ x in A.image, g x ∂m := by
  have hm : AEStronglyMeasurable g
      ((ν.withDensity fun t => (ampSquare A.amplitude t : ℝ≥0∞)).map A.fromChart) :=
    A.change.map_eq.symm ▸ hg.integrableOn.aestronglyMeasurable
  conv_rhs => rw [← A.change.map_eq,integral_map A.change.measurable.aemeasurable hm,
    integral_withDensity_eq_integral_smul A.measurable_sq]
  rfl

theorem norm_le (u : Lp ℂ 2 m) : ‖A.lift u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_sq,l2_sq]
  refine Eq.trans_le ?_ (setIntegral_le_integral (l2_integrable u)
    (.of_forall fun _ => sq_nonneg _) (s := A.image))
  rw [← A.transfer (l2_integrable u)]
  apply integral_congr_ae
  filter_upwards [A.ae_lift u] with t ht
  rw [ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,smul_eq_mul]

def linear : Lp ℂ 2 m →ₗ[ℂ] Lp ℂ 2 ν where
  toFun := A.lift
  map_add' u v := by
    apply Lp.ext
    filter_upwards [A.ae_lift (u+v),Lp.coeFn_add (A.lift u) (A.lift v),A.ae_lift u,
      A.ae_lift v,A.ae_local (Lp.coeFn_add u v)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.add_apply,h₃,h₄]
    by_cases h : A.amplitude t = 0
    · simp [h]
    rw [h₅ h,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [A.ae_lift (c•u),Lp.coeFn_smul c (A.lift u),A.ae_lift u,
      A.ae_local (Lp.coeFn_smul c u)] with t h₁ h₂ h₃ h₄
    rw [h₁,RingHom.id_apply,h₂,Pi.smul_apply,h₃]
    by_cases h : A.amplitude t = 0
    · simp [h]
    rw [h₄ h,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

def pull : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 ν :=
  A.linear.mkContinuous 1 fun u => by rw [one_mul]; exact A.norm_le u

theorem pull_bound : ‖A.pull‖ ≤ 1 :=
  A.pull.opNorm_le_bound zero_le_one fun u => by rw [one_mul]; exact A.norm_le u

theorem pull_apply (u : Lp ℂ 2 m) : ∀ᵐ t ∂ν,
    A.pull u t = (A.amplitude t:ℂ) * u (A.fromChart t) := A.ae_lift u

end HalfDensityMap
end BerryTabor.Toroidal
