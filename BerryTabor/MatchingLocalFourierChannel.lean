module

public import BerryTabor.MatchingLocalFourierCut

@[expose] public section


/-! # Chartwise channels and the square partition on the base -/
noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal

variable {M T : Type} [MeasurableSpace M] [MeasurableSpace T]
    {m : Measure M} {ν : Measure T}

structure BaseChannel (m : Measure M) (ν : Measure T) extends HalfDensityMap m ν where
  domain_measurable : MeasurableSet domain
  χ : SquareCut M
  outside : ∀ x ∉ image, χ.val x = 0

namespace BaseChannel
variable (A : BaseChannel m ν)

def localCut : SquareCut T where
  val := A.domain.indicator (A.χ.val ∘ A.fromChart)
  measurable := (A.χ.measurable.comp A.change.measurable).indicator A.domain_measurable
  bound t := by
    by_cases h : t ∈ A.domain
    · rw [indicator_of_mem h]; exact A.χ.bound _
    rw [indicator_of_notMem h,abs_zero]
    exact zero_le_one

def channel : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 ν :=
  (A.localCut.op ν).comp A.pull

def mass := ∫ t, A.localCut.val t ^ 2 ∂ν

theorem channel_apply (v : Lp ℂ 2 m) :
    ∀ᵐ t ∂ν, A.channel v t =
      ((A.amplitude t * A.χ.val (A.fromChart t) : ℝ):ℂ) * v (A.fromChart t) := by
  filter_upwards [A.pull_apply v,A.localCut.op_apply (A.pull v)] with t ht hu
  rw [channel,ContinuousLinearMap.comp_apply,hu,ht,Complex.ofReal_mul]
  by_cases h : t ∈ A.domain
  · rw [show A.localCut.val t = A.χ.val (A.fromChart t) from indicator_of_mem h _]
    ring
  simp [A.vanish t h]

theorem integrable_inner (u v : Lp ℂ 2 m) :
    Integrable (fun x => A.χ.val x ^ 2 • inner ℂ (u x) (v x)) m := by
  refine (L2.integrable_inner (𝕜 := ℂ) u v).bdd_smul (1:ℝ)
    (A.χ.measurable.pow_const 2).aestronglyMeasurable ?_
  exact .of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (A.χ.sq_bound x)

theorem inner_channel (u v : Lp ℂ 2 m) :
    inner ℂ (A.channel u) (A.channel v) =
      ∫ x, A.χ.val x ^ 2 • inner ℂ (u x) (v x) ∂m := by
  rw [L2.inner_def]
  refine Eq.trans ?_ ((A.toHalfDensityMap.transfer (A.integrable_inner u v)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [A.outside x hx,zero_pow (by decide : 2 ≠ 0),zero_smul]))
  apply integral_congr_ae
  filter_upwards [A.channel_apply u,A.channel_apply v] with t hu hv
  rw [hu,hv,← smul_eq_mul,← smul_eq_mul _ (v _),inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,smul_smul,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_eq_mul,
    RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_pow]
  ring

theorem column (u : Lp ℂ 2 ν) (hu : ∀ᵐ t ∂ν, ‖u t‖ = 1) :
    ‖A.channel.adjoint u‖^2 ≤ A.mass := by
  rw [channel,ContinuousLinearMap.adjoint_comp,A.localCut.selfAdjoint,
    ContinuousLinearMap.comp_apply,mass,← A.localCut.norm_sq u hu]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) A.pull_bound

end BaseChannel

local instance instChannelCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instChannelProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev ConfigTorus (d : ℕ) := UnitAddTorus (Fin d)

structure BasePartition (m : Measure M) (J : Type) [Fintype J] (d : ℕ) where
  chart : J → BaseChannel m (volume : Measure (ConfigTorus d))
  square : ∀ x, ∑ j, (chart j).χ.val x ^ 2 = 1

namespace BasePartition

variable {J : Type} [Fintype J] {d : ℕ} (C : BasePartition m J d)

/-- Restrict half-densities to the square partition and take ordinary
Fourier coordinates on the normalized tori. -/
def frame : ChartFrame J (Lp ℂ 2 m) d where
  basis := UnitAddTorus.mFourierBasis
  channel j := (C.chart j).channel
  mass j := (C.chart j).mass
  inner_sum u v := by
    simp_rw [BaseChannel.inner_channel]
    rw [← integral_finsetSum _ (fun j _ => (C.chart j).integrable_inner u v),L2.inner_def]
    simp only [← Finset.sum_smul,C.square,one_smul]
  column j k := by
    apply (C.chart j).column
    rw [show UnitAddTorus.mFourierBasis k = UnitAddTorus.mFourierLp 2 k from by simp]
    filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 k] with t ht
    rw [ht]
    simp only [UnitAddTorus.mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,
      Circle.norm_coe,Finset.prod_const_one]

end BasePartition
end BerryTabor.Toroidal
