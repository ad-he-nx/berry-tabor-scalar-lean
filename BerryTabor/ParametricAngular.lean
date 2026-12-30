module

public import BerryTabor.SymbolJetPatch
public import BerryTabor.LocalExactChecks

@[expose] public section


/-! # Angular reconstruction with arbitrary smooth parameters

The real Fourier series makes sense on the whole parameter space.
Reality of the data is only used when recovering coefficients.
-/
noncomputable section
namespace BerryTabor.Polar.Parametric
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Rare.Box (Point Label)
open scoped ContDiff
variable {d n k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open UnitAddTorus
open scoped RealInnerProductSpace

local instance recSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance recProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def realSeries (b : lattice d → ℂ) (t : Angle d) :=
  (∑' k, mFourier (label k) t * b k).re

def rate (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : lattice d) : V × Space d →L[ℝ] ℝ :=
  (innerSL ℝ (k : Space d)).comp (ContinuousLinearMap.snd ℝ _ _)

theorem rate_le (j : lattice d) : ‖rate V j‖ ≤ 1 + ‖j‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  exact (norm_inner_le_norm (j : Space d) x.2).trans
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (norm_snd_le x) (norm_nonneg _)
      (by positivity))

theorem lift {f : lattice d → V → ℂ} (hf : PhaseShift.Fast f) :
    ContDiff ℝ ∞ (fun x : V × Space d =>
      ∑' j, PhaseShift.cycle (rate V j x) * f j x.1) := by
  have hh := hf.comp (ContinuousLinearMap.fst ℝ V (Space d))
  apply PhaseShift.Fast.tsum
  refine hh.mul (g := fun j => PhaseShift.cycle ∘ rate V j)
    (fun j => PhaseShift.cycle_smooth.comp (rate V j).contDiff) ?_
  intro n
  obtain ⟨C,hC,hc⟩ := PhaseShift.cycle_bound n
  refine ⟨C,hC,fun j x => ?_⟩
  exact (PhaseShift.compose_bound (rate V j) PhaseShift.cycle_smooth n x).trans
    (mul_le_mul (hc n le_rfl _) (pow_le_pow_left₀ (norm_nonneg _) (rate_le j) n)
      (by positivity) hC)

theorem smooth_series {f : lattice d → V → ℂ} (hf : PhaseShift.Fast f) :
    ContDiff ℝ ∞ (fun x : V × Point d => realSeries (fun j => f j x.1) (project x.2)) := by
  let L (x : V × Point d) := (x.1,(2 * Real.pi) • (coord d).symm x.2)
  have hl : ContDiff ℝ ∞ L := contDiff_fst.prodMk
    (((coord d).symm.contDiff.comp contDiff_snd).const_smul _)
  have ht (x : V × Point d) (j : lattice d) : PhaseShift.cycle (rate V j (L x)) =
      mFourier (label j) (project x.2) := by
    change PhaseShift.cycle ⟪(j : Space d),(L x).2⟫ = _
    rw [real_inner_comm,PhaseShift.character,PhaseShift.angle]
    dsimp only [L]
    rw [inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0),
      ContinuousLinearEquiv.apply_symm_apply]
  simpa only [realSeries,Function.comp_def,ht,Complex.reCLM_apply] using
    (Complex.reCLM.contDiff.comp ((lift hf).comp hl))

theorem reconstruction {a : Modes Unit (Space d) (lattice d)} (ha : RapidModes a)
    (hu : RapidModes.Uniform a) (hh : Toroidal.adj a = a) :
    modes (fun x => realSeries (a () x)) = a := by
  obtain ⟨u,hr,he⟩ := recover_mode ha hu hh
  rw [← he]
  suffices (fun x => realSeries (modes u () x)) = u by rw [this]
  funext x t
  let g : C(Angle d,ℂ) := ⟨fun y => (u x y : ℂ),Complex.continuous_ofReal.comp (hr.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hs : Summable (mFourierCoeff g) := by
    obtain ⟨B,hB,_,hb⟩ := ha.dominated 0 0
    rw [← he] at hb
    refine ((integerAction d).summable_iff.mpr hB).of_norm_bounded fun j => ?_
    have hj := hb (integerAction d j) () x
    simpa [mode,modes_apply,label_integerAction,g] using hj
  rw [realSeries,← (integerAction d).tsum_eq]
  simp_rw [modes_apply,label_integerAction]
  simpa only [smul_eq_mul,mul_comm (mFourier _ _),g,ContinuousMap.coe_mk,Complex.ofReal_re] using
    congrArg Complex.re (hasSum_mFourier_series_apply_of_summable hs t).tsum_eq

end BerryTabor.Polar.Parametric
