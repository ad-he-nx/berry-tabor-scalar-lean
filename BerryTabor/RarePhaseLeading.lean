module

public import BerryTabor.RarePhaseColumn
public import BerryTabor.BilinearZero

@[expose] public section


/-!
# Leading value of the exact translated amplitude

At h = 0 Fourier inversion recovers the angle symbol at the
incoming angle determined by the action derivative of the phase.
Angles use the unit-period convention, so phase radians are
divided by 2π.
-/

open Filter Topology MeasureTheory Set AddCircle
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal UnitAddTorus
open Angular (Angle project label label_coord)
open Rare.Box (Label)

local instance phaseLeadingMeasure : MeasureSpace UnitAddCircle := ⟨haarAddCircle⟩
local instance phaseLeadingProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure haarAddCircle)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {D : Set (Space d)} {φ : E × Space d → ℝ} {a : Arg E d → ℂ}

def angle (t : Space d) := project (coord d ((2 * Real.pi)⁻¹ • t))

theorem character (k : lattice d) (t : Space d) :
    cycle ⟪t,(k:Space d)⟫ = mFourier (label k) (angle t) := by
  simp only [mFourier,angle,project,ContinuousMap.coe_mk,AddCircle.fourier_coe_apply,cycle]
  rw [PiLp.inner_apply,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.inner_apply]
  have hk : (k : Space d) i = (label k i : ℝ) := label_coord k i
  rw [hk,map_smul,Pi.smul_apply,smul_eq_mul]
  change Complex.exp _ = Complex.exp (2 * _ * _ * _ * (((2*Real.pi)⁻¹ * t i : ℝ) : ℂ) / _)
  congr 1
  push_cast
  have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem fourier_sum (b : Polar.Factor D) (ξ : Space d) (t : Angle d) :
    (∑' k : lattice d, b.harmonics () ξ k * mFourier (label k) t) = b.f ξ t := by
  let f : C(Angle d,ℂ) := ⟨b.f ξ,b.regular.angular ξ⟩
  have he (z : Label d) : b.harmonics () ξ (integerAction d z) = mFourierCoeff f z := by
    simp only [Polar.Factor.harmonics,Angular.coeff,Angular.avg,Angular.label_integerAction]
    rfl
  have hs : Summable (mFourierCoeff f) := by
    have hh := ((integerAction d).summable_iff.mpr ((Fast.factor b).summable ξ))
    simpa only [Function.comp_def,he] using hh
  rw [← (integerAction d).tsum_eq]
  simp_rw [he,Angular.label_integerAction]
  exact (hasSum_mFourier_series_apply_of_summable hs t).tsum_eq

theorem increment_zero (hφ : ContDiff ℝ ∞ φ) (x : E) (ξ v : Space d) :
    increment φ ((0,x,ξ),0) v = fderiv ℝ φ (x,ξ) (0,v) := by
  let p : Long E d := ((0,x,ξ),0)
  let f (z : Long E d) := (source z).2
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have he := ((hφ.differentiable (by simp)) (f p)).hasFDerivAt.comp p
    (h₁.snd.fst.prodMk (h₁.snd.snd.add hasFDerivAt_snd))
  rw [increment,Bilinear.quotient_zero]
  have hh : f p = (x,ξ) := by simp [p,f,source]
  rw [show fderiv ℝ (fun z : Long E d => φ (source z).2) p = _ from he.fderiv,hh]
  change fderiv ℝ φ (x,ξ) (0,0+v) = _
  rw [zero_add]

theorem shifted_zero (hφ : ContDiff ℝ ∞ φ) (a : Arg E d → ℂ)
    (b : Polar.Factor D) (x : E) (ξ t : Space d)
    (ht : ∀ v, fderiv ℝ φ (x,ξ) (0,v) = ⟪t,v⟫) :
    shifted φ a b (0,x,ξ) = a (0,x,ξ) * b.f ξ (angle t) := by
  rw [← fourier_sum b ξ,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hs : slide k (0,x,ξ) = ((0,x,ξ),0) :=
    Prod.ext rfl (zero_smul ℝ (k:Space d))
  have hm : midway ((0,x,ξ),0) = ξ := by
    change ξ + (1/2:ℝ) • (0:Space d) = ξ
    simp
  rw [summand,hs,hm,oscillation,increment_zero hφ,ht,character]
  simp only [source,add_zero]
  ring

end BerryTabor.PhaseShift
