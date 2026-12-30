module

public import BerryTabor.MatchingLocalFourierAction

@[expose] public section


/-!
# Pointwise representatives for smooth left formulas

For smooth chart vectors the left series is absolutely convergent in
the space of continuous functions. Passing to L² gives the same
operator used by the local graph formula.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instPointValueCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instPointValueProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

variable {a : Point d → Angle d → ℂ} {p : Point d → ℝ} {D h : ℝ}

def pointValue (a : Point d → Angle d → ℂ) (u : C(Angle d,ℂ)) (h : ℝ) (t : Angle d) :=
  ∑' k : Label d, mFourierCoeff u k * (a (latticePoint h k) t * mFourier k t)

theorem cut_vector (f : SquareCut (Angle d)) (hf : ContDiff ℝ ∞ (f.val ∘ project))
    (u : C(Angle d,ℂ)) :
    f.op volume (vector u) = vector (asComplex f hf * u) := by
  apply Lp.ext
  filter_upwards [f.op_apply (vector u),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume u,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (asComplex f hf * u)] with t ht hu hv
  rw [ht,vector,hu,vector,hv]
  rfl

theorem point_series (u : C(Angle d,ℂ)) (ha : ∀ ξ, Continuous (a ξ))
    (hp : ∀ x, 0 < p x) (hD : 0 ≤ D) (hb : ∀ ξ t, ‖a ξ t‖ ≤ D * p ξ)
    (hu : Summable fun k => ‖coeff (vector u) k‖ * p (latticePoint h k)) :
    ∃ z : C(Angle d,ℂ), left a h (vector u) = vector z ∧
      ∀ t, z t = pointValue a u h t := by
  let V (k : Label d) : C(Angle d,ℂ) :=
    coeff (vector u) k • (⟨a (latticePoint h k),ha _⟩ * mFourier k)
  have hs : Summable V := by
    refine Summable.of_norm_bounded (hu.mul_right D) ?_
    intro k
    apply (ContinuousMap.norm_le _ (mul_nonneg
      (mul_nonneg (norm_nonneg _) (hp _).le) hD)).mpr
    intro t
    simp only [V,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.coe_mk,
      norm_smul,norm_mul,unit_norm,mul_one]
    exact (mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)).trans_eq (by ring)
  refine ⟨∑' k, V k,?_,fun t => ?_⟩
  · have he := (ContinuousMap.toLp 2 volume ℂ).hasSum hs.hasSum
    rw [left,dite_eq_left ha]
    refine HasSum.tsum_eq ?_
    convert he using 1
    funext k
    simp only [V,map_smul,planeOutput]
    congr 1
    apply Lp.ext
    filter_upwards [product_apply (mFourierBasis k) ⟨a (latticePoint h k),ha _⟩,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume
        ((⟨a (latticePoint h k),ha _⟩ : C(Angle d,ℂ)) * mFourier k),
      coeFn_mFourierLp 2 k] with s hg ht hk
    rw [hg,ht,coe_mFourierBasis,hk]
    rfl
    rfl
  · have ht := (ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum
    simpa only [V,pointValue,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,
      ContinuousMap.mul_apply,ContinuousMap.coe_mk,vector_coeff,smul_eq_mul] using ht.tsum_eq.symm

theorem left_value (u : C(Angle d,ℂ)) (hu : ContDiff ℝ ∞ (u ∘ project))
    (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a)
    (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ z : C(Angle d,ℂ), left a h (vector u) = vector z ∧
      ∀ t, z t = pointValue a u h t :=
  point_series u ha.continuous hp.pos hD ha.bound (vector_summable hp hh hh' u hu)

end BerryTabor.Toroidal.FourierLocal
