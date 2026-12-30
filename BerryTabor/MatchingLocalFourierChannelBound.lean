module

public import BerryTabor.MatchingLocalFourierRapidAction

@[expose] public section


/-!
# L² error of a localized output channel

A pointwise bound on a compact Euclidean patch suffices after multiplying
by the chart cutoff and pushing the half-density back to configuration.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instChannelBoundCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instChannelBoundProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : ℝ → Y →ₗ.[ℂ] Y} {q : ℝ → Point d → Angle d → ℂ}
    {I U : Vec d →L[ℂ] Y} {f : SquareCut (Angle d)}


def LocalOutput (U : Vec d →L[ℂ] Y) (K : Set (E d)) :=
  ∀ v : C(Angle d,ℂ), ∀ B : ℝ, 0 ≤ B →
    (∀ x ∈ K, ‖v (torus x)‖ ≤ B) → ‖U (vector v)‖ ≤ B

theorem vector_bound (v : C(Angle d,ℂ)) {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ t, ‖v t‖ ≤ B) : ‖vector v‖ ≤ B := by
  apply (sq_le_sq₀ (norm_nonneg _) hb).mp
  rw [l2_sq]
  refine (integral_mono_ae (l2_integrable _) (integrable_const (B^2)) ?_).trans_eq ?_
  · filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume v] with t ht
    rw [vector,ht]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv t) _
  simp

theorem vector_sub (u v : C(Angle d,ℂ)) : vector (u-v) = vector u - vector v :=
  map_sub _ _ _

theorem cut_norm_le (f : SquareCut (Angle d)) (hf : ContDiff ℝ ∞ (f.val ∘ project))
    (v : C(Angle d,ℂ)) : ‖asComplex f hf * v‖ ≤ ‖v‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  rw [ContinuousMap.mul_apply, norm_mul]
  change ‖((f.val t : ℝ) : ℂ)‖ * ‖v t‖ ≤ _
  rw [Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (f.bound t)).trans (v.norm_coe_le_norm t)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}

theorem Coordinate.output (A : Coordinate m π μ d) (g : SquareCut (Angle d))
    (hg : ContDiff ℝ ∞ (g.val ∘ project)) {K : Set (E d)}
    (hk : Function.support g.val ⊆ torus '' K) :
    LocalOutput (A.channelOp g).adjoint K := by
  intro v B hb hv
  rw [channelOp,ContinuousLinearMap.adjoint_comp,g.selfAdjoint,
    ContinuousLinearMap.comp_apply,cut_vector g hg]
  refine (A.pull.adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) A.pull_bound).trans (vector_bound _ hb ?_)
  intro t
  rw [ContinuousMap.mul_apply, norm_mul]
  change ‖((g.val t : ℝ) : ℂ)‖ * ‖v t‖ ≤ _
  rw [Complex.norm_real,
    Real.norm_eq_abs]
  by_cases ht : g.val t = 0
  · simpa only [ht,abs_zero,zero_mul] using hb
  obtain ⟨x,hx,rfl⟩ := hk ht
  exact (mul_le_of_le_one_left (norm_nonneg _) (g.bound _)).trans (hv x hx)

end BerryTabor.Toroidal.FourierLocal
