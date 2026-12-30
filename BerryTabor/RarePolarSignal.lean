module

public import BerryTabor.RarePolarLeading

@[expose] public section


/-!
# Leading scalar tests are unchanged by left graph composition

Testing the graph against one fixed angular frequency uses one
outgoing character and the corresponding incoming character. The
leading Gram estimate on the outgoing character alone implies the
limit is unchanged when composing on the left by AA*.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal
open Rare.Box (Label)
open ContinuousLinearMap (adjoint)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {d K : ℕ} {D : Set (Space d)} {p : Series d} {θ : Offset d}
    {A T : Map (Angular.Physical d) Y}

def signal (θ : Offset d) (A T : Map (Angular.Physical d) Y) (x : Space d) (w : Label d)
    (h : ℝ) : ℂ :=
  inner ℂ ((fourier A h) (e () (moving θ x h)))
    ((fourier T h) (e () (moving θ x h - integerAction d w)))

theorem pair_left_test (A T : F →L[ℂ] Y) (x y : F) :
    inner ℂ (A x) (T y) - inner ℂ (A x) (A (adjoint A (T y))) =
      inner ℂ (A (x-adjoint A (A x))) (T y) := by
  rw [map_sub,inner_sub_left,← ContinuousLinearMap.adjoint_inner_left A,
    ContinuousLinearMap.adjoint_inner_right]

theorem fourier_after (A T : Map (Angular.Physical d) Y) (h : ℝ) (x : State d) :
    fourier (after A (pair A T)) h x =
      fourier A h (adjoint (fourier A h) (fourier T h x)) := by
  unfold fourier
  rw [adjoint_through]
  change A h (adjoint (A h) _) = A h ((torusUnitary d).symm ((torusUnitary d) _))
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem signal_decay (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) {x : Space d} (hx : x ∈ D) (ht : small 0 T) (w : Label d) :
    Tendsto (fun h => signal θ A T x w h - signal θ A (after A (pair A T)) x w h)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := leading_column hk hp hu ho hx
  obtain ⟨U,hU,hu⟩ := bounded_of_gram hp.bounded
  obtain ⟨V,hV,hv⟩ := ht.zero_bound
  have hh : Tendsto (fun h : ℝ => U*(B*h)*V) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hz.const_mul B).const_mul U).mul_const V
  apply squeeze_zero_norm' _ hh
  filter_upwards [hb,hu,hv] with h hb hu hv
  rw [signal,signal,fourier_after,pair_left_test]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · exact ((fourier A h).le_opNorm _).trans (mul_le_mul hu hb (norm_nonneg _) hU)
  · refine ((fourier T h).le_opNorm _).trans ?_
    rw [e_norm,mul_one]
    exact (comp_identify_le (torusUnitary d) (T h)).trans hv
  exact mul_nonneg hU ((norm_nonneg _).trans hb)

end BerryTabor.Polar
