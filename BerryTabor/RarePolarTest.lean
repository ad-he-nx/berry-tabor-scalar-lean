module

public import BerryTabor.RarePolarScalar
public import BerryTabor.StationaryRepresentation

@[expose] public section


/-!
# Detecting graph symbols from stationary integrals of scalar pairings

Only a fixed difference frequency and the leading critical jet are
tested. The pairings need not be Hermitian. Their common local
expansion is evaluated at the Weyl midpoint of the moving characters.
-/

open Filter Topology MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace BerryTabor.Polar
open IntegralActions Toroidal UnitAddTorus
open Rare.Box (Label)
open Angular (Angle)

local instance polarTestSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance polarTestProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d : ℕ} {S : Set (Space d)} {θ : Offset d}
    {A T : Map (Angular.Physical d) Y}

def incoming (θ : Offset d) (x : Space d) (w : Label d) (h : ℝ) :=
  (integerAction d).symm (moving θ x h) - w

theorem incoming_add (θ : Offset d) (x : Space d) (w : Label d) (h : ℝ) :
    integerAction d (incoming θ x w h + w) = moving θ x h := by
  rw [incoming,sub_add_cancel,Equiv.apply_symm_apply]

theorem incoming_eq (θ : Offset d) (x : Space d) (w : Label d) (h : ℝ) :
    integerAction d (incoming θ x w h) = moving θ x h - integerAction d w := by
  rw [eq_sub_iff_add_eq,← integerAction_add,incoming_add]

theorem midpoint_limit (θ : Offset d) (x : Space d) (w : Label d) :
    Tendsto (fun h => Stationary.midpoint θ h (incoming θ x w h) w)
      (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have he (h) : Stationary.midpoint θ h (incoming θ x w h) w =
      h • ((moving θ x h : Space d) + θ h ()) - (h/2) • (integerAction d w : Space d) := by
    rw [Stationary.midpoint,mid,incoming_eq,Submodule.coe_sub]
    module
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simp_rw [he]
  simpa using (moving_limit θ x).sub
    ((hh.div_const 2).smul (tendsto_const_nhds (x := (integerAction d w : Space d))))

omit [CompleteSpace Y] in
theorem signal_apply (θ : Offset d) (A T : Map (Angular.Physical d) Y)
    (x : Space d) (w : Label d) (h : ℝ) :
    signal θ A T x w h = inner ℂ (A h (mFourierLp 2 (incoming θ x w h + w)))
      (T h (mFourierLp 2 (incoming θ x w h))) := by
  rw [signal,← fourier_apply,← fourier_apply,incoming_add,incoming_eq]

structure Test (θ : Offset d) (A T : Map (Angular.Physical d) Y) (S : Set (Space d))
    (σ : S × Angle d → ℂ) where
  N : ℕ
  term : Fin N → Stationary.Term (Space d) (Label d)
  leading : ∀ (x : S) w, (∑ j, (term j).symbol 0 x w) =
    mFourierCoeff (fun t => σ (x,t)) w
  continuous : ∀ (x : S) w, ContinuousAt (fun y => ∑ j, (term j).symbol 0 y w) x
  residual : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z,
    ‖inner ℂ (A h (mFourierLp 2 (z+w))) (T h (mFourierLp 2 z)) -
      ∑ j, (term j).eval h (Stationary.midpoint θ h z w) w‖ ≤ C*h

variable {σ : S × Angle d → ℂ}

omit [CompleteSpace Y] in
theorem Test.limit (F : Test θ A T S σ) (x : S) (w : Label d) :
    Tendsto (signal θ A T x w) (𝓝[>] 0)
      (𝓝 (mFourierCoeff (fun t => σ (x,t)) w)) := by
  obtain ⟨C,hC,hc⟩ := F.residual w
  obtain ⟨B,hB,hb,he⟩ := (Stationary.assemble F.term).error 1
  let f (h) := ∑ j, (F.term j).symbol 0 (Stationary.midpoint θ h (incoming θ x w h) w) w
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (mFourierCoeff (fun t => σ (x,t)) w)) := by
    rw [← F.leading]
    exact (F.continuous x w).tendsto.comp (midpoint_limit θ x w)
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun h => signal θ A T x w h - f h) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun h => (C+B w)*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using hh.const_mul (C+B w)
    apply squeeze_zero_norm' _ hu
    filter_upwards [hc,self_mem_nhdsWithin,hh.eventually (gt_mem_nhds zero_lt_one)]
      with h hc (hp : 0 < h) (hp' : h < 1)
    have hj := he h hp hp'.le (Stationary.midpoint θ h (incoming θ x w h) w) w
    simp only [Finset.sum_range_one,pow_zero,one_mul,pow_one,Stationary.assemble] at hj
    rw [signal_apply,add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hc _) hj)
  simpa using hd.add hf

end BerryTabor.Polar
